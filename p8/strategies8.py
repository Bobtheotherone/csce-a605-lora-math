"""Phase 8: PLAIN Vampire strategies for the collapse channel (law |= x = y) and a measured small portfolio.

PLAIN means: one saturation run, no AVATAR ('-av off'), no goal transformation ('-tgt off'), TPTP proof output
('-p tptp'), no portfolio mode.  A refutation of a unit-equational problem found this way is a chain of unit
superposition / demodulation steps, the only kind p8.lean_cert translates into a core-Lean proof.

  from p8 import strategies8 as S8
  S8.install()                                   # registers STRATS in p8.tptp.CLEAN (existing names are kept)
  T.prove_many(problems, out, 2, strategies=S8.PORTFOLIO, workers=2)

Measurement (non-target laws only, ids below L0300 of runs8/sets/dev.json; everything under runs8/agents/strategies/):
  python -m p8.strategies8 set                           writes testset.json
  python -m p8.strategies8 run --tag s1 --set proved --names <names> [--max-batches 3]
  python -m p8.strategies8 run --tag s2_<name> --set unsolved --names <name>
  python -m p8.strategies8 lean [--max-compile 40]       p8.lean_cert translation of every proof + Lean on a sample
  python -m p8.strategies8 table                         writes table.json / table.md and prints the tables
Limits enforced in code (shared machine): batches of at most 60 prover jobs, 2 workers, timeout at most 5 s.

Vampire 5.1.0 defaults that matter here (runs8/agents/strategies/vampire_options.txt, from --show_options on):
-sa lrs, -awr 1:1, -bd off, -fd all, -drc encompass, -to auto_kbo (= kbo), -sp frequency, -sims on, -bs off, -nwc 10.
So LRS is Vampire's default loop, and D10 differs from plain discount by '-awr 1:10 -bd all' ('-fd all' is default).
"""
from __future__ import annotations

import argparse
import json
import random
import re
import statistics
import subprocess
import time
from pathlib import Path

from p8 import tptp as T

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "strategies"
LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
MAX_BATCH, MAX_WORKERS, MAX_TIMEOUT = 60, 2, 5.0
ID_LIMIT = "L0300"                                  # dev.json ids at or above this stay untouched
_PLAIN = ["-av", "off", "-tgt", "off", "-p", "tptp"]


def _s(*opts) -> list:
    return list(opts) + _PLAIN


# name -> Vampire arguments.  D10 and LRS are the lab's current pair (identical lists to p8.tptp.CLEAN).
STRATS = {
    "D10": list(T.CLEAN["D10"]),
    "LRS": list(T.CLEAN["LRS"]),
    # age:weight ratio (discount loop, backward demodulation on)
    "D50": _s("-sa", "discount", "-awr", "1:50", "-bd", "all"),
    "W0": _s("-sa", "discount", "-awr", "0:1", "-bd", "all"),                       # weight queue only
    # D10 with one option changed
    "D10L": _s("-sa", "discount", "-awr", "1:10", "-bd", "all", "-to", "lpo"),       # LPO instead of KBO
    "D10X": _s("-sa", "discount", "-awr", "1:10", "-bd", "all", "-drc", "off"),      # no demodulation redundancy check
    "D10S": _s("-sa", "discount", "-awr", "1:10", "-bd", "all", "-sims", "off"),     # non-simultaneous superposition
    "D10R": _s("-sa", "discount", "-awr", "1:10", "-bd", "all", "-prc", "on"),       # partial redundancy check
    # the other saturation loops with D10's equational settings, and LRS under LPO
    "L10": _s("-sa", "lrs", "-awr", "1:10", "-bd", "all"),
    "O10": _s("-sa", "otter", "-awr", "1:10", "-bd", "all"),
    "LRSL": _s("-sa", "lrs", "-to", "lpo"),
}

# Recommended order (best first), set by the reviewer on 2026-11-16 from two stored measurements (non-target
# development laws below L0300, timeout 2 s, 2 workers):
#  * runs8/agents/strategies/table.json (builder, 2026-11-13, machine shared with about 30 agents): 32 laws that
#    --mode casc proves; L10 32/32, O10 31/32, D10 / D50 / W0 / D10L / D10X / D10S / D10R 30/32, LRS and LRSL 29/32,
#    the current pair D10+LRS 31/32 (it misses L0286).  A repeat of D10, LRS, W0, L10 under the same load lost 1 to 4
#    laws per strategy (L10 32 -> 28): the 2 s limit is load-sensitive.
#  * runs8/agents/strategies/review/review_hard.json (reviewer, 2026-11-16, 8 agents on the machine, battery): the
#    six discriminating laws, two repeats: L10 6/6 and 6/6 (slowest 1.13 s), W0 5/6 and 5/6, O10 5/6 and 5/6,
#    D10 4/6 and 4/6, LRS 3/6 and 3/6; D10+LRS 5/6 (L0286 missed both times); L10+W0 6/6.
#  Their proofs translate (table.json: L10 32/32, W0 30/30) and compile in core Lean (review/review_lean.jsonl:
#  L10 on L0290 and L0286, W0 on L0248, 8.3-10.0 s each; the builder's D10 proof of L0248 did not compile in 60 s).
#  On the 60 'unsolved' laws (no casc proof within 3 s) L10, W0, D10 and LRS each prove 0 of 60 at 2 s
#  (s2_<name>_b00.jsonl; table.json rebuilt 2026-11-16 09:57:19): the portfolio changes speed, not reach.
PORTFOLIO = ("L10", "W0")
RECOMMENDATION_SOURCE = ("runs8/agents/strategies/table.json + runs8/agents/strategies/review/review_hard.json "
                         "(reviewer, 2026-11-16)")
CURRENT_PAIR = ("D10", "LRS")                     # p8.tptp.CLEAN's pair, for comparisons


def is_plain(args) -> bool:
    """the constraints that keep a refutation translatable by p8.lean_cert."""
    a = list(args)
    pairs = {(a[i], a[i + 1]) for i in range(len(a) - 1)}
    need = {("-av", "off"), ("-tgt", "off"), ("-p", "tptp")}
    banned = {"--mode", "-mode", "-ep", "--equality_proxy", "-sched", "--schedule"}
    return need <= pairs and not (banned & set(a))


def install(names=None) -> list:
    """registers strategies in p8.tptp.CLEAN so that p8.tptp.prove_many accepts their names.  A name that CLEAN
    already has is left as it is (and must have the same arguments).  Returns the names added."""
    added = []
    for n in (STRATS if names is None else names):
        if n in T.CLEAN:
            if list(T.CLEAN[n]) != list(STRATS[n]):
                raise ValueError(f"strategy {n} differs from p8.tptp.CLEAN[{n!r}]")
            continue
        T.CLEAN[n] = list(STRATS[n])
        added.append(n)
    return added


# ------------------------------------------------------------------ running
def make_jobs(problems: dict, names, timeout: float = 2.0) -> list:
    """problems: {id: tptp text}.  One job per (strategy, problem), id '<problem id>|<strategy>'."""
    if timeout > MAX_TIMEOUT:
        raise ValueError(f"timeout {timeout} > {MAX_TIMEOUT}")
    for n in names:
        if not is_plain(STRATS[n]):
            raise ValueError(f"{n} is not a plain strategy")
    return [{"id": f"{i}|{n}", "tptp": p, "args": STRATS[n], "timeout": timeout} for n in names for i, p in problems.items()]


def slices(jobs: list, size: int = MAX_BATCH) -> list:
    return [jobs[k:k + size] for k in range(0, len(jobs), size)]


def _done_ids(path: Path) -> set:
    if not path.exists():
        return set()
    out = set()
    for line in path.read_text().splitlines():
        try:
            out.add(json.loads(line)["id"])
        except Exception:
            pass
    return out


def run_jobs(jobs: list, tag: str, max_batches=None, budget_secs: float = 60.0, out_dir: Path = None, log=print) -> dict:
    """Runs the jobs in batches of at most MAX_BATCH through p8.tptp.run_batch with MAX_WORKERS workers.  Batch k
    writes <out_dir>/<tag>_b<kk>.jsonl (resumable: finished batches cost no prover call).  Every batch that ran is
    appended to <out_dir>/batches.jsonl with its wall time and the clock.  Stops before a new batch when
    max_batches have run in this call or budget_secs have passed.  Returns {job id: record} of all stored records."""
    out_dir = OUT if out_dir is None else Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    plan = out_dir / f"{tag}.plan.json"
    order = [j["id"] for j in jobs]
    if plan.exists():
        if json.loads(plan.read_text()) != order:
            raise ValueError(f"{plan.name} holds a different job list; use another tag")
    else:
        plan.write_text(json.dumps(order))
    t_all, ran, res = time.time(), 0, {}
    for k, part in enumerate(slices(jobs)):
        f = out_dir / f"{tag}_b{k:02d}.jsonl"
        todo = [j for j in part if j["id"] not in _done_ids(f)]
        if todo and (max_batches is None or ran < max_batches) and time.time() - t_all < budget_secs:
            t0 = time.time()
            T.run_batch(part, f, MAX_WORKERS, log)
            ran += 1
            with (out_dir / "batches.jsonl").open("a") as fh:
                fh.write(json.dumps({"tag": tag, "batch": k, "jobs": len(part), "ran": len(todo),
                                     "wall_secs": round(time.time() - t0, 1),
                                     "clock": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
            log(f"{tag} batch {k}: {len(todo)} jobs, {time.time() - t0:.0f}s wall")
        if f.exists():
            for line in f.read_text().splitlines():
                rec = json.loads(line)
                res[rec["id"]] = rec
    return res


def load(tags, out_dir: Path = None) -> dict:
    """{job id: record} from the stored batch files of the given tags."""
    out_dir = OUT if out_dir is None else Path(out_dir)
    res = {}
    for tag in tags:
        for f in sorted(out_dir.glob(f"{tag}_b[0-9][0-9].jsonl")):
            for line in f.read_text().splitlines():
                rec = json.loads(line)
                res[rec["id"]] = rec
    return res


# ------------------------------------------------------------------ the non-target test set
def test_set(n_unsolved: int = 60, seed: int = 8) -> dict:
    """ids below ID_LIMIT of runs8/sets/dev.json only.  proved: Vampire --mode casc found x = y in tier 1 (3 s) or
    tier 2 (20 s) of runs8/probe; unsolved: a seeded sample of the laws with no proof and no counter-model status in
    any tier.  Records of ids at or above ID_LIMIT are skipped without being parsed."""
    dev = json.loads((LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    low = {i: t for i, t in dev.items() if i < ID_LIMIT}
    proved, other = {}, set()
    for tier in (1, 2, 3):
        f = LAB / "runs8" / "probe" / f"triv_tier{tier}.jsonl"
        if not f.exists():
            continue
        for line in f.read_text().splitlines():
            m = re.match(r'\{"id": "(L\d+)"', line)
            if not m or m.group(1) not in low:
                continue
            r = json.loads(line)
            if r["status"] == "Theorem":
                if tier < 3:
                    proved.setdefault(r["id"], {"law": low[r["id"]], "casc_secs": r["secs"], "tier": tier})
                else:
                    other.add(r["id"])
            elif r["status"] != "Timeout":
                other.add(r["id"])
    rest = sorted(i for i in low if i not in proved and i not in other)
    pick = sorted(random.Random(seed).sample(rest, min(n_unsolved, len(rest))))
    return {"id_limit": ID_LIMIT, "seed": seed, "n_dev_below_limit": len(low), "n_unsolved_pool": len(rest),
            "excluded_other_status": sorted(other - set(proved)),
            "proved": {i: proved[i] for i in sorted(proved)}, "unsolved": {i: low[i] for i in pick}}


def problems_of(laws: dict) -> dict:
    """{id: law text} -> {id: TPTP problem 'law |= x = y'}"""
    from protected.phase5.terms5 import parse_law
    return {i: T.problem(parse_law(t)) for i, t in laws.items()}


# ------------------------------------------------------------------ analysis
def solved_sets(res: dict, ids, names) -> dict:
    return {n: {i for i in ids if res.get(f"{i}|{n}", {}).get("status") == "Theorem"} for n in names}


def summarise(res: dict, ids, names) -> list:
    """one row per strategy over the problems `ids`: jobs stored, proved, statuses, median / max seconds of the proofs."""
    rows = []
    for n in names:
        recs = [res[f"{i}|{n}"] for i in ids if f"{i}|{n}" in res]
        ok = sorted(r["secs"] for r in recs if r["status"] == "Theorem")
        st = {}
        for r in recs:
            st[r["status"]] = st.get(r["status"], 0) + 1
        rows.append({"strategy": n, "ran": len(recs), "proved": len(ok), "status": st,
                     "median_secs": (round(statistics.median(ok), 3) if ok else None),
                     "max_secs": (ok[-1] if ok else None)})
    return rows


def greedy_cover(solved: dict, first=()) -> list:
    """Greedy set cover.  solved: {name: set of problem ids}.  Strategies in `first` are taken first, in that order;
    then repeatedly the strategy adding most new problems (ties: more problems in total, then name), until nothing
    is added.  Returns [(name, newly covered, covered so far)]."""
    covered, out, left = set(), [], dict(solved)
    for n in first:
        new = left.pop(n) - covered
        covered |= new
        out.append((n, len(new), len(covered)))
    while left:
        n = max(sorted(left), key=lambda k: (len(left[k] - covered), len(left[k])))
        new = left.pop(n) - covered
        if not new:
            break
        covered |= new
        out.append((n, len(new), len(covered)))
    return out


def unique_solves(solved: dict) -> dict:
    """{name: sorted problems that no other strategy proved}"""
    return {n: sorted(i for i in s if not any(i in t for m, t in solved.items() if m != n)) for n, s in solved.items()}


def both_sets(sp: dict, su: dict, on_u) -> dict | None:
    """union of the solved sets on the proved and the unsolved set, ONLY over the strategies that ran on both sets.
    None when fewer than two strategies ran on the unsolved set: a cover or a 'unique' list over one strategy says
    nothing (the builder's table listed all 32 proved-set laws as 'unique' to L10, the only strategy run on the
    unsolved set; reviewer's fix, 2026-11-16)."""
    on_u = [n for n in on_u if n in sp]
    if len(on_u) < 2:
        return None
    return {n: sp[n] | su.get(n, set()) for n in on_u}


def translate(law_text: str, proof: str):
    """(True, Lean source) if p8.lean_cert.full_file translates the refutation of 'law |= x = y', else (False, why)."""
    from protected.phase5.terms5 import parse_law
    from p8 import lean_cert as L
    try:
        return True, L.full_file(parse_law(law_text), [(None, proof)])
    except Exception as e:                                          # CertError, or a parser failure: both mean "no"
        return False, f"{type(e).__name__}: {str(e)[:160]}"


def lean_compiles(path: Path, timeout: float = 60.0):
    """(ok, axioms line or error tail): Lean 4.35 core, no imports."""
    try:
        p = subprocess.run(LEAN + [str(path)], capture_output=True, text=True, timeout=timeout, encoding="utf-8",
                           errors="replace")
    except subprocess.TimeoutExpired:
        return False, "lean timeout"
    out = (p.stdout or "") + (p.stderr or "")
    ax = next((l.strip() for l in out.splitlines() if "axioms" in l), "")
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out and bool(ax)
    return ok, (ax if ok else out[-300:])


# ------------------------------------------------------------------ command line
def _testset() -> dict:
    return json.loads((OUT / "testset.json").read_text())


def cmd_set(a):
    ts = test_set(a.n_unsolved, a.seed)
    ts["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "testset.json").write_text(json.dumps(ts, indent=1))
    print(f"dev ids below {ID_LIMIT}: {ts['n_dev_below_limit']} | proved by casc (tiers 1-2): {len(ts['proved'])} | "
          f"unsolved pool {ts['n_unsolved_pool']}, sampled {len(ts['unsolved'])} | other status {ts['excluded_other_status']}")


def cmd_run(a):
    ts = _testset()
    laws = {i: v["law"] for i, v in ts["proved"].items()} if a.set == "proved" else ts["unsolved"]
    jobs = make_jobs(problems_of(laws), a.names, a.timeout)
    res = run_jobs(jobs, a.tag, a.max_batches, a.budget)
    for r in summarise(res, list(laws), a.names):
        print(r)


def _tags(repeat: bool = False, det: bool = False) -> list:
    """stored tags; tags starting with 'rep' are repeat runs (same jobs again, to see the timing noise) and tags
    starting with 'det' are instruction-limited runs; both are kept apart from the main table."""
    kind = lambda t: "det" if t.startswith("det") else "rep" if t.startswith("rep") else "main"
    want = "det" if det else "rep" if repeat else "main"
    return sorted(t for t in {f.name.rsplit("_b", 1)[0] for f in OUT.glob("*_b[0-9][0-9].jsonl")} if kind(t) == want)


def with_instruction_limit(args, millions: int) -> list:
    """the same strategy, stopped by Vampire after `millions` million executed instructions ('-i', needs Linux perf
    counters).  Unlike the wall-clock limit this does not depend on the load of the machine; the wall-clock timeout
    of the job stays as a backstop."""
    return list(args) + ["-i", str(int(millions))]


def cmd_det(a):
    """instruction-limited runs of the hard laws of the proved set, each job `--repeats` times in ONE batch:
    does '-i' work under WSL here, and are the verdicts the same in both repeats?"""
    ts = _testset()
    hard = list(json.loads((OUT / "table.json").read_text())["hard_ids"])
    probs = problems_of({i: ts["proved"][i]["law"] for i in hard})
    jobs = [{"id": f"{i}#{r}|{n}@i{a.instructions}", "tptp": probs[i], "timeout": a.timeout,
             "args": with_instruction_limit(STRATS[n], a.instructions)}
            for r in range(a.repeats) for n in a.names for i in hard]
    if len(jobs) > MAX_BATCH:
        raise ValueError(f"{len(jobs)} jobs: more than one batch")
    res = run_jobs(jobs, a.tag, 1, a.budget)
    for d in det_summary(res)["rows"]:
        print(d)


def det_summary(res: dict) -> dict:
    """{rows: [{strategy, law, runs: [[status, secs], ...]}], n_instruction_limit: records stopped by '-i'}"""
    by, n_il, warn = {}, 0, 0
    for jid, r in sorted(res.items()):
        left, n = jid.split("|")
        i = left.split("#")[0]
        tail = r.get("tail", "")
        il = "nstruction limit" in tail
        n_il += il
        warn += "perf_event_open" in (tail + r.get("proof", "")[:2000])
        by.setdefault((n, i), []).append(["InstructionLimit" if il else r["status"], r["secs"]])
    return {"rows": [{"strategy": n, "law": i, "runs": v} for (n, i), v in sorted(by.items())],
            "n_records": len(res), "n_instruction_limit": n_il, "n_perf_warnings": warn,
            "same_verdict_in_all_repeats": sum(1 for v in by.values() if len({x[0] for x in v}) == 1),
            "pairs": len(by)}


def cmd_lean(a):
    """translation of every stored proof (translate.jsonl), then Lean on a sample: per strategy the proofs with the
    most inference steps first (lean_checks.jsonl; resumable; stops after --budget seconds)."""
    from concurrent.futures import ThreadPoolExecutor
    ts = _testset()
    laws = {**{i: v["law"] for i, v in ts["proved"].items()}, **ts["unsolved"]}
    res = load(_tags())
    rows, src = [], {}
    for jid, r in sorted(res.items()):
        if r["status"] != "Theorem":
            continue
        i, n = jid.split("|")
        ok, s = translate(laws[i], r["proof"])
        steps = len(T.refutation_core(T.proof_steps(r["proof"])))
        rows.append({"id": i, "strategy": n, "translated": ok, "core_steps": steps, "why": None if ok else s})
        if ok:
            src[jid] = s
    (OUT / "translate.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    print(f"proofs {len(rows)}, translated {sum(r['translated'] for r in rows)}")
    cf = OUT / "lean_checks.jsonl"
    done = _done_ids(cf)
    by = {}
    for r in sorted(rows, key=lambda r: -r["core_steps"]):
        if r["translated"]:
            by.setdefault(r["strategy"], []).append(f"{r['id']}|{r['strategy']}")
    todo, k = [], 0
    while len(todo) < a.max_compile and any(len(v) > k for v in by.values()):   # round robin over the strategies
        for n in sorted(by):
            if len(by[n]) > k and by[n][k] not in done and len(todo) < a.max_compile:
                todo.append(by[n][k])
        k += 1
    (OUT / "lean").mkdir(exist_ok=True)
    t0 = time.time()

    def one(jid):
        if time.time() - t0 > a.budget:
            return None
        f = OUT / "lean" / (jid.replace("|", "_") + ".lean")
        f.write_text(src[jid], encoding="utf-8")
        t1 = time.time()
        ok, msg = lean_compiles(f)
        return {"id": jid, "lean_ok": ok, "msg": msg, "secs": round(time.time() - t1, 1)}

    with ThreadPoolExecutor(MAX_WORKERS) as ex, cf.open("a") as fh:
        for rec in ex.map(one, todo):
            if rec:
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
    recs = [json.loads(l) for l in cf.read_text().splitlines()] if cf.exists() else []
    print(f"lean checks stored {len(recs)}, ok {sum(r['lean_ok'] for r in recs)}")


def build_table() -> dict:
    ts = _testset()
    res = load(_tags())
    P, U = list(ts["proved"]), list(ts["unsolved"])
    names = [n for n in STRATS if any(k.endswith("|" + n) for k in res)]
    on_u = [n for n in names if any(f"{i}|{n}" in res for i in U)]
    tr = [json.loads(l) for l in (OUT / "translate.jsonl").read_text().splitlines()] if (OUT / "translate.jsonl").exists() else []
    lc = [json.loads(l) for l in (OUT / "lean_checks.jsonl").read_text().splitlines()] if (OUT / "lean_checks.jsonl").exists() else []
    sp, su = solved_sets(res, P, names), solved_sets(res, U, on_u)
    rows = []
    for rp in summarise(res, P, names):
        n = rp["strategy"]
        ru = next((r for r in summarise(res, U, [n])), None) if n in on_u else None
        t = [r for r in tr if r["strategy"] == n]
        c = [r for r in lc if r["id"].endswith("|" + n)]
        rows.append({"strategy": n, "args": " ".join(STRATS[n]),
                     "proved_set": f"{rp['proved']}/{rp['ran']}", "proved_median_secs": rp["median_secs"],
                     "proved_status": rp["status"],
                     "unsolved_set": (f"{ru['proved']}/{ru['ran']}" if ru else "not run"),
                     "unsolved_ids": sorted(su.get(n, [])),
                     "translated": f"{sum(r['translated'] for r in t)}/{len(t)}",
                     "lean_ok": f"{sum(r['lean_ok'] for r in c)}/{len(c)}",
                     "missed_proved_ids": sorted(set(P) - sp[n])})
    both = both_sets(sp, su, on_u)
    base = [n for n in ("D10", "LRS") if n in names]
    out = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "n_proved_set": len(P), "n_unsolved_set": len(U), "rows": rows,
           "cover_proved_set": greedy_cover(sp), "cover_proved_set_after_D10_LRS": greedy_cover(sp, base),
           "unique_proved_set": {n: v for n, v in unique_solves(sp).items() if v},
           "strategies_run_on_unsolved_set": on_u,
           "cover_both_sets": None if both is None else greedy_cover(both),
           "cover_both_sets_after_D10_LRS": None if both is None else greedy_cover(both, [n for n in base if n in both]),
           "unique_both_sets": None if both is None else {n: v for n, v in unique_solves(both).items() if v},
           "pair_D10_LRS": {"proved_set": len(sp.get("D10", set()) | sp.get("LRS", set())),
                            "unsolved_set": len(su.get("D10", set()) | su.get("LRS", set()))},
           "hard_ids": {i: {n: (res[f"{i}|{n}"]["secs"] if i in sp[n] else None) for n in names}
                        for i in P if any(i not in sp[n] for n in names) or ts["proved"][i]["casc_secs"] > 0.25},
           "translation_failures": [r for r in tr if not r["translated"]],
           "lean_failures": [r for r in lc if not r["lean_ok"]]}
    rep = load(_tags(repeat=True))                                  # the same jobs run a second time
    rn = [n for n in names if any(k.endswith("|" + n) for k in rep)]
    rs = solved_sets(rep, P, rn)
    out["repeat"] = {n: {"run1": len(sp[n]), "run2": len(rs[n]), "flipped": sorted(sp[n] ^ rs[n]),
                         "secs_run1_run2": {i: [res.get(f"{i}|{n}", {}).get("secs") if i in sp[n] else None,
                                                rep.get(f"{i}|{n}", {}).get("secs") if i in rs[n] else None]
                                            for i in out["hard_ids"]}} for n in rn}
    out["cover_proved_set_both_runs"] = greedy_cover({n: sp[n] & rs[n] for n in rn})
    det = load(_tags(det=True))
    out["det"] = det_summary(det) if det else None
    return out


def cmd_table(a):
    t = build_table()
    (OUT / "table.json").write_text(json.dumps(t, indent=1))
    L = [f"Written {t['written']}. Proved set: {t['n_proved_set']} laws (casc proof in tier 1-2); unsolved set: {t['n_unsolved_set']} laws. Timeout 2 s, 2 workers.", "",
         "| strategy | proved set | median s | unsolved set | lean_cert translated | Lean ok (sample) | missed in proved set |",
         "|---|---|---|---|---|---|---|"]
    for r in t["rows"]:
        L.append(f"| {r['strategy']} | {r['proved_set']} | {r['proved_median_secs']} | {r['unsolved_set']} {' '.join(r['unsolved_ids'])} | "
                 f"{r['translated']} | {r['lean_ok']} | {' '.join(r['missed_proved_ids'])} |")
    L += ["", "Arguments:"] + [f"- {r['strategy']}: `{r['args']}`" for r in t["rows"]]
    for k in ("cover_proved_set", "cover_proved_set_after_D10_LRS", "cover_both_sets", "cover_both_sets_after_D10_LRS"):
        if t[k] is None:
            L += ["", f"{k}: not computed (strategies run on the unsolved set: {t['strategies_run_on_unsolved_set']})"]
            continue
        L += ["", f"{k} (strategy, new, total): " + "; ".join(f"{n} +{a_} = {c}" for n, a_, c in t[k])]
    L += ["", f"pair D10+LRS: {t['pair_D10_LRS']}", f"unique_proved_set: {t['unique_proved_set']}",
          f"unique_both_sets: {t['unique_both_sets']}", "", "Seconds on the hard / discriminating laws of the proved set (None = not proved):"]
    names = [r["strategy"] for r in t["rows"]]
    L += ["| id | " + " | ".join(names) + " |", "|---|" + "---|" * len(names)]
    for i, d in t["hard_ids"].items():
        L.append(f"| {i} | " + " | ".join(str(d[n]) for n in names) + " |")
    L += ["", f"translation failures: {len(t['translation_failures'])}; Lean failures: {len(t['lean_failures'])}"]
    if t["repeat"]:
        L += ["", "Repeat run of the proved set (same jobs, second run; seconds are [run 1, run 2]):",
              "| strategy | run 1 | run 2 | flipped | " + " | ".join(t["hard_ids"]) + " |", "|---|---|---|---|" + "---|" * len(t["hard_ids"])]
        for n, d in t["repeat"].items():
            L.append(f"| {n} | {d['run1']} | {d['run2']} | {' '.join(d['flipped']) or '-'} | "
                     + " | ".join(str(d["secs_run1_run2"][i]) for i in t["hard_ids"]) + " |")
        L += ["", "cover of the proved set counting only laws proved in BOTH runs (strategy, new, total): "
              + "; ".join(f"{n} +{a_} = {c}" for n, a_, c in t["cover_proved_set_both_runs"])]
    if t.get("det"):
        d = t["det"]
        L += ["", f"Instruction-limited runs ('-i'): {d['n_records']} records, {d['n_instruction_limit']} stopped by the instruction "
              f"limit, {d['n_perf_warnings']} with a perf warning; same verdict in all repeats for "
              f"{d['same_verdict_in_all_repeats']} of {d['pairs']} (strategy, law) pairs.",
              "| strategy | law | runs [verdict, wall seconds] |", "|---|---|---|"]
        L += [f"| {r['strategy']} | {r['law']} | {r['runs']} |" for r in d["rows"]]
    (OUT / "table.md").write_text("\n".join(L) + "\n", encoding="utf-8")
    print("\n".join(L))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["set", "run", "lean", "table", "det"])
    ap.add_argument("--instructions", type=int, default=4000, help="det: limit in millions of instructions")
    ap.add_argument("--repeats", type=int, default=2)
    ap.add_argument("--tag", default="s1")
    ap.add_argument("--set", choices=["proved", "unsolved"], default="proved")
    ap.add_argument("--names", nargs="+", default=list(STRATS))
    ap.add_argument("--timeout", type=float, default=2.0)
    ap.add_argument("--max-batches", type=int, default=3)
    ap.add_argument("--budget", type=float, default=60.0)
    ap.add_argument("--n-unsolved", type=int, default=60)
    ap.add_argument("--seed", type=int, default=8)
    ap.add_argument("--max-compile", type=int, default=40)
    a = ap.parse_args(argv)
    try:
        from p8 import common as K
        K.low_priority()
    except Exception:
        pass
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
