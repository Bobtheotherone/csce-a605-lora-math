"""Phase 8 symbolic control arm: saturation-lemma restart (no model, no GPU).

A clean Vampire strategy runs on the law (plus the cuts proved so far, with the conjecture x = y) for b seconds
with '--show_active on'; p8/wsl_vampire_sat.py returns the clauses Vampire activated.  The Skolem-free positive
unit equations among them are consequences of the axioms (a clause that depends on the negated conjecture carries
a Skolem constant).  They are ranked by size, age and how often they were used as a parent of a later activated
clause, and the top k are returned as candidate lemmas (canonical equations, the form p8.chain.legs expects).

  candidates(law_text, cuts, k, b)      -> [canonical equation]           one law (control-arm interface)
  candidates_many(items, k, b, ...)     -> {id: {"cands", "status", ...}} many laws in one WSL call
  restart_loop(laws, total, ...)        -> {id: chain state}              the classical loop:
        saturate b_sat seconds -> rank -> p8.chain.legs proves cuts (and tries x = y) -> restart with the cuts
        as axioms, alternating the saturation strategy, until x = y is proved or `total` prover seconds are spent.

Every prover second (saturation runs and legs) is charged to the law's state["secs"].
Pilot (non-target development laws only):  python -m p8.satlemmas --arm plain|loop [--lo 0 --hi 20]
"""
from __future__ import annotations

import argparse
import json
import math
import subprocess
import time
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import chain as C
from p8 import common as K
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "sat-lemmas"
INPUT_RULES = ("cnf transformation", "input", "negated conjecture")
W_AGE, W_USE = 2.0, 1.5                       # score = size + W_AGE * age fraction - W_USE * log2(1 + uses)


# ------------------------------------------------------------------ running the saturation driver under WSL
def run_sat(jobs: list, out_path: Path, workers: int = 2, log=print) -> dict:
    """jobs: [{"id", "tptp", "args", "timeout" (whole seconds), "keep"}]; returns {id: record of wsl_vampire_sat}.
    Resumable through out_path (jsonl): ids already in the file are not run again, so use a fresh path per call."""
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    jf = out_path.with_suffix(".jobs.json")
    jf.write_text(json.dumps(jobs))
    to_wsl = lambda p: "/mnt/" + str(p.resolve()).replace(":", "").replace("\\", "/").replace("D/", "d/", 1)
    r = subprocess.run(["wsl", "-d", "Ubuntu", "--", "python3", f"{T.WSL_LAB}/p8/wsl_vampire_sat.py", T.VAMPIRE,
                        to_wsl(jf), to_wsl(out_path), str(workers)], capture_output=True, text=True)
    if r.returncode != 0:
        log("wsl sat driver failed:", (r.stderr or r.stdout)[-400:])
    res = {}
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            rec = json.loads(line)
            res[rec["id"]] = rec
    return res


# ------------------------------------------------------------------ parsing and ranking
def tsize(t) -> int:
    return 1 if not isinstance(t, tuple) else tsize(t[0]) + tsize(t[1])


def units_of(rec: dict) -> list:
    """[{"eq" (canonical), "key", "num", "rule", "uses", "age" (activation index), "size"}] from a driver record."""
    out = []
    for age, (num, formula, rule, parents, uses) in enumerate(rec.get("units", [])):
        u = T.parse_unit(formula)
        if u is None or not u[2] or T.has_skolem(u[0]) or T.has_skolem(u[1]):
            continue
        if u[0] == u[1]:
            continue
        eq = canon(u[0], u[1])
        out.append({"eq": eq, "key": show_law(eq), "num": num, "rule": rule, "uses": uses, "age": age,
                    "size": tsize(eq[0]) + tsize(eq[1])})
    return out


RANK_MODES = ("uses", "age", "size", "mix")
# Default "size": in the 40-law pilot loop it solved 30 (T = 6 s) and 31 (T = 10 s) laws against 29 and 29 for
# "uses" (runs8/agents/sat-lemmas/pilot_summary.json; the difference is 1-2 of 4 hard laws: weak evidence).
# "uses" has the best recall of the lemmas of stored clean proofs (rank_eval/rank_eval.json: 0.194 against 0.127
# at k = 8), so it is the mode to use when the question is "does it propose what a real proof used".
DEFAULT_MODE = "size"


def rank(units: list, law, cuts=(), k: int = 8, max_size: int | None = None, mode: str | None = None) -> list:
    """the k best candidate lemmas (canonical equations), best first.  Dropped: input clauses, the law, the cuts,
    x = y itself, duplicates, and equations larger than max_size.
    mode "uses": most often used as a parent of a later activated clause first (ties: older first);
         "age":  activation order;
         "size": size + W_AGE * age fraction - W_USE * log2(1 + uses), and max_size defaults to the law's size + 6;
         "mix":  size / 4 + W_AGE * age fraction - 2 * W_USE * log2(1 + uses)."""
    mode = mode or DEFAULT_MODE
    assert mode in RANK_MODES, mode
    law_key = show_law(canon(law[0], law[1]))
    known = {law_key} | {show_law(canon(c[0], c[1])) for c in cuts}
    if max_size is None and mode == "size":
        max_size = tsize(law[0]) + tsize(law[1]) + 6
    n = max(1, len(units))
    best = {}
    for u in units:
        eq = u["eq"]
        if u["rule"] in INPUT_RULES or u["key"] in known or (max_size is not None and u["size"] > max_size):
            continue
        if isinstance(eq[0], int) and isinstance(eq[1], int):
            continue
        lu = math.log2(1 + u["uses"])
        if mode == "uses":
            score = float(-u["uses"])
        elif mode == "age":
            score = float(u["age"])
        elif mode == "size":
            score = u["size"] + W_AGE * u["age"] / n - W_USE * lu
        else:
            score = u["size"] / 4 + W_AGE * u["age"] / n - 2 * W_USE * lu
        if u["key"] not in best or (score, u["age"]) < best[u["key"]][:2]:
            best[u["key"]] = (score, u["age"], eq)
    return [e for _, _, e in sorted(best.values(), key=lambda x: (x[0], x[1]))[:k]]


def _eq(c):
    return parse_law(c) if isinstance(c, str) else c


def candidates_many(items: dict, k: int = 8, b: int = 1, out_path: Path | None = None, strategy: str = "D10",
                    workers: int = 2, keep: int = 3000, log=print, mode: str | None = None) -> dict:
    """items: {id: (law_text, cuts)}.  One saturation run of b whole seconds per law (conjecture x = y).
    Returns {id: {"cands": [canonical eq], "status", "secs", "n_active", "n_units", "proof" (if x = y was proved)}}."""
    if out_path is None:
        out_path = OUT / "cand" / f"cand_{time.time_ns()}.jsonl"
    jobs, laws = [], {}
    for i, (law_text, cuts) in items.items():
        law, cs = parse_law(law_text), [_eq(c) for c in cuts]
        laws[i] = (law, cs)
        jobs.append({"id": i, "tptp": T.multi_problem(law, cs, []), "args": T.CLEAN[strategy],
                     "timeout": max(1, int(b)), "keep": keep})
    res = run_sat(jobs, out_path, workers, log)
    out = {}
    for i, (law, cs) in laws.items():
        r = res.get(i, {})
        us = units_of(r)
        out[i] = {"cands": rank(us, law, cs, k, mode=mode), "status": r.get("status", "Missing"),
                  "secs": r.get("secs", float(max(1, int(b)))), "n_active": r.get("n_active", 0), "n_units": len(us)}
        if r.get("status") == "Theorem":
            out[i]["proof"] = r["proof"]
    return out


def candidates(law_text: str, cuts=(), k: int = 8, b: int = 1, strategy: str = "D10", out_path: Path | None = None,
               mode: str | None = None) -> list:
    """Control-arm interface: the top-k saturation lemmas of one law (given the cuts proved so far) as canonical
    equations.  Costs one Vampire run of b whole seconds; an empty list means nothing usable was activated."""
    return candidates_many({"one": (law_text, list(cuts))}, k, b, out_path, strategy, workers=1, mode=mode)["one"]["cands"]


# ------------------------------------------------------------------ the loop
def restart_loop(laws: dict, total: float, out_dir: Path, tag: str, b_sat: int = 1, b_leg: int = 1, k: int = 8,
                 workers: int = 2, sat_strategies=("D10", "LRS"), leg_strategies=("D10",), max_rounds: int = 8,
                 leg_rounds: int = 2, log=K.log, mode: str | None = None) -> dict:
    """laws: {id: law text}.  Returns {id: chain state} (p8.chain format, plus "how" and "trace").  A law stops when
    x = y is proved (by a saturation run or by a leg) or when its `total` prover seconds are spent."""
    out_dir = Path(out_dir)
    states = {i: C.new_state(t) for i, t in laws.items()}
    for s in states.values():
        s["how"], s["trace"] = None, []
    for rnd in range(max_rounds):
        strat = sat_strategies[rnd % len(sat_strategies)]
        jobs = []
        for i, s in states.items():
            rem = total - s["secs"]
            if s["solved"] or rem < 1:
                continue
            jobs.append({"id": i, "tptp": T.multi_problem(parse_law(s["law"]), s["cuts"], []), "args": T.CLEAN[strat],
                         "timeout": int(min(b_sat, rem)), "keep": 3000})
        if not jobs:
            break
        res = run_sat(jobs, out_dir / f"{tag}_sat{rnd}.jsonl", workers, log)
        cands = {}
        for j in jobs:
            i, s, r = j["id"], states[j["id"]], res.get(j["id"], {})
            s["secs"] = round(s["secs"] + r.get("secs", j["timeout"]), 2)
            if r.get("status") == "Theorem":
                s["solved"], s["how"] = True, f"sat{rnd}:{strat}"
                s["proofs"].append((None, r["proof"]))
                s["trace"].append([rnd, strat, "solved", r.get("n_active", 0), 0])
                continue
            cs = rank(units_of(r), parse_law(s["law"]), s["cuts"], k, mode=mode)
            s["trace"].append([rnd, strat, r.get("status", "Missing"), r.get("n_active", 0), len(cs)])
            if cs and total - s["secs"] >= 1:
                cands[i] = cs
        if cands:
            before = {i: len(states[i]["cuts"]) for i in cands}
            C.legs(states, cands, b_leg, out_dir, f"{tag}_leg{rnd}", workers, max_rounds=leg_rounds, budget=total,
                   strategies=leg_strategies)
            for i in cands:
                s = states[i]
                if s["solved"] and s["how"] is None:
                    s["how"] = f"leg{rnd}"
                s["trace"][-1].append(len(s["cuts"]) - before[i])
        log(f"round {rnd} ({strat}): solved {sum(s['solved'] for s in states.values())} of {len(states)}")
    return states


# ------------------------------------------------------------------ pilot on non-target development laws
def pilot_laws(n_max: int = 40) -> dict:
    """ids below L0300 of runs8/sets/dev.json: first the laws a portfolio run proved (runs8/probe/triv_tier1/2,
    hardest first), then the rest in id order; plus the laws tier 2 proved (only those below L0300)."""
    dev = json.loads((K.LAB / "runs8/sets/dev.json").read_text())["laws"]
    ok = lambda i: i < "L0300"
    proved = {}
    for tier in (1, 2):
        for line in (K.LAB / f"runs8/probe/triv_tier{tier}.jsonl").read_text().splitlines():
            r = json.loads(line)
            if r.get("status") == "Theorem" and ok(r["id"]) and r["id"] not in proved:
                proved[r["id"]] = (tier, r["secs"])
    order = sorted(proved, key=lambda i: (-proved[i][0], -proved[i][1]))
    rest = [i for i in sorted(dev) if ok(i) and i not in proved]
    ids = (order + rest)[:n_max]
    return {i: {"law": dev[i], "tier": proved.get(i, (0, None))[0], "casc_secs": proved.get(i, (0, None))[1]} for i in ids}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arm", required=True, choices=("plain", "loop", "table"))
    ap.add_argument("--n", type=int, default=30)
    ap.add_argument("--lo", type=int, default=0)
    ap.add_argument("--hi", type=int, default=10 ** 6)
    ap.add_argument("--total", type=int, default=6, help="prover seconds per law (both arms)")
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--b_sat", type=int, default=1, help="seconds of one saturation run (loop arm)")
    ap.add_argument("--b_leg", type=int, default=1, help="seconds of one lemma leg (loop arm)")
    ap.add_argument("--leg_rounds", type=int, default=2)
    ap.add_argument("--rank", default=DEFAULT_MODE, choices=RANK_MODES)
    ap.add_argument("--dir", default="pilot", help="output folder under runs8/agents/sat-lemmas/")
    a = ap.parse_args()
    pdir = OUT / a.dir
    pdir.mkdir(parents=True, exist_ok=True)
    sel = pilot_laws(a.n)
    (pdir / "laws.json").write_text(json.dumps(sel, indent=1))
    ids = list(sel)[a.lo:a.hi]
    part = f"{a.lo}_{min(a.hi, len(sel))}"
    if a.arm == "plain":                                   # equal budget: total / 2 seconds for each of D10 and LRS
        probs = {i: T.problem(parse_law(sel[i]["law"])) for i in ids}
        res = T.prove_many(probs, pdir / f"plain_{part}.jsonl", a.total // 2, ("D10", "LRS"), 2, K.log)
        out = {i: {"solved": r["status"] == "Theorem", "secs": r["secs"], "strategy": r.get("strategy")} for i, r in res.items()}
        (pdir / f"plain_{part}.summary.json").write_text(json.dumps({"written": K.now(), "total": a.total, "res": out}, indent=1))
        K.log("plain solved", sum(v["solved"] for v in out.values()), "of", len(out))
    elif a.arm == "loop":
        st = restart_loop({i: sel[i]["law"] for i in ids}, a.total, pdir, f"loop_{part}", b_sat=a.b_sat, b_leg=a.b_leg,
                          k=a.k, leg_rounds=a.leg_rounds, mode=a.rank)
        C.dump_states(st, pdir / f"loop_{part}.states.json")
        out = {i: {"solved": s["solved"], "secs": s["secs"], "how": s["how"], "cuts": [show_law(c) for c in s["cuts"]],
                   "legs": s["legs"], "trace": s["trace"]} for i, s in st.items()}
        (pdir / f"loop_{part}.summary.json").write_text(json.dumps(
            {"written": K.now(), "total": a.total, "k": a.k, "b_sat": a.b_sat, "b_leg": a.b_leg,
             "leg_rounds": a.leg_rounds, "rank": a.rank, "res": out}, indent=1))
        K.log("loop solved", sum(v["solved"] for v in out.values()), "of", len(out))
    else:
        plain, loop = {}, {}
        for f in sorted(pdir.glob("plain_*.summary.json")):
            plain.update(json.loads(f.read_text())["res"])
        for f in sorted(pdir.glob("loop_*.summary.json")):
            loop.update(json.loads(f.read_text())["res"])
        rows = []
        for i in sel:
            p, l = plain.get(i), loop.get(i)
            rows.append({"id": i, "tier": sel[i]["tier"], "casc_secs": sel[i]["casc_secs"],
                         "plain": None if p is None else p["solved"], "plain_secs": None if p is None else p["secs"],
                         "loop": None if l is None else l["solved"], "loop_secs": None if l is None else l["secs"],
                         "how": None if l is None else l["how"], "n_cuts": None if l is None else len(l["cuts"])})
        both = [r for r in rows if r["plain"] is not None and r["loop"] is not None]
        summ = {"written": K.now(), "n_selected": len(sel), "n_both_arms": len(both),
                "plain_solved": sum(r["plain"] for r in both), "loop_solved": sum(r["loop"] for r in both),
                "loop_only": [r["id"] for r in both if r["loop"] and not r["plain"]],
                "plain_only": [r["id"] for r in both if r["plain"] and not r["loop"]],
                "loop_solved_by_leg_or_after_cut": [r["id"] for r in both if r["loop"] and r["n_cuts"]],
                "laws_with_cuts": sum(1 for r in both if r["n_cuts"]), "rows": rows}
        (pdir / "table.json").write_text(json.dumps(summ, indent=1))
        print("id     tier casc_s plain  p_secs loop   l_secs cuts how")
        for r in rows:
            print(f"{r['id']}  {r['tier']}   {str(r['casc_secs']):>6} {str(r['plain']):5}  {str(r['plain_secs']):>6} "
                  f"{str(r['loop']):5}  {str(r['loop_secs']):>6} {str(r['n_cuts']):>4} {r['how']}")
        print({k: v for k, v in summ.items() if k != "rows"})


if __name__ == "__main__":
    main()
