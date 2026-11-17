"""Phase 8, obstruction channel: the ONLINE repair loop (research/LORA_BREAKTHROUGH_BRIEF.md section 2).

For every law of a set, and both orientations, starting from the empty clause program:
    check (exact: protected.phase6.clause6.check_law)
      accepted -> CERTIFIED program: a free magma with exceptional products in which the law holds (checker-accepted)
      rejected -> OBSTRUCTION (the failing branch) -> the proposer writes the repair clause -> append -> check again
The proposer is one of
    lora     q(repair | law, program, obstruction): the adapter generates the clause as text (k samples, the most
             frequent parsable one is taken); it is NOT restricted to the fixed repair grammar
    none     CEGIS choice 'no premises' at every step          all   CEGIS choice 'all premises' at every step
    rand     random edits: a uniformly random option of the fixed repair grammar (seeded)
    (breadth-first CEGIS over both choices is p8.deep8 mine)
--restarts R: R trajectories per law and orientation.  lora: trajectory 0 takes the most frequent parsable sample,
trajectory r >= 1 takes its own sample (a draw from q); rand: independent draws.  Trajectories that reach the same
program are merged (one check).  The checks of a law are counted over all its trajectories.
Provenance: the proposals of a round are written to disk before the next checker call (A5).  Checks run in worker
processes; a check that exceeds --check-secs is killed and counted as a timeout.
  python -m p8.hunt9 run --set <set> --name L1 --policy lora --adapter artifacts/phase8/rep_c1_act [--ids-file f]
  python -m p8.hunt9 table --set <set>
Outputs: runs8/hunt9/<set>/<name>/ (prov.json, round_<d>.json, states.json, hits.jsonl, log.jsonl).
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

from protected.phase5.terms5 import dual, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import deep8
from p8 import obs8
from p8 import variants as V

OUT = K.LAB / "runs8" / "hunt9"


def parse_long(text: str, nv: int, cap: int = 8000):
    """clausedsl6.parse_program without its limit of 600 characters (repair programs grow: the same grammar, the same
    parser; 2026-11-17: a third of the random-repair checks were 'too long' at 600)."""
    s = (text or "").strip().split("\n")[0].strip().rstrip(".")
    if not s or len(s) > cap:
        raise D.ParseError("empty or too long")
    return D._P(D._tokens(s), nv).program()


def check_state(law_text: str, program_text: str, mb: int) -> dict:
    """one exact check of a program text for an (already oriented) law text."""
    L = parse_law(law_text)
    nv = D.nvars(L)
    try:
        prog = parse_long(program_text, nv) if program_text else []
    except D.ParseError as e:
        return {"status": "unparsable", "why": str(e)[:80]}
    try:
        ok, why = C.check_law(L, prog, max_branches=mb, depth=2)
        ob = None if ok else V.obstruction(dict(C.FAIL))
    except RecursionError:
        ok, why, ob = False, "recursion", None
    if ok:
        return {"status": "accepted"}
    if ob is None:
        return {"status": "dead", "why": str(why)[:80]}
    k = len(ob[3])
    return {"status": "fail", "obstruction": obs8.trace(L, ob), "k": k,
            "options": [{"keep": list(kp), "clause": V.text(L, [V.repair_clause(ob, set(kp))])} for kp in deep8.options(k, True)],
            "facts": [V.text(L, [V.repair_clause((f[0], f[1], f[2], []), set())]) for f in ob[3]]}


def cmd_worker(a):
    jobs = json.loads(Path(a.jobs).read_text())
    done = set()
    if Path(a.out).exists():
        done = {json.loads(l)["id"] for l in Path(a.out).read_text().splitlines() if l.strip()}
    with open(a.out, "a") as fh:
        for j in jobs:
            if j["id"] in done:
                continue
            fh.write(json.dumps({"id": j["id"], "start": True}) + "\n")
            fh.flush()
            t0 = time.time()
            r = check_state(j["law"], j["program"], a.mb)
            r.update(id=j["id"], secs=round(time.time() - t0, 2))
            fh.write(json.dumps(r) + "\n")
            fh.flush()
    return 0


def run_checks(jobs: list, d: Path, tag: str, workers: int, mb: int, check_secs: float) -> dict:
    """{job id: result}; each worker handles a slice; a worker stuck on one job longer than check_secs is killed and
    restarted on the rest of its slice, the stuck job is a timeout."""
    res, procs = {}, []
    slices = [jobs[w::workers] for w in range(workers)]
    for w, sl in enumerate(slices):
        if not sl:
            continue
        jf, of = d / f"{tag}_w{w}.jobs.json", d / f"{tag}_w{w}.jsonl"
        jf.write_text(json.dumps(sl))
        procs.append({"w": w, "jf": jf, "of": of, "p": None, "n": len(sl), "seen": 0, "t": time.time()})
    env_cmd = [sys.executable, "-m", "p8.hunt9", "worker", "--mb", str(mb)]
    for pr in procs:
        pr["p"] = subprocess.Popen(env_cmd + ["--jobs", str(pr["jf"]), "--out", str(pr["of"])], cwd=K.LAB,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    active = list(procs)
    while active:
        time.sleep(0.5)
        for pr in list(active):
            lines = pr["of"].read_text().splitlines() if pr["of"].exists() else []
            if len(lines) != pr["seen"]:
                pr["seen"], pr["t"] = len(lines), time.time()
            finished = pr["p"].poll() is not None
            if finished:
                active.remove(pr)
                continue
            if time.time() - pr["t"] > check_secs:
                pr["p"].kill()
                pr["p"].wait()
                last = json.loads(lines[-1]) if lines else None
                if last is not None and last.get("start"):
                    with open(pr["of"], "a") as fh:
                        fh.write(json.dumps({"id": last["id"], "status": "timeout", "secs": check_secs}) + "\n")
                pr["t"] = time.time()
                pr["p"] = subprocess.Popen(env_cmd + ["--jobs", str(pr["jf"]), "--out", str(pr["of"])], cwd=K.LAB,
                                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for pr in procs:
        for l in pr["of"].read_text().splitlines():
            r = json.loads(l)
            if not r.get("start"):
                res[r["id"]] = r
    return res


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    laws_all = json.loads((K.LAB / "runs8" / "sets" / f"{a.set}.json").read_text())["laws"] if a.set != "pool" else \
        json.loads((obs8.OUT / "pool.json").read_text())
    ids = [i for i in Path(K.LAB / a.ids_file).read_text().strip().split(",") if i in laws_all] if a.ids_file else list(laws_all)
    if a.limit:
        ids = ids[:a.limit]
    d = OUT / a.set / a.name
    (d / "legs").mkdir(parents=True, exist_ok=True)
    sf = d / "states.json"
    if sf.exists():
        st = json.loads(sf.read_text())
    else:
        st = {}
        for i in ids:
            law = parse_law(laws_all[i])
            for o, L in (("law", law), ("dual", dual(law))):
                if D.x_ok(L):
                    for r in range(a.restarts):
                        st[f"{i}|{o}|{r}"] = {"law": show_law(L), "prog": [], "status": "active", "checks": 0}
    if not (d / "prov.json").exists():
        (d / "prov.json").write_text(json.dumps({
            "name": a.name, "set": a.set, "laws": len(ids), "policy": a.policy, "model": a.model if a.policy == "lora" else None,
            "adapter": a.adapter, "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.policy == "lora" and a.adapter else None,
            "arm": a.arm, "k": a.k, "T": a.T, "depth": a.depth, "mb": a.mb, "check_secs": a.check_secs, "prompt": deep8.PROMPT_ID,
            "restarts": a.restarts, "seed": a.seed,
            "started": K.now(), "code_sha256": K.sha_file(Path(__file__))}, indent=1))
    m = None
    hits = d / "hits.jsonl"
    solved = {json.loads(l)["id"] for l in hits.read_text().splitlines()} if hits.exists() else set()
    done_rounds = max((s.get("round", -1) for s in st.values()), default=-1) + 1
    for rnd in range(done_rounds, a.depth + 1):
        t0 = time.time()
        act = [k for k, s in st.items() if s["status"] == "active" and k.split("|")[0] not in solved]
        if not act:
            break
        rep, groups = {}, {}                      # trajectories of one law and orientation with the same program:
        for k in act:                             # one check (counted on the first of them), then distinct proposals
            key = (k.rsplit("|", 1)[0], " ; ".join(st[k]["prog"]))
            groups.setdefault(rep.setdefault(key, k), []).append(k)
        jobs = [{"id": k, "law": st[k]["law"], "program": " ; ".join(st[k]["prog"])} for k in groups]
        res = run_checks(jobs, d / "legs", f"r{rnd}", a.workers, a.mb, a.check_secs)
        need = []
        n_acc = 0
        for k, members in groups.items():
            s, r = st[k], res.get(k, {"status": "missing"})
            s["checks"] += 1
            for q in members:
                st[q]["round"] = rnd
                if r["status"] != "fail":
                    st[q]["status"] = r["status"]
            if r["status"] == "accepted":
                i = k.split("|")[0]
                if i not in solved:
                    solved.add(i)
                    n_acc += 1
                    with hits.open("a") as fh:
                        fh.write(json.dumps({"id": i, "o": k.split("|")[1], "r": k.split("|")[2], "law": s["law"],
                                             "program": " ; ".join(s["prog"]), "clauses": len(s["prog"]),
                                             "off_grammar": s.get("off_grammar", []),
                                             "law_checks": sum(x["checks"] for kk, x in st.items() if kk.split("|")[0] == i),
                                             "checks": s["checks"], "round": rnd, "time": K.now()}) + "\n")
            elif r["status"] == "fail":
                s["node"] = {x: r[x] for x in ("obstruction", "k", "options", "facts")}
                need.append(k)
        need = [k for k in need if k.split("|")[0] not in solved]
        props = {}
        if need and rnd < a.depth:
            import random
            ranked = {}                           # representative -> distinct proposals, best first
            if a.policy == "lora":
                from src import qwen5
                if m is None:
                    K.high_priority()
                    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
                prompts = [deep8.prompt(a.arm, st[k]["law"], " ; ".join(st[k]["prog"]), st[k]["node"], st[k]["node"],
                                        random.Random(k)) for k in need]
                for c0 in range(0, len(need), a.gen_batch):
                    part = need[c0:c0 + a.gen_batch]
                    outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=120,
                                          seed=a.seed * 100 + rnd, alphabet=deep8.ALPHABET, budget=30000)
                    for k, o in zip(part, outs):
                        texts = [x.strip().split("\n")[0].strip() for x in o]
                        ok = []
                        for x in texts:
                            try:
                                cs = parse_long(x, D.nvars(parse_law(st[k]["law"])), 2000)
                                if len(cs) == 1:
                                    ok.append(x)
                            except D.ParseError:
                                pass
                        ranked[k] = [t for t, _ in Counter(ok).most_common()]      # the mode first, then rarer draws
                        props[k] = {"texts": texts}
            else:
                for k in need:
                    opts = [x["clause"] for x in st[k]["node"]["options"]]
                    if a.policy == "rand":
                        random.Random(f"{a.seed}|{k}|{rnd}").shuffle(opts)
                    else:
                        opts = [opts[0 if a.policy == "none" else (1 if len(opts) > 1 else 0)]]
                    ranked[k] = opts
                    props[k] = {"texts": []}
            # the beam of a law and orientation for the next round: at most --restarts distinct programs, the children
            # of its failing states, taken round-robin (every state's first proposal, then every state's second, ...)
            by_lo, beam = {}, {}
            for k in need:
                by_lo.setdefault(k.rsplit("|", 1)[0], []).append(k)
            for lo, reps in by_lo.items():
                children, seen, n = [], set(), 0
                while len(children) < a.restarts and any(n < len(ranked[k]) for k in reps):
                    for k in reps:
                        if n < len(ranked[k]) and len(children) < a.restarts:
                            prog = list(st[k]["prog"]) + [ranked[k][n]]
                            if " ; ".join(prog) not in seen:
                                seen.add(" ; ".join(prog))
                                grammar = {x["clause"] for x in st[k]["node"]["options"]}
                                children.append({"parent": k, "pick": ranked[k][n], "prog": prog,
                                                 "off": list(st[k].get("off_grammar", [])) + [ranked[k][n] not in grammar]})
                    n += 1
                beam[lo] = children
            (d / f"round_{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "proposals": props,
                                                              "beam": {lo: [[c["parent"], c["pick"]] for c in cs]
                                                                       for lo, cs in beam.items()}}))        # A5
            for lo, children in beam.items():
                for j in range(a.restarts):
                    q = f"{lo}|{j}"
                    if j < len(children):
                        st[q].update(prog=children[j]["prog"], off_grammar=children[j]["off"], status="active")
                    else:
                        st[q]["status"] = "idle" if children else "no_proposal"
        elif need:
            for k in need:
                for q in groups[k]:
                    st[q]["status"] = "depth"
        for k in act:
            st[k].pop("node", None)
        tmp = sf.with_name("states.json.tmp")
        tmp.write_text(json.dumps(st))
        tmp.replace(sf)
        rec = {"round": rnd, "active": len(act), "checked": len(groups), "accepted_now": n_acc, "solved_total": len(solved),
               "proposed": len(props), "checks_total": sum(s["checks"] for s in st.values()),
               "off_grammar": sum(1 for k in act if st[k]["status"] == "active" and (st[k].get("off_grammar") or [False])[-1]),
               "secs": round(time.time() - t0, 1), "time": K.now()}
        with (d / "log.jsonl").open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        K.log(json.dumps(rec))
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return 2
    return 0


def cmd_table(a):
    print(f"{'run':<22}{'policy':<7}{'laws':>6}{'restarts':>9}{'checks':>9}{'solved':>7}  {'clauses of the certified programs':<34}"
          f"{'hits with an off-grammar step':>30}")
    for pf in sorted((OUT / a.set).glob("*/prov.json")):
        pv = json.loads(pf.read_text())
        hf = pf.parent / "hits.jsonl"
        hs = [json.loads(l) for l in hf.read_text().splitlines()] if hf.exists() else []
        st = json.loads((pf.parent / "states.json").read_text()) if (pf.parent / "states.json").exists() else {}
        off = sum(1 for h in hs if any(h.get("off_grammar", [])))
        print(f"{pf.parent.name:<22}{pv['policy']:<7}{pv['laws']:>6}{pv.get('restarts', 1):>9}{sum(s['checks'] for s in st.values()):>9}"
              f"{len(hs):>7}  {str(dict(sorted(Counter(h['clauses'] for h in hs).items()))):<34}{off:>30}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "worker", "table"])
    ap.add_argument("--set", default="pool")
    ap.add_argument("--ids-file", dest="ids_file", default="")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--name", default="L1")
    ap.add_argument("--policy", default="lora", choices=["lora", "none", "all", "rand"])
    ap.add_argument("--restarts", type=int, default=1)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=32)
    ap.add_argument("--arm", default="act", choices=list(deep8.ARMS))
    ap.add_argument("--model", default="Qwen3-1.7B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--depth", type=int, default=8)
    ap.add_argument("--mb", type=int, default=3000)
    ap.add_argument("--check-secs", dest="check_secs", type=float, default=10)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--jobs", default=None)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
