"""p9.vsearch: symbolic arms beyond a law's own masks, with the witness-aware checker as the acceptor.

The lab's probe of 2026-11-13 (p8.probe_depth, acceptor clause6.check_law) found greedy repairs on 4 of 34
development laws and nothing by the uniform search of the variant space V(L).  This module repeats the question
with p9.wcheck (v2: its failing branch is the obstruction a repair is read from) and adds the generalisation arm.

Arms, each for one law L (both orientations), each program checked AGAINST L ITSELF:
  gen      mask clauses of the generalisations of L (clausedsl6.generalizations: some occurrences of repeated
           variables renamed apart); such a clause reads as a law G with L an instance of G
  repair   for every mask: the mask clause, then up to --extra repair clauses read off the failing branch (head = the
           branch's root inputs, output = the value the law requires), with all of the branch's exceptional products
           as premises, then with none (the lab's greedy patcher is --extra 2)
  uniform  p8.variants.uniform: unguided search in V(L) (premise subsets, repair premise subsets), seeded
A per-law CPU cap stops the arm; a law it did not finish is recorded as capped.  On acceptance the exact evaluator
(D3) is run as independent evidence; a definite counterexample is recorded as a CONSISTENCY ALARM.

  python -m p9.vsearch run --arm gen|repair|uniform --laws runs9/msweep/dev_hard.jsonl --out runs9/vsearch/<name>.jsonl
                           [--cap 8] [--budget 600] [--extra 2] [--wall 280] [--only no-mask|all]
  python -m p9.vsearch table --out runs9/vsearch/<name>.jsonl
Symbolic control arms: no model, no learning.  Development laws unless --laws names a target sweep file, and that
only after this module is frozen.  Human-written machinery: this module, p9.wcheck (2026-11-30), p8.variants and
clausedsl6 (phases 6 and 8).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import os
import random
import signal
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
WCFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000, "max_branches": 20000}


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


class _Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise _Timeout()


def _make_search(law):
    from p8 import variants as V
    from p9 import wcheck as W

    class WSearch(V.Search):
        """p8.variants.Search with p9.wcheck as the acceptor and wcheck's failing branch as the obstruction."""

        def check(self, o, prog):
            L = self.orient[o]
            key = (o, V.text(L, prog))
            if key in self.cache:
                return self.cache[key]
            self.calls += 1
            try:
                ok, info, cert = W.wcheck(L, prog, **WCFG)
                ob = None if ok else V.obstruction(dict(W.FAIL))
            except RecursionError:
                ok, ob = False, None
            self.cache[key] = (bool(ok), ob)
            return self.cache[key]
    return WSearch(law, WCFG["max_branches"], 2)


def arm_gen(s, budget, gen_limit=40):
    from protected.phase6 import clause6 as C
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for G in D.generalizations(L, gen_limit):
            if not D.x_ok(G):
                continue
            for m in V.all_masks(G):
                if s.calls >= budget:
                    return None
                prog = [C.mask_clause(G, set(m))]
                ok, _ = s.check(o, prog)
                if ok:
                    return o, prog, "gen-mask"
    return None


def share_clause(c):
    """Full sharing: premises with syntactically equal inputs get ONE output variable (and one premise).  The lab's
    mask generator gives every masked node its own variable; the first adapter of 2026-11-30 (devA) wrote clauses of
    this shared form on held-out laws and wcheck accepted them.  Returns (clause, changed)."""
    from protected.phase6 import clause6 as C
    prem = [tuple(x) for x in c.prem]
    head = tuple(c.head)
    changed = False

    def sub(t, a, b):
        if isinstance(t, int):
            return b if t == a else t
        return (sub(t[0], a, b), sub(t[1], a, b))
    while True:
        hit = None
        for i in range(len(prem)):
            for j in range(i + 1, len(prem)):
                if prem[i][0] == prem[j][0] and prem[i][1] == prem[j][1] and prem[i][2] != prem[j][2] \
                        and isinstance(prem[i][2], int) and isinstance(prem[j][2], int):
                    hit = (i, j)
                    break
            if hit:
                break
        if not hit:
            break
        i, j = hit
        keep, drop = prem[i][2], prem[j][2]
        prem = [(sub(p, drop, keep), sub(q, drop, keep), sub(h, drop, keep)) for k, (p, q, h) in enumerate(prem) if k != j]
        head = tuple(sub(u, drop, keep) for u in head)
        changed = True
    return C.Clause(prem, head), changed


def arm_shared(s, budget):
    """Mask clauses with full sharing (only masks where sharing changes the clause)."""
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for m in V.all_masks(L):
            c, changed = share_clause(V.base_clause(L, m))
            if not changed:
                continue
            if s.calls >= budget:
                return None
            ok, _ = s.check(o, [c])
            if ok:
                return o, [c], "shared-mask"
    return None


def arm_drop(s, budget, shared=False):
    """Mask clauses with some premises DROPPED (the masked subterm becomes a free variable of the head): the mask
    clauses of the laws obtained from L by replacing subterms with variables.  p8.variants counts them in V(L) and
    only the uniform search ever sampled them; the adapter devA wrote accepted programs of this form on 2026-11-30.
    Fewest dropped premises first.  shared=True applies full sharing first."""
    from itertools import combinations
    from protected.phase6 import clause6 as C
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    for ndrop in (1, 2, 3):
        for o, L in s.orient.items():
            if not D.x_ok(L):
                continue
            for m in V.all_masks(L):
                c = V.base_clause(L, m)
                if shared:
                    c, _ = share_clause(c)
                k = len(c.prem)
                if k < ndrop:
                    continue
                for drop in combinations(range(k), ndrop):
                    if s.calls >= budget:
                        return None
                    prog = [C.Clause([p for i, p in enumerate(c.prem) if i not in drop], c.head)]
                    ok, _ = s.check(o, prog)
                    if ok:
                        return o, prog, "dropped-premise mask" + (" (shared)" if shared else "")
    return None


def arm_repair(s, budget, max_extra=2):
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for allp in (True, False):
            for m in V.all_masks(L):
                prog = [V.base_clause(L, m)]
                for _ in range(max_extra + 1):
                    if s.calls >= budget:
                        return None
                    ok, ob = s.check(o, prog)
                    if ok:
                        return o, prog, "mask" if len(prog) == 1 else "repair"
                    if ob is None:
                        break
                    prog = prog + [V.repair_clause(ob, set(range(len(ob[3]))) if allp else set())]
    return None


def _task(item):
    lid, law_text, tag, arm, cap, budget, extra, seed = item
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from p8 import variants as V
    from p8 import serendip10 as S10
    c0 = time.process_time()
    L0 = parse_law(law_text)
    rec = {"id": lid, "law": law_text, "tag": tag, "arm": arm, "ops": len(C.internal_nodes(L0[1])), "solved": False,
           "capped": False}
    s = _make_search(L0)
    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, cap)
    r = None
    try:
        if arm == "gen":
            r = arm_gen(s, budget)
        elif arm == "repair":
            r = arm_repair(s, budget, extra)
        elif arm == "shared":
            r = arm_shared(s, budget)
        elif arm == "drop":
            r = arm_drop(s, budget)
        elif arm == "dropshared":
            r = arm_drop(s, budget, shared=True)
        elif arm == "uniform":
            r = V.uniform(s, budget, random.Random(f"{seed}:{lid}"), max_extra=max(extra, 4))
    except _Timeout:
        rec["capped"] = True
    except Exception as e:                                   # noqa: BLE001
        rec["error"] = repr(e)[:200]
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    rec["calls"] = s.calls
    if r is not None:
        o, prog, kind = r
        L = s.orient[o]
        text = V.text(L, prog)
        rec.update(solved=True, kind=kind, orientation=o, clauses=len(prog), program=text)
        try:
            T = S10.Trees()
            model = S10.Model(T, S10.Prog(text), deadline=time.process_time() + 5)
            pool, _ = S10.build_pool(model, random.Random("pool:" + text))
            e = S10.test_law(model, L, pool, random.Random("law:" + text))
            rec["evaluator"] = [e["verdict"], e["tested"], e["unknown"]]
            if e["verdict"] == "reject":
                rec["alarm"] = {"env": e.get("env"), "value": e.get("value")}
        except Exception as e:                               # noqa: BLE001
            rec["evaluator"] = ["error", repr(e)[:60], 0]
    rec["secs"] = round(time.process_time() - c0, 2)
    rec["time"] = now()
    return rec


def cmd_run(a):
    src = [r for r in rj(LAB / a.laws) if "id" in r]
    last = {}
    for r in src:
        last[r["id"]] = r
    src = list(last.values())
    if a.only == "no-mask":
        src = [r for r in src if not r.get("w") and not r.get("c6")]
    items = [(r["id"], r["law"], r.get("tag", "?")) for r in src]
    if a.limit:
        items = items[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "arm": a.arm, "laws_file": a.laws, "only": a.only,
                                 "laws": len(items), "cap_s": a.cap, "budget_calls": a.budget, "extra": a.extra,
                                 "seed": a.seed, "wcheck_settings": WCFG, "host": os.uname().nodename,
                                 "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/vsearch.py", "p9/wcheck.py", "p8/variants.py",
                                                                      "protected/phase6/clausedsl6.py", a.laws)}}) + "\n")
    todo = [it + (a.arm, a.cap, a.budget, a.extra, a.seed) for it in items if it[0] not in done]
    print(f"{now()} arm {a.arm}: {len(items)} laws, {len(done)} done, {len(todo)} to do; cap {a.cap} s, budget "
          f"{a.budget} calls, {a.workers} workers, wall {a.wall} s", flush=True)
    from p9 import pool9
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item[0], "law": item[1], "tag": item[2], "arm": item[3], "ops": 0, "solved": False,
                   "capped": True, "calls": 0, "secs": a.cap, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    n, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.cap + 20, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {n} laws, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    print(f"file {a.out}: arm {head.get('arm')}, started {head.get('time')}, laws {len(rows)} of {head.get('laws')}, "
          f"cap {head.get('cap_s')} s, budget {head.get('budget_calls')} calls, extra {head.get('extra')}, "
          f"wcheck {str(head.get('sha256', {}).get('p9/wcheck.py'))[:12]}")
    n = len(rows)
    sol = [r for r in rows if r["solved"]]
    print(f"laws {n} | settled {len(sol)} | not settled {n - len(sol)} (capped {sum(r['capped'] for r in rows if not r['solved'])}, "
          f"budget or space exhausted {sum((not r['capped']) for r in rows if not r['solved'])}) | errors "
          f"{sum(1 for r in rows if r.get('error'))} | checker calls {sum(r['calls'] for r in rows)} | cpu "
          f"{sum(r['secs'] for r in rows):.0f} s")
    by = {}
    for r in sol:
        k = (r["kind"], r["clauses"])
        by[k] = by.get(k, 0) + 1
    print("settled by (kind, clauses):", dict(sorted(by.items())))
    ev = {}
    for r in sol:
        ev[r["evaluator"][0]] = ev.get(r["evaluator"][0], 0) + 1
    print("exact evaluator on the accepted programs:", ev, "| CONSISTENCY ALARMS:", sum(1 for r in sol if r.get("alarm")))
    print("settled by ops:", {o: f"{sum(1 for r in sol if r['ops'] == o)}/{sum(1 for r in rows if r['ops'] == o)}"
                             for o in sorted({r['ops'] for r in rows})})


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.vsearch")
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--arm", default="repair", choices=["gen", "repair", "uniform", "shared", "drop", "dropshared"])
    ap.add_argument("--laws", default="runs9/msweep/dev_hard.jsonl")
    ap.add_argument("--only", default="no-mask", choices=["no-mask", "all"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--cap", type=float, default=8.0)
    ap.add_argument("--budget", type=int, default=600)
    ap.add_argument("--extra", type=int, default=2)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    cmd_run(a) if a.cmd == "run" else cmd_table(a)


if __name__ == "__main__":
    main()
