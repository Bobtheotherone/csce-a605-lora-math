"""Phase 8 probe (CPU, non-target laws only): is there anything in the clause channel beyond what the phase-6
symbolic arm reaches?  For each development law (train split, status HARD):
  1. greedy  = every mask, then greedy repairs (the phase-6 symbolic arm), up to --bg checker calls;
  2. uniform = unguided search in the full variant space V(L) (p8.variants), up to --bu checker calls, only if 1 failed.
Output: runs8/probe/depth_<tag>.jsonl (one line per law) and a summary table.  Resumable.
  python -m p8.probe_depth --n 60 --bg 600 --bu 1500 --workers 5 --tag a
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import random
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law
from protected.phase6 import clause6 as C
from p8 import common as K
from p8 import variants as V


class Timeout(Exception):
    pass


class TimedSearch(V.Search):
    def __init__(self, law, mb, depth, deadline):
        super().__init__(law, mb, depth)
        self.deadline = deadline

    def check(self, o, prog):
        if time.time() > self.deadline:
            raise Timeout()
        return super().check(o, prog)


def job(args):
    pool, law_text, bg, bu, mb, cap, seed = args
    K.low_priority()
    law = parse_law(law_text)
    out = {"pool": pool, "law": law_text, "ops": len(C.internal_nodes(law[1]))}
    for name, fn in (("greedy", lambda s: V.greedy(s, bg)), ("uniform", lambda s: V.uniform(s, bu, random.Random(seed)))):
        t0 = time.time()
        s = TimedSearch(law, mb, 2, t0 + cap)
        try:
            r = fn(s)
            timed_out = False
        except Timeout:
            r, timed_out = None, True
        rec = {"calls": s.calls, "secs": round(time.time() - t0, 1), "timeout": timed_out, "solved": r is not None}
        if r is not None:
            o, prog, kind = r
            L = s.orient[o]
            rec.update(kind=kind, orientation=o, clauses=len(prog), program=V.text(L, prog),
                       concrete=list(C.semantic_test(L, prog, trials=300)[:2]))
        out[name] = rec
        if r is not None:
            break
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=60)
    ap.add_argument("--bg", type=int, default=600)
    ap.add_argument("--bu", type=int, default=1500)
    ap.add_argument("--mb", type=int, default=3000)
    ap.add_argument("--cap", type=float, default=600, help="wall-clock seconds per arm and law")
    ap.add_argument("--workers", type=int, default=5)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--tag", default="a")
    a = ap.parse_args(argv)
    K.low_priority()
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    out = K.LAB / "runs8" / "probe" / f"depth_{a.tag}.jsonl"
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {json.loads(l)["law"] for l in out.read_text().splitlines()} if out.exists() else set()
    laws = K.dev_laws("train", ("HARD",))
    random.Random(a.seed).shuffle(laws)
    laws = laws[:a.n]
    jobs = [(p, t, a.bg, a.bu, a.mb, a.cap, a.seed) for p, t in laws if t not in done]
    K.log(f"probe_depth {a.tag}: {len(jobs)} laws to run of {len(laws)} (pool of {len(K.dev_laws('train', ('HARD',)))} non-target HARD laws)")
    with mp.get_context("spawn").Pool(a.workers) as pool, out.open("a") as fh:
        for i, r in enumerate(pool.imap_unordered(job, jobs)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            g, u = r["greedy"], r.get("uniform")
            K.log(f"{i + 1}/{len(jobs)} ops {r['ops']} greedy {'OK ' + g.get('kind', '') if g['solved'] else 'no'} ({g['calls']} calls, {g['secs']}s)"
                  + (f" | uniform {'OK' if u['solved'] else 'no'} ({u['calls']} calls, {u['secs']}s, clauses {u.get('clauses')})" if u else ""))
            if not K.on_ac():
                K.log("on battery: stopping (resumable)")
                pool.terminate()
                return 2
    summarize(out)
    return 0


def summarize(path):
    rows = [json.loads(l) for l in Path(path).read_text().splitlines()]
    n = len(rows)
    gm = [r for r in rows if r["greedy"]["solved"] and r["greedy"]["kind"] == "mask"]
    gr = [r for r in rows if r["greedy"]["solved"] and r["greedy"]["kind"] != "mask"]
    un = [r for r in rows if "uniform" in r and r["uniform"]["solved"]]
    rest = [r for r in rows if not r["greedy"]["solved"] and not r.get("uniform", {}).get("solved")]
    print(f"laws {n} | settled by a mask {len(gm)} | by greedy repair {len(gr)} | only by the uniform variant search {len(un)} | by none {len(rest)}")
    print("timeouts: greedy", sum(r["greedy"]["timeout"] for r in rows), "| uniform", sum(r.get("uniform", {}).get("timeout", False) for r in rows))
    for r in un:
        u = r["uniform"]
        print(f"  uniform-only: ops {r['ops']} calls {u['calls']} clauses {u['clauses']} concrete {u['concrete']} | {r['law']} || {u['program'][:200]}")


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 2 and sys.argv[1] == "summary":
        summarize(sys.argv[2])
    else:
        sys.exit(main())
