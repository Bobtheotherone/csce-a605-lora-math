"""Phase 8: symbolic sweep of the frozen open list, clause channel (CONTROL arm; no model, no learning).

For every target of research/hunt_open_list.json: every mask of the law and of its dual, then greedy repairs
(p8.variants.greedy = the phase-6 symbolic arm), up to --budget checker calls and --cap seconds per law, exact
checker protected.phase6.clause6.check_law with the branch limit of the ladder (20,000).  A law with an accepted
program has a nontrivial infinite model (checker-accepted): it cannot be trivial, so it is taken off the collapse
channel; the others are the collapse channel's targets.  Results are CONTROL results (symbolic credit).
  python -m p8.sweep8 run --workers 6          resumable; runs8/sweep/clause.jsonl
  python -m p8.sweep8 table
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import subprocess
import time

from protected.phase5.terms5 import parse_law
from protected.phase6 import clause6 as C
from p8 import common as K
from p8 import variants as V
from p8.probe_depth import TimedSearch, Timeout

OUT = K.LAB / "runs8" / "sweep"


def job(args):
    eid, law_text, budget, mb, cap = args
    K.low_priority()
    law = parse_law(law_text)
    t0 = time.time()
    s = TimedSearch(law, mb, 2, t0 + cap)
    try:
        r = V.greedy(s, budget)
        timed_out = False
    except Timeout:
        r, timed_out = None, True
    rec = {"id": eid, "law": law_text, "calls": s.calls, "secs": round(time.time() - t0, 1), "timeout": timed_out,
           "accepted": r is not None}
    if r is not None:
        o, prog, kind = r
        L = s.orient[o]
        rec.update(kind=kind, orientation=o, clauses=len(prog), program=V.text(L, prog),
                   concrete=list(C.semantic_test(L, prog, trials=200)[:2]))
    return rec


def cmd_run(a):
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / "clause.jsonl"
    ol = K.open_list()
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    es = [e for e in ol["entries"] if e["target"] and e["id"] not in done]
    es.sort(key=lambda e: (not e["id"].startswith("E"), e["id"]))          # the order-five targets first
    head = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True, cwd=K.LAB).stdout.strip()
    (OUT / "clause_prov.json").write_text(json.dumps({"arm": "S-clause (masks, greedy repairs)", "budget_calls": a.budget, "max_branches": a.mb,
                                                       "cap_seconds": a.cap, "open_list_sha256": K.OPEN_LIST_SHA, "code_commit": head,
                                                       "started": K.now()}, indent=1))
    K.log(f"sweep: {len(es)} targets to run ({len(done)} done)")
    jobs = [(e["id"], e["law"], a.budget, a.mb, a.cap) for e in es]
    n_acc = 0
    with mp.get_context("spawn").Pool(a.workers) as pool, of.open("a") as fh:
        for i, r in enumerate(pool.imap_unordered(job, jobs)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            n_acc += r["accepted"]
            if (i + 1) % 100 == 0:
                K.log(f"  {i + 1}/{len(jobs)} targets, accepted in this run {n_acc}")
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    pool.terminate()
                    return 2
    K.log(f"sweep finished: {n_acc} accepted in this run")
    return 0


def cmd_one(a):
    """one target in this process; prints its record (used by run2, which enforces a wall-clock limit from outside)."""
    ol = K.open_list()
    e = next(x for x in ol["entries"] if x["id"] == a.id)
    print("REC " + json.dumps(job((e["id"], e["law"], a.budget, a.mb, a.cap))))
    return 0


def cmd_run2(a):
    """as run, but every target runs in its own child process that is killed after --wall seconds: single checker calls
    of run took up to 87 s on some laws, far beyond --cap, which is only tested between calls (2026-11-16 night)."""
    import sys
    from concurrent.futures import ThreadPoolExecutor
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / "clause.jsonl"
    ol = K.open_list()
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    es = [e for e in ol["entries"] if e["target"] and e["id"] not in done and e["id"].startswith(a.prefix)]
    head = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True, cwd=K.LAB).stdout.strip()
    (OUT / "clause_prov.json").write_text(json.dumps({"arm": "S-clause (masks, greedy repairs), one process per law", "budget_calls": a.budget,
                                                       "max_branches": a.mb, "cap_seconds": a.cap, "wall_seconds": a.wall,
                                                       "open_list_sha256": K.OPEN_LIST_SHA, "code_commit": head, "started": K.now()}, indent=1))
    K.log(f"sweep run2: {len(es)} targets to run ({len(done)} done)")

    def one(e):
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, "-m", "p8.sweep8", "one", "--id", e["id"], "--budget", str(a.budget), "--mb", str(a.mb),
                                "--cap", str(a.cap)], capture_output=True, text=True, timeout=a.wall, cwd=K.LAB)
            line = next((l for l in r.stdout.splitlines() if l.startswith("REC ")), None)
            if line:
                return json.loads(line[4:])
            return {"id": e["id"], "law": e["law"], "calls": 0, "secs": round(time.time() - t0, 1), "timeout": False,
                    "accepted": False, "error": (r.stderr or "")[-200:]}
        except subprocess.TimeoutExpired:
            return {"id": e["id"], "law": e["law"], "calls": -1, "secs": round(time.time() - t0, 1), "timeout": True,
                    "accepted": False, "killed": True}

    n_acc = 0
    with ThreadPoolExecutor(a.workers) as ex, of.open("a") as fh:
        for i, r in enumerate(ex.map(one, es)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            n_acc += r["accepted"]
            if (i + 1) % 200 == 0:
                K.log(f"  {i + 1}/{len(es)} targets, accepted in this run {n_acc}")
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    return 2
    K.log(f"sweep run2 finished: {n_acc} accepted in this run")
    return 0


def load() -> dict:
    of = OUT / "clause.jsonl"
    return {json.loads(l)["id"]: json.loads(l) for l in of.read_text().splitlines()} if of.exists() else {}


def cmd_table(a):
    rs = load()
    ol = K.open_list()
    n_t = sum(1 for e in ol["entries"] if e["target"])
    print(f"targets {n_t} | swept {len(rs)} | with a checker-accepted clause program {sum(r['accepted'] for r in rs.values())} "
          f"| time-capped without a program {sum(1 for r in rs.values() if r['timeout'] and not r['accepted'])}")
    for part, pre in (("order five", "E"), ("ALPS hard tier", "H")):
        sub = [r for i, r in rs.items() if i.startswith(pre)]
        acc = [r for r in sub if r["accepted"]]
        kinds = {}
        for r in acc:
            kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
        print(f"  {part}: swept {len(sub)}, accepted {len(acc)} {kinds}")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "run2", "one", "table"])
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--budget", type=int, default=1280)
    ap.add_argument("--mb", type=int, default=20000)
    ap.add_argument("--cap", type=float, default=60)
    ap.add_argument("--wall", type=float, default=8, help="run2: wall-clock limit of one law's process")
    ap.add_argument("--id", default=None)
    ap.add_argument("--prefix", default="H", help="run2: only targets whose id starts with this")
    a = ap.parse_args(argv)
    K.low_priority()
    if a.cmd in ("run", "run2") and not K.on_ac():
        K.log("on battery: not starting")
        return 2
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)
