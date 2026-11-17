"""Phase 8: symbolic finite-model sweep of a law set (CONTROL: no model, no learning).

For every law of runs8/sets/<set>.json: p8.finmodel.find_model (exhaustive sizes 2 and 3, the affine family over
Z_2..Z_30 and GF(4), GF(8), GF(9), stochastic local search on sizes 4..8).  A law with a nontrivial finite model is not
trivial and not Austin.  Each law runs in its own process with a wall limit.  Results: runs8/fin/<set>.jsonl
(resumable): {"id", "found", "n", "method", "table", "secs"}.  A model found here is a symbolic (control) result; it
is "checker-accepted" (two independent table checkers) until its Lean certificate compiles (p8.finmodel).
  python -m p8.fin_sweep8 run --set open_all --workers 10
  python -m p8.fin_sweep8 one --set open_all --id O0001
  python -m p8.fin_sweep8 table --set open_all
  python -m p8.fin_sweep8 lean --set open_all --limit 20
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from p8 import common as K

OUT = K.LAB / "runs8" / "fin"
SETS = K.LAB / "runs8" / "sets"


def load(set_name):
    return json.loads((SETS / f"{set_name}.json").read_text())["laws"]


def cmd_one(a):
    from p8 import finmodel as F
    law = load(a.set)[a.id]
    t0 = time.time()
    r = F.find_model(law, sls_secs=a.sls_secs)
    rec = {"id": a.id, "found": r is not None, "secs": round(time.time() - t0, 2)}
    if r is not None:
        tab = [[int(v) for v in row] for row in r["table"]]
        rec.update(n=int(r["n"]), method=r["method"], table=tab, slow_violations=int(F.check_table_slow(tab, law)))
    print("REC " + json.dumps(rec))
    return 0


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / f"{a.set}.jsonl"
    laws = load(a.set)
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    todo = [i for i in laws if i not in done]
    if a.limit:
        todo = todo[:a.limit]
    (OUT / f"{a.set}.prov.json").write_text(json.dumps({"arm": "finite-model sweep (symbolic control)", "set": a.set,
                                                        "sls_secs": a.sls_secs, "wall": a.wall, "started": K.now(),
                                                        "code_sha256": K.sha_file(K.LAB / "p8" / "finmodel.py")}, indent=1))
    K.log(f"finite sweep {a.set}: {len(todo)} laws to run ({len(done)} done)")

    def one(i):
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, "-m", "p8.fin_sweep8", "one", "--set", a.set, "--id", i, "--sls-secs", str(a.sls_secs)],
                               capture_output=True, text=True, timeout=a.wall, cwd=K.LAB)
            line = next((l for l in r.stdout.splitlines() if l.startswith("REC ")), None)
            if line:
                return json.loads(line[4:])
            return {"id": i, "found": False, "secs": round(time.time() - t0, 2), "error": (r.stderr or "")[-200:]}
        except subprocess.TimeoutExpired:
            return {"id": i, "found": False, "secs": round(time.time() - t0, 2), "killed": True}

    n = 0
    with ThreadPoolExecutor(a.workers) as ex, of.open("a") as fh:
        for k, r in enumerate(ex.map(one, todo)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            n += r["found"]
            if (k + 1) % 100 == 0:
                K.log(f"  {k + 1}/{len(todo)} laws, with a finite model {n}")
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    return 2
    K.log(f"finite sweep {a.set} finished: {n} of {len(todo)} laws with a nontrivial finite model")
    return 0


def records(set_name):
    of = OUT / f"{set_name}.jsonl"
    return [json.loads(l) for l in of.read_text().splitlines() if l.strip()] if of.exists() else []


def cmd_table(a):
    rs = records(a.set)
    ok = [r for r in rs if r["found"]]
    print(f"{a.set}: swept {len(rs)} of {len(load(a.set))}; with a nontrivial finite model {len(ok)}; "
          f"killed at the wall limit {sum(1 for r in rs if r.get('killed'))}; errors {sum(1 for r in rs if r.get('error'))}")
    print("  by method:", dict(Counter(r["method"].split(":")[0] for r in ok)))
    print("  by size:", dict(sorted(Counter(r["n"] for r in ok).items())))
    print("  second checker disagrees:", sum(1 for r in ok if r.get("slow_violations", 0) != 0))
    lf = OUT / f"{a.set}_lean.jsonl"
    if lf.exists():
        ls = [json.loads(l) for l in lf.read_text().splitlines() if l.strip()]
        print(f"  Lean certificates: compiled {sum(1 for r in ls if r['ok'])} of {len(ls)} tried")
    return 0


def cmd_lean(a):
    from p8 import finmodel as F
    laws = load(a.set)
    d = OUT / f"{a.set}_lean"
    d.mkdir(parents=True, exist_ok=True)
    lf = OUT / f"{a.set}_lean.jsonl"
    done = {json.loads(l)["id"] for l in lf.read_text().splitlines()} if lf.exists() else set()
    todo = [r for r in records(a.set) if r["found"] and r["id"] not in done]
    todo.sort(key=lambda r: r["n"])
    if a.limit:
        todo = todo[:a.limit]

    def one(r):
        src = F.lean_certificate(r["table"], laws[r["id"]], name=None)
        p = d / f"{r['id']}.lean"
        p.write_text(src, encoding="utf-8")
        c = F.lean_compile(str(p), timeout=a.wall)
        return {"id": r["id"], "n": r["n"], "ok": bool(c.get("ok")), "secs": c.get("secs"), "axioms": c.get("axioms"),
                "sha256": K.sha_file(p)}

    n = 0
    with ThreadPoolExecutor(a.workers) as ex, lf.open("a") as fh:
        for r in ex.map(one, todo):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            n += r["ok"]
    K.log(f"Lean: {n} of {len(todo)} certificates compiled")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "one", "table", "lean"])
    ap.add_argument("--set", default="open_all")
    ap.add_argument("--id", default=None)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--sls-secs", dest="sls_secs", type=float, default=1.2)
    ap.add_argument("--wall", type=float, default=60)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
