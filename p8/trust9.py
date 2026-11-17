"""Phase 8: David's trusted base for the artifacts (I2; course correction 2 of 2026-11-17).

A nontrivial law accepted by Vampire's saturation is SOLVER-accepted.  It becomes trusted when
  mc      a finite model is found and checked exactly by the finite model checker (p8.finmodel: two table checkers);
          `lean` then writes and compiles the kernel certificate (a `decide` proof on Fin n);
  lean    an explicit model is proved in Lean (term models: separate files).
  fin     searches a finite model for every distinct certified artifact of the labelled lattice, for the ledger
          artifacts and for the pool laws; runs8/trust/fin.jsonl (resumable): {law, found, n, method, table, secs}
  table   counts: how many accepted artifacts / training targets are trusted (mc) and how many are solver-only
  lean14  Lean certificates for the ledger artifacts that have a finite model
No answer file is read.  python -m p8.trust9 fin --workers 8 --sls 0.6 | table | lean14
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import sys
import time

from p8 import common as K

OUT = K.LAB / "runs8" / "trust"


def _one(args):
    law, sls = args
    from p8 import finmodel as F
    t0 = time.time()
    try:
        r = F.find_model(law, sls_secs=sls)
    except Exception as e:                                   # a search error is 'not found', never a claim
        return {"law": law, "found": False, "error": f"{type(e).__name__}: {e}"[:120], "secs": round(time.time() - t0, 2)}
    if r is None:
        return {"law": law, "found": False, "secs": round(time.time() - t0, 2)}
    tab = [[int(v) for v in row] for row in r["table"]]
    ok = F.check_table(tab, law).get("holds") if isinstance(F.check_table(tab, law), dict) else None
    slow = F.check_table_slow(tab, law)
    return {"law": law, "found": True, "n": len(tab), "method": r.get("method"), "table": tab, "check_fast": ok,
            "violations_slow": int(slow), "secs": round(time.time() - t0, 2)}


def laws_to_check(which: str) -> list:
    from p8 import conelora9 as CL
    out = []
    if which in ("ledger", "all"):
        rows = json.loads((CL.OUT / "ledger_confirmed.json").read_text())["rows"]
        out += sorted({r["E"][0] for r in rows if r["certified"]})
    if which in ("menus", "all"):
        for m in CL.load_menus(3):
            out += [m["G"][i] for i in m["V"]]
    if which in ("pool", "all"):
        for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
            out.append(json.loads(line)["law"])
    seen, uniq = set(), []
    for g in out:
        if g not in seen:
            seen.add(g)
            uniq.append(g)
    return uniq


def cmd_fin(a):
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / "fin.jsonl"
    done = {json.loads(l)["law"] for l in of.read_text().splitlines()} if of.exists() else set()
    todo = [g for g in laws_to_check(a.which) if g not in done]
    K.log(f"finite-model search: {len(todo)} laws ({len(done)} done), sls {a.sls} s, {a.workers} workers")
    with mp.Pool(a.workers) as pool, of.open("a") as fh:
        for n, r in enumerate(pool.imap_unordered(_one, [(g, a.sls) for g in todo], chunksize=4)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            if (n + 1) % 200 == 0:
                K.log(f"  {n + 1}/{len(todo)}")
    return cmd_table(a)


def records() -> dict:
    of = OUT / "fin.jsonl"
    return {r["law"]: r for r in (json.loads(l) for l in of.read_text().splitlines())} if of.exists() else {}


def trusted(r: dict) -> bool:
    return bool(r and r.get("found") and r.get("violations_slow") == 0)


def cmd_table(a):
    from p8 import conelora9 as CL
    rec = records()
    rows = json.loads((CL.OUT / "ledger_confirmed.json").read_text())["rows"]
    led = sorted({r["E"][0] for r in rows if r["certified"]})
    print(f"finite-model records: {len(rec)}; with an exactly checked model: {sum(trusted(r) for r in rec.values())}")
    print(f"ledger artifacts (14): searched {sum(g in rec for g in led)}, with a finite model {sum(trusted(rec.get(g)) for g in led)}")
    for g in led:
        r = rec.get(g)
        if trusted(r):
            ids = [x["open_id"] for x in rows if x["certified"] and x["E"][0] == g]
            print(f"    size {r['n']} ({r['method']}): {g}   entries {' '.join(ids)}")
    menus = CL.load_menus(3)
    nodes = [(m, i) for m in menus for i in m["V"]]
    searched = [(m, i) for m, i in nodes if m["G"][i] in rec]
    mc = [(m, i) for m, i in searched if trusted(rec[m["G"][i]])]
    print(f"accepted lattice nodes (training and held-out targets): {len(nodes)}; searched {len(searched)}; trusted by an exact finite "
          f"model {len(mc)} ({len(mc) / max(1, len(searched)):.1%}); solver-only {len(searched) - len(mc)}")
    laws_mc = sum(1 for m in menus if any(trusted(rec.get(m['G'][i])) for i in m["V"]))
    print(f"laws with at least one trusted target: {laws_mc} of {len(menus)}")
    return 0


def cmd_lean14(a):
    from p8 import conelora9 as CL
    from p8 import finmodel as F
    rec = records()
    rows = json.loads((CL.OUT / "ledger_confirmed.json").read_text())["rows"]
    led = sorted({r["E"][0] for r in rows if r["certified"]})
    d = K.LAB / "proofs" / "phase8" / "fin"
    d.mkdir(parents=True, exist_ok=True)
    out = []
    for k, g in enumerate(led):
        r = rec.get(g)
        if not trusted(r):
            continue
        path = d / f"LedgerArtifact{k}.lean"
        path.write_text(F.lean_certificate(r["table"], g, kernel=True, name=f"ledgerArtifact{k}"), encoding="utf-8")
        res = F.lean_compile(str(path), timeout=300)
        out.append({"G": g, "n": r["n"], "file": str(path.relative_to(K.LAB)), "lean": res})
        print(g, "| size", r["n"], "|", json.dumps(res)[:200])
    (OUT / "lean14.json").write_text(json.dumps({"written": K.now(), "rows": out}, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["fin", "table", "lean14"])
    ap.add_argument("--which", default="all", choices=["ledger", "menus", "pool", "all"])
    ap.add_argument("--sls", type=float, default=0.6)
    ap.add_argument("--workers", type=int, default=6)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
