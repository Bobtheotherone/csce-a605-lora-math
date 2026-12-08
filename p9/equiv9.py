"""p9.equiv9: the finite half by implication: ALPS-OPEN laws that IMPLY a law ALPS certifies as NO_FINITE_MODEL.

If H |= F and F has no nontrivial finite model, H has none (a finite model of H is a finite model of F).  The
candidates come from the instance relation the other way round: an OPEN law H that is a substitution instance of a
NO_FINITE_MODEL law F (so F |= H for free).  For such a pair the converse H |= F often holds by the surjectivity
that H itself forces, and then the two laws are equivalent.  The converse is searched with the implication prover
of p9.implies on mask clauses of H (clauses that READ as H: statement C, item 2) and accepted only with a z3-checked
certificate (ground instances of H that imply the ground instance of F).

  python -m p9.equiv9 pairs --out runs9/fin/equiv_pairs.json            (stored universe only; seconds)
  python -m p9.equiv9 run   --pairs runs9/fin/equiv_pairs.json --out runs9/fin/equiv.jsonl [--wall 280]
  python -m p9.equiv9 table --out runs9/fin/equiv.jsonl
ALARM SET: an OPEN law with a nontrivial finite model on record must never get a certificate (it would contradict
ALPS's certificate for F or expose an unsound step here).
Symbolic; no model, no learning.  Human-written machinery: this module, p9.implies (2026-11-30), serendip10 (D3).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3" / "main"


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


def cmd_pairs(a):
    from protected.phase5.terms5 import parse_law
    from p8 import serendip10 as S10
    U = json.loads((D3 / "universe.json").read_text(encoding="utf-8"))
    olaws, cols = U["olaws"], U["columns"]
    finmod = {r["id"] for r in rj(LAB / "runs8/fin/open_all.jsonl") if r.get("found")}

    def status(j):
        return {x["status"] for x in cols[olaws[j]["col"]]["alps"]}
    D = S10.Dag(U)
    by = collections.defaultdict(list)
    for jF, o in enumerate(olaws):
        if "NO_FINITE_MODEL" not in status(jF):
            continue
        x, tt = parse_law(o["law"])
        path0 = S10._first_path(tt, x)
        if isinstance(tt, int) or path0 is None:
            continue
        for k in S10.vmatch(S10._template(tt), D.Ln, D.Rn, D.ISP, D.pairs).tolist():
            js = D.root_of.get(k)
            if not js:
                continue
            node = k
            for step in path0:
                node = D.T.L[node] if step == 0 else D.T.R[node]
            if node != 0:
                continue
            for jH in js:
                cH = cols[olaws[jH]["col"]]
                if jH == jF or cH["key"] == cols[olaws[jF]["col"]]["key"] or not cH["open_all"] or "OPEN" not in status(jH):
                    continue
                by[cH["open_all"][0]["id"]].append({"H": olaws[jH]["law"], "F": o["law"],
                                                    "F_ids": [h["id"] for h in cols[olaws[jF]["col"]]["hunt"]]})
    items = [{"id": oid, "finite_model_on_record": oid in finmod, "pairs": ps} for oid, ps in sorted(by.items())]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "items": items}), encoding="utf-8")
    print(f"ALPS-OPEN classes that are a substitution instance of a NO_FINITE_MODEL law: {len(items)} "
          f"({sum(len(i['pairs']) for i in items)} pairs); of them with a finite model on record (the alarm set): "
          f"{sum(1 for i in items if i['finite_model_on_record'])}; sha256 {sha(out)[:16]}")


_G = {}


def _task(i):
    from protected.phase5.terms5 import law_key, parse_law
    from p8 import serendip10 as S10
    from p8 import variants as V
    from p9 import implies
    from p9.conserv import reading
    it = _G["items"][i]
    c0 = time.process_time()
    rec = {"id": it["id"], "finite_model_on_record": it["finite_model_on_record"], "pairs": len(it["pairs"]), "tried": 0,
           "derivations": 0, "hit": None}
    for p in it["pairs"]:
        H = parse_law(p["H"])
        masks = list(V.all_masks(H))
        for m in masks[::-1][:3] + masks[:1]:                 # the three fullest masks, then the empty one
            text = V.text(H, [V.base_clause(H, m)])
            rd = reading(S10.parse_clauses(text)[0])
            if rd is None or law_key(rd) != law_key(H):
                continue                                      # only clauses that read as H prove H |= F
            rec["tried"] += 1
            cert = implies.certificate(text, p["F"])
            if "error" in cert:
                continue
            rec["derivations"] += 1
            z = implies.z3_check(cert)
            if z == "unsat":
                rec["hit"] = {"H": p["H"], "F": p["F"], "F_ids": p["F_ids"], "clause": text, "certificate": cert, "z3": z}
                break
        if rec["hit"]:
            break
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


def cmd_run(a):
    from p9 import pool9
    items = json.loads((LAB / a.pairs).read_text(encoding="utf-8"))["items"]
    _G["items"] = items
    out = LAB / a.out
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "pairs": a.pairs, "pairs_sha256": sha(LAB / a.pairs),
                                 "n": len(items), "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/equiv9.py", "p9/implies.py", "p9/wcheck.py")}}) + "\n")
    todo = [i for i, it in enumerate(items) if it["id"] not in done]
    print(f"{now()} {len(items)} classes, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": items[item]["id"], "finite_model_on_record": items[item]["finite_model_on_record"],
                   "pairs": len(items[item]["pairs"]), "tried": 0, "derivations": 0, "hit": None, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} classes, {k} killed at {a.per_task} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    hit = [r for r in rows if r["hit"]]
    print(f"file {a.out}: classes {len(rows)}; killed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}; clause "
          f"attempts {sum(r['tried'] for r in rows)}; derivations {sum(r['derivations'] for r in rows)}; classes with a "
          f"z3-checked certificate H |= F (finitely collapsing by ALPS's certificate for F): {len(hit)}")
    print("ALARM SET: classes with a finite model on record that got a certificate (must be 0):",
          sum(1 for r in hit if r["finite_model_on_record"]), "of", sum(1 for r in rows if r["finite_model_on_record"]),
          "such classes examined")
    print("instances of H per certificate:", dict(sorted(collections.Counter(len(r["hit"]["certificate"]["instances"])
                                                                              for r in hit).items())))
    print("ids:", " ".join(sorted(r["id"] for r in hit)))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.equiv9")
    ap.add_argument("cmd", choices=["pairs", "run", "table"])
    ap.add_argument("--pairs", default="runs9/fin/equiv_pairs.json")
    ap.add_argument("--out", default="runs9/fin/equiv.jsonl")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=40.0)
    a = ap.parse_args(argv)
    if a.cmd == "pairs":
        a.out = a.pairs if a.out == "runs9/fin/equiv.jsonl" else a.out
        cmd_pairs(a)
    elif a.cmd == "run":
        cmd_run(a)
    else:
        cmd_table(a)


if __name__ == "__main__":
    main()
