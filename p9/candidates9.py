"""p9.candidates9: the ALPS-OPEN classes for which this lab holds BOTH halves of an Austin classification, from
stored files only.

  python -m p9.candidates9 [--out runs9/fin/austin_candidates.json]

Finite half ("every finite model is trivial"), one of two kinds:
  derivation    a derivation of p8.fintheory accepted by its independent checker, stored by p9.fin9 / p9.finhint
                (and re-checked here from the stored derivation)
  implication   the law implies a law that ALPS certifies as NO_FINITE_MODEL; the implication has a certificate
                (substitution instances of the open law) that p9.implies.z3_check and p9.ccheck.entails both accept,
                stored by p9.zimp (and re-checked here).  This kind rests on ALPS's certificate for the implied law.
Infinite half ("a nontrivial model exists"):
  kernel   a Lean-kernel-checked model recorded on the laptop (proofs/phase8/LedgerSettled.lean, runs8/repair/open_lean*.json)
  clause   a clause program accepted by p9.wcheck today (ledger v2, shared-mask and dropped-premise runs)
Nothing here is new evidence; it is the join, with the labels each half carries.  Not included, and required before a
claim (rule A7): the Lean compile of the finite half (no Lean on the workstation), the ALPS judge, the public-record
check of the day.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="runs9/fin/austin_candidates.json")
    a = ap.parse_args(argv)
    from protected.phase5.terms5 import class_key, parse_law, show_law
    from p8 import fintheory as F
    oa = json.loads((LAB / "runs8/sets/open_all.json").read_text(encoding="utf-8"))["laws"]
    U = json.loads((LAB / "runs8/swarm/D3/main/universe.json").read_text(encoding="utf-8"))
    col = {c["key"]: c for c in U["columns"]}
    finmod = {r["id"] for r in rj(LAB / "runs8/fin/open_all.jsonl") if r.get("found")}
    # finite half: every stored PROVED + checked row of today
    fin = {}
    for f in sorted((LAB / "runs9/fin").glob("*.jsonl")):
        for r in rj(f):
            if "id" not in r or r["id"] not in oa:       # development rows are not open_all entries
                continue
            if r.get("status") == "PROVED" and r.get("checked"):
                fin.setdefault(r["id"], []).append({"file": str(f.relative_to(LAB)), "arm": "plain (v1)", "secs": r.get("secs")})
            for arm, v in r.items():
                if isinstance(v, dict) and v.get("status") == "PROVED" and v.get("checked"):
                    fin.setdefault(r["id"], []).append({"file": str(f.relative_to(LAB)), "arm": arm, "secs": v.get("secs")})
    # finite half by implication into a NO_FINITE_MODEL law (p9.zimp sweep)
    from p9 import ccheck, implies
    imp = {}
    for r in rj(LAB / "runs9/zimp/sweep_open.jsonl"):
        for h in r.get("hits", []) if "id" in r else []:
            c = h["certificate"]
            imp.setdefault(r["id"], []).append({"implies": h["F"], "implied_ids": h["F_ids"], "law_as_used": h["H"],
                                                "instances": c["instances"], "U": c["U"], "L": c["L"],
                                                "z3_check_now": implies.z3_check(c), "ccheck_now": bool(ccheck.entails(c))})
    eqm = {}
    f = LAB / "runs9/zimp/open_equiv_checked.json"
    if f.exists():
        for r in json.loads(f.read_text())["rows"]:
            if r.get("model"):
                eqm[r["id"]] = r["model"]
    # infinite half
    kern = json.loads((LAB / "runs9/fin/kernel_models_open_all.json").read_text())["kernel_model_open_all"]
    clause = {}
    led = json.loads((LAB / "runs9/ledger/level3_v2.json").read_text(encoding="utf-8"))["entries"]
    for e in led:
        for oid in e["open_all_ids"]:
            clause.setdefault(oid, []).append({"source": "ledger v2 (" + ("instance" if e["instance_of"] else "implication") + ")",
                                               "program": e["program"], "made_for": e["program_homes"][:2]})
    for f, name in (("main_shared.jsonl", "shared mask"), ("main_drop.jsonl", "dropped-premise mask")):
        for r in rj(LAB / "runs9/vsearch" / f):
            if r.get("solved") and r.get("tag") == "open_all":
                clause.setdefault(r["id"].split(":")[-1], []).append({"source": name + " (wcheck, exact evaluator " +
                                                                               str(r.get("evaluator", ["?"])[0]) + ")",
                                                                     "program": r["program"], "orientation": r["orientation"]})
    out = []
    for oid in sorted(set(fin) | set(imp)):
        law = show_law(parse_law(oa[oid]))
        c = col.get(str(class_key(parse_law(oa[oid]))))
        status = "+".join(sorted({x["status"] for x in c["alps"]})) if c else "?"
        lean = LAB / "runs9/fin/lean" / f"{oid}.lean"
        der = LAB / "runs9/fin/lean" / f"{oid}_derivation.json"
        recheck = None
        if der.exists():
            d = json.loads(der.read_text())
            recheck = list(F.check(d["derivation"], d["law"], d["orientation"]))
        kind = "derivation" if oid in fin else "implication"
        cm = list(clause.get(oid, [])[:4])
        if oid in eqm:
            cm.append({"source": "program of the equivalent hard-tier law (wcheck, clause6, functional, exact evaluator "
                                 + str(eqm[oid].get("evaluator")) + ")", "program": eqm[oid]["program"],
                       "made_for": eqm[oid].get("home")})
        both = bool(kern.get(oid) or cm)
        rec = {"id": oid, "law": law, "alps_status": status, "finite_model_on_record": oid in finmod,
               "finite_half": {"kind": kind, "runs": fin.get(oid, []), "independent_checker_on_stored_derivation": recheck,
                               "lean_core": str(lean.relative_to(LAB)) if lean.exists() else None,
                               "lean_core_sha256": sha(lean) if lean.exists() else None,
                               "lean_compiled": False, "by_implication": imp.get(oid, [])},
               "infinite_half": {"kernel_checked_model": kern.get(oid), "clause_models": cm},
               "both_halves": both,
               "label": (("candidate Austin law" if both else "finitely collapsing, no model in the lab") + "; checker-accepted; "
                         + ("Lean replay of the finite half pending" if kind == "derivation" else
                            "finite half rests on ALPS's NO_FINITE_MODEL certificate for the implied law plus a doubly checked implication")
                         + "; ALPS judge not run; public record beyond ALPS not checked")}
        out.append(rec)
    p = LAB / a.out
    p.write_text(json.dumps({"written": time.strftime("%Y-%m-%d %H:%M:%S"), "candidates": out,
                             "replay_on_the_laptop": [
                                 "core certificate (about 1 s each): lean.exe +leanprover/lean4:v4.35.0 <lab>/runs9/fin/lean/<id>.lean",
                                 "Mathlib wrapper: from mdtools/lean/MDProofs, lake env lean <absolute path of <id>_mathlib.lean>",
                                 "then record sha256 and axioms as in runs8/swarm/A4/lean_batch.py"]}, indent=1), encoding="utf-8")
    print(f"wrote {a.out} (sha256 {sha(p)[:16]})")
    print(f"{'id':6} {'ALPS':5} {'finite half':34} {'checks of the finite half':28} {'kernel model':13} {'clause models':13} law")
    for r in out:
        fh_ = r["finite_half"]
        if fh_["kind"] == "derivation":
            how = "derivation: " + ",".join(sorted({x["arm"] for x in fh_["runs"]}))
            ck = fh_["independent_checker_on_stored_derivation"]
            chk = ("checker " + str(ck[0])) if ck else "not stored"
        else:
            how = "implies " + ",".join(fh_["by_implication"][0]["implied_ids"])
            chk = "z3 " + fh_["by_implication"][0]["z3_check_now"] + ", closure " + str(fh_["by_implication"][0]["ccheck_now"])
        print(f"{r['id']:6} {r['alps_status']:5} {how[:34]:34} {chk:28} "
              f"{'yes' if r['infinite_half']['kernel_checked_model'] else 'no':13} "
              f"{len(r['infinite_half']['clause_models']):13d} {r['law']}")
    both = [r for r in out if r["both_halves"]]
    print(f"\nALPS-OPEN laws proved finitely collapsing: {len(out)}; with a nontrivial model as well (candidate Austin laws): "
          f"{len(both)}: {[r['id'] for r in both]}; with a KERNEL-checked model: "
          f"{[r['id'] for r in both if r['infinite_half']['kernel_checked_model']]}")


if __name__ == "__main__":
    main()
