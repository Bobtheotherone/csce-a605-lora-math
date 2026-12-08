"""p9.verified: which laws have BOTH halves of "Austin law" accepted by the Lean kernel, from stored results only.

  finite half   a file of the sets fin / folded / v4 / v4hard / v5c of p9.lean_remote compiled (exit 0, no forbidden
                word, axioms within propext / Classical.choice / Quot.sound, same sha256 as the local file) AND its main
                theorem re-read by p9.lean_batch9 is the law with the hypotheses hfin (and hinj) only
  model half    the file of the set models compiled: p8/clauselean's proof of ALPS's Problem.AustinGoal for the law
A hard-tier law (H....) also has ALPS's own certificate of the finite half; here only the lab's own Lean file counts.

  python -m p9.verified            -> runs9/discovery/verified.json, runs9/discovery/VERIFIED.md, and a table
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import collections
import json
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "discovery"
FIN_SETS = ("fin", "folded", "v4", "v4hard", "v5c")


def main():
    res = json.loads((OUT / "lean_remote_results.json").read_text())["files"]
    fin, mod = {}, {}
    for r in res:
        if r["set"] in FIN_SETS and r.get("verified") and r.get("statement_ok"):
            fin.setdefault(r["id"], r)
        if r["set"] == "models" and r.get("compiled"):
            mod[r["id"]] = r
    laws = {}
    for e in json.loads((LAB / "research/hunt_open_list.json").read_text())["entries"]:
        laws[e["id"]] = e["law"]
    laws.update(json.loads((LAB / "runs8/sets/open_all.json").read_text())["laws"])
    rec = {}
    for f in sorted((LAB / "runs9/qprover").glob("record_check_*.json")):
        for r in json.loads(f.read_text()):
            rec[r["id"]] = r.get("verdict")
    both = sorted(set(fin) & set(mod))
    rows = [{"id": i, "law": laws.get(i), "pool": "ALPS hard tier" if i.startswith("H") else "ALPS-OPEN",
             "finite_half_file": fin[i]["file"], "finite_half_sha256": fin[i]["sha256"], "finite_half_axioms": fin[i]["axioms"],
             "model_file": mod[i]["file"], "model_sha256": mod[i]["sha256"], "model_axioms": mod[i]["axioms"],
             "record_check": rec.get(i)} for i in both]
    out = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "lean": res[0].get("lean") if res else None,
           "finite_half_verified": len(fin), "model_verified": len(mod), "both": len(both),
           "both_hard_tier": sum(1 for i in both if i.startswith("H")), "both_alps_open": sum(1 for i in both if i.startswith("O")),
           "finite_only": sorted(set(fin) - set(mod)), "model_only_count": len(set(mod) - set(fin)), "laws": rows}
    (OUT / "verified.json").write_text(json.dumps(out, indent=0))
    L = ["# Laws with both halves accepted by the Lean kernel", "",
         f"Written {out['written']} from `lean_remote_results.json` ({out['lean']}); rebuild: `python -m p9.verified`.", "",
         "A law is listed when (1) a Lean file proves that every model in which each surjective self-map is injective (and each "
         "injective one surjective), in particular every finite model, has one element, the statement re-read as the law itself; "
         "and (2) a Lean file proves ALPS's `Problem.AustinGoal` for the law: a model with two distinct elements exists. Both files "
         "compiled with exit code 0, without sorry, with axioms inside propext / Classical.choice / Quot.sound.", "",
         f"- finite half verified: {len(fin)} laws; model verified: {len(mod)} laws; **both: {len(both)}** "
         f"(ALPS-OPEN: {out['both_alps_open']}; ALPS hard tier: {out['both_hard_tier']}).",
         "- For the hard tier ALPS already certifies the finite half; the files here are this lab's own proofs of it.",
         "- Novelty: only the lab's record check is on file (column `record`); a check on the day of any claim is owed.", "",
         "| id | pool | law | record |", "|---|---|---|---|"]
    for r in rows:
        if r["pool"] == "ALPS-OPEN":
            L.append(f"| {r['id']} | {r['pool']} | `{r['law']}` | {r['record_check'] or 'not run'} |")
    L += ["", f"The {out['both_hard_tier']} hard-tier laws are listed in `verified.json`."]
    (OUT / "VERIFIED.md").write_text("\n".join(L) + "\n")
    print(f"finite half verified {len(fin)} | model verified {len(mod)} | BOTH {len(both)} (ALPS-OPEN {out['both_alps_open']}, hard tier {out['both_hard_tier']})")
    print("by set:", dict(collections.Counter(fin[i]["set"] for i in both)))


if __name__ == "__main__":
    main()
