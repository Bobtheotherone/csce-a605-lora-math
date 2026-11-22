"""Target list of box run 11 (2026-11-22): the ALPS-OPEN laws of run 10's list that survive the finite-model filter.

Rule (fixed before the file was built; no outcome of a clause check is read):
  - start from runs8/clause/targets.json (run 10's list and order), entries `open_all:*`, after the first 16
    entries (slice 0 of run 10 processed entries 0..15);
  - drop every class with a nontrivial finite model: the sweep of 2026-11-17 (runs8/fin/open_all.jsonl) or an
    accepted hit of the extension-compiler test of 2026-11-22 (runs8/extcomp/open.jsonl); such a law is not Austin;
  - drop every class that already has an infinite model on record (runs8/swarm/B4/ledger.jsonl, O ids);
  - keep the order.
A law that remains has no nontrivial finite model with a field of at most 256 elements or the small matrix families
(a bounded fact), so an infinite model found for it is an Austin CANDIDATE (a finite-collapse proof is still needed).
  python -m tools.make_targets_r11   ->  runs8/clause/targets_r11.json (+ .prov.json)
"""
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


def jl(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


def main():
    src = json.loads((LAB / "runs8/clause/targets.json").read_text())
    fin_old = {r["id"] for r in jl(LAB / "runs8/fin/open_all.jsonl") if r["found"]}
    fin_new = {r["id"] for r in jl(LAB / "runs8/extcomp/open.jsonl")
               if any(h["accept"]["accepted"] for h in r["hits"].values())}
    swept = {r["id"] for r in jl(LAB / "runs8/extcomp/open.jsonl")}
    have_inf = {i for c in jl(LAB / "runs8/swarm/B4/ledger.jsonl") for i in c["ids"].get("O", [])}
    out, n = [], {"source_open": 0, "finite_old": 0, "finite_new": 0, "infinite_on_record": 0, "not_swept": 0}
    for r in src[16:]:
        if not r["id"].startswith("open_all:"):
            continue
        n["source_open"] += 1
        o = r["id"].split(":")[1]
        if o in fin_old:
            n["finite_old"] += 1
        elif o in fin_new:
            n["finite_new"] += 1
        elif o in have_inf:
            n["infinite_on_record"] += 1
        elif o not in swept:
            n["not_swept"] += 1
        else:
            out.append({"id": r["id"], "law": r["law"]})
    f = LAB / "runs8/clause/targets_r11.json"
    f.write_text(json.dumps(out))
    prov = {"written": __import__("time").strftime("%Y-%m-%d %H:%M:%S"), "rule": __doc__.split("Rule")[1].split("python")[0],
            "counts": n, "kept": len(out), "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
            "sources": {p: hashlib.sha256((LAB / p).read_bytes()).hexdigest() for p in
                        ("runs8/clause/targets.json", "runs8/fin/open_all.jsonl", "runs8/extcomp/open.jsonl",
                         "runs8/swarm/B4/ledger.jsonl")}}
    (LAB / "runs8/clause/targets_r11.prov.json").write_text(json.dumps(prov, indent=1))
    print(json.dumps({"counts": n, "kept": len(out), "sha256": prov["sha256"][:16], "first": [r["id"] for r in out[:16]]}))


if __name__ == "__main__":
    main()
