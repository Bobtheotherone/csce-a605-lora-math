"""p9.qexport: turn the proofs stored in result files of p9.qprover / p9.qp3 into certificate files.

For every PROVED row with a stored folded derivation (rows written with --keep), after RE-CHECKING it with
p9.qcheck.replay, p9.qcheck.closure and p9.qcheck.z3chains:
  runs9/qprover/lean/<id>_folded.json          the certificate {id, law, orientation, folded, checks, source}
  runs9/qprover/lean/<id>.lean, <id>_mathlib.lean   Lean source (p9.qlean; not compiled here)
  runs9/qprover/lean/<id>_expanded_derivation.json, <id>_expanded_A4.lean
                                               when the expansion to A4's format is small: accepted by
                                               p8.fintheory.check and p9.fincheck.check, Lean by A4's generator
If a law has proofs in several files, the one with the fewest lines is kept.
  python -m p9.qexport runs9/qprover/open_AC.jsonl runs9/qprover/open_D_s30.jsonl ...
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "qprover" / "lean"


def main(files):
    from p8 import fintheory as F
    from p9 import fincheck, qcheck, qexpand, qlean
    OUT.mkdir(parents=True, exist_ok=True)
    best = {}
    for f in files:
        head = {}
        for line in (LAB / f).read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if r.get("header"):
                head = r
                continue
            if r.get("status") == "PROVED" and r.get("ok") and "folded" in r:
                n = len(r["folded"]["eqs"])
                if r["id"] not in best or n < best[r["id"]][0]:
                    best[r["id"]] = (n, r, f, head.get("version"))
    n_w = n_e = n_bad = 0
    for oid, (n, r, f, ver) in sorted(best.items()):
        fd, o, law = r["folded"], r["orientation"], r["law"]
        a = qcheck.replay(fd, law, o)
        b = qcheck.closure(fd, law, o)
        nz, zbad = qcheck.z3chains(fd)
        if not (a[0] and b[0] and not zbad):
            n_bad += 1
            print("REJECTED on re-check:", oid, a[1] if not a[0] else "", b[1] if not b[0] else "", zbad)
            continue
        cert = {"id": oid, "law": law, "orientation": o, "folded": fd, "source": {"file": f, "prover": ver, "secs": r.get("secs")},
                "checks": {"replay": a[1], "closure": b[1], "z3_chain_lines": nz}}
        (OUT / f"{oid}_folded.json").write_text(json.dumps(cert), encoding="utf-8")
        (OUT / f"{oid}.lean").write_text(qlean.lean_folded(fd, law, o), encoding="utf-8")
        (OUT / f"{oid}_mathlib.lean").write_text(qlean.lean_folded(fd, law, o, mathlib=True), encoding="utf-8")
        n_w += 1
        for g in (OUT / f"{oid}_expanded_derivation.json", OUT / f"{oid}_expanded_A4.lean"):
            if g.exists():
                g.unlink()                               # the stored proof may have changed
        der = qexpand.expand(fd, max_term=3000)
        if der is not None and F.check(der, law, o)[0] and fincheck.check(der, law, o)[0]:
            L = F.parse(law)
            D = L if o == "law" else F.dual_law(L)
            try:
                src = F.lean_file(der, D, theorem="fincollapse", orig=None if o == "law" else L)
            except Exception as ex:                      # noqa: BLE001  (A4's generator; the certificate still stands)
                print("A4's Lean generator failed on", oid, repr(ex)[:80])
                continue
            (OUT / f"{oid}_expanded_derivation.json").write_text(json.dumps({"id": oid, "law": law, "orientation": o, "derivation": der}), encoding="utf-8")
            (OUT / f"{oid}_expanded_A4.lean").write_text(src, encoding="utf-8")
            n_e += 1
    print(f"proofs in the files: {len(best)}; certificates written after re-check: {n_w}; rejected on re-check: {n_bad}; "
          f"also expanded to A4's format and accepted there: {n_e}")


if __name__ == "__main__":
    main(sys.argv[1:])
