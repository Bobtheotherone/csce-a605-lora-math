"""Proof-DAG bookkeeping for the E9663 extension lemma.
Each downloaded Vampire output runs9/e9663ext/proofs/<tag>.out (STATUS line first) is a proof of its conjecture from
the axioms it USES (names i_*, l1_*, l2_* in the proof's file(...) annotations). Base axioms (definitions, the step,
invariants i_*) are free; a used lemma l1_K / l2_K is discharged only if some proof of K exists whose own uses are
discharged (no cycles). Prints, for every obligation, DISCHARGED or the missing lemmas.
  python3 proofdag.py [--need c_fun c_dom ...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
NAME = re.compile(r"file\('[^']*','([A-Za-z0-9_]+)'\)")


def load():
    proofs = {}                                    # conjecture name -> list of (tag, uses, invariant-axioms)
    for f in sorted((HERE / "proofs").glob("*.out")):
        txt = f.read_text(errors="replace")
        if not txt.startswith("STATUS Theorem") and "SZS status Theorem" not in txt:
            continue
        tag = f.stem
        names = set(NAME.findall(txt))
        m = re.search(r"SZS output start Proof for (\S+)", txt)
        conj = None
        for n in names:                            # the conjecture's own name appears among the file() names
            if tag.endswith(n):
                conj = n
        conj = conj or tag.split("_", 1)[1]
        uses = sorted(n for n in names if n.startswith(("l1_", "l2_")))
        invs = sorted(n for n in names if n.startswith("i_"))
        proofs.setdefault(conj, []).append((tag, uses, invs))
    return proofs


def main():
    proofs = load()
    memo = {}

    def ok(k, stack=()):
        if k in memo:
            return memo[k]
        if k in stack:
            return False
        for tag, uses, invs in proofs.get(k, []):
            if all(ok(u.split("_", 1)[1], stack + (k,))[0] for u in uses):
                memo[k] = (True, tag, invs)
                return memo[k]
        memo[k] = (False, None, None)
        return memo[k]
    used_inv = set()
    for k in sorted(proofs):
        r = ok(k)
        if r[0]:
            used_inv |= {i[2:] for i in r[2]}
        if r[0]:
            print(f"DISCHARGED {k:14s} via {r[1]:22s} invariants used: {' '.join(i[2:] for i in r[2])}")
        else:
            miss = sorted({u for _, uses, _ in proofs[k] for u in uses if not ok(u.split('_', 1)[1])[0]})
            print(f"open       {k:14s} needs: {' '.join(miss)}")
    # induction: every invariant used as an axiom by a discharged proof must itself have a discharged preservation proof
    print("invariants used by discharged proofs:", " ".join(sorted(used_inv)))
    lacking = sorted(i for i in used_inv if not ok("c_" + i)[0])
    print("invariants WITHOUT a discharged preservation proof:", " ".join(lacking) if lacking else "none")


if __name__ == "__main__":
    main()
