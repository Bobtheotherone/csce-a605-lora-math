"""classify_open.py: sort the open generic cases of round g28d by the REASON they are open (2026-12-02 ~13:10;
agent-derived diagnostic).

For every open case d_st_<F>T_<k>__g<V> it parses the conjunct from the problem file, keeps the positive p2-atoms
(dropping the other literals only weakens the conjunct, so an exclusion of the positive part excludes the case), and
computes the exact pre-images for W = {V} (pre.preimage, the step model l2_sr_p2g). Each pre-image is
  pruned     by a creation-time invariant (ct_noage2/rl/x), or
  subsumed   by a known invariant (base statics, families in DNF, FV2, K2, K3, P3, RR, Xfv ...), or
  OPEN       (no known invariant maps into it).
A case whose pre-images are all pruned or subsumed is a SEARCH failure: the base implies it, the prover did not
find it. A case with an OPEN pre-image needs a new invariant (or is false).
Writes TSV: case, n_pre, n_open, subsuming names (for hinted reruns), first open pre-image.
  python3 classify_open.py G28D_DIR OPEN_LIST OUT.tsv
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
import time
from pathlib import Path

import pre


def parse_case(txt):
    m = re.search(r"conjecture, !\[[^\]]*\]: ~\((.*)\)\)\.\s*$", txt, re.S)
    lits = [x.strip() for x in m.group(1).split(" & ")]
    atoms, pos, extra = [], None, []
    for L in lits:
        a = re.fullmatch(r"p2\((\w+),(\w+),(\w+)\)", L)
        if a:
            atoms.append(a.groups())
        elif re.fullmatch(r"\w+ = w", L):
            pos = L.split()[0]
        elif re.fullmatch(r"\w+ != w", L):
            pass
        else:
            extra.append(L)
    return atoms, pos, extra


def main():
    d, opens, outp = Path(sys.argv[1]), Path(sys.argv[2]).read_text().split(), sys.argv[3]
    F = pre.Fresh()
    known = pre.known_patterns(F)
    t0 = time.time()
    out = open(outp, "w")
    out.write("case\tn_pre\tn_open\tsubsumers\textra_lits\tfirst_open\n")
    tally = {"search": 0, "needs-invariant": 0, "skipped": 0}
    for nm in opens:
        atoms, pos, extra = parse_case((d / f"{nm}.p").read_text())
        if pos is None:              # the "now" cases: no w at all
            out.write(f"{nm}\t0\t0\tPRE-STATE-INSTANCE\t{'; '.join(extra)}\t\n")
            tally["search"] += 1
            continue
        if pos not in {v for a in atoms for v in a}:
            tally["skipped"] += 1
            continue
        K = pre.normalize(atoms)
        if K is None:
            out.write(f"{nm}\t0\t0\tSELF-INCONSISTENT\t\t\n")
            tally["search"] += 1
            continue
        why = pre.age_pruned(K, {pos})
        if why:
            out.write(f"{nm}\t0\t0\tPRUNED:{why}\t{'; '.join(extra)}\t\n")
            tally["search"] += 1
            continue
        subs, nopen, first = set(), 0, ""
        pres = pre.preimage(K, {pos}, F)
        for D in pres:
            if pre.age_pruned(D, set()):
                subs.add("ct")
                continue
            s = next((n for n, C in known.items() if pre.subsumes(C, D)), None)
            if s:
                subs.add(s)
            else:
                nopen += 1
                if not first:
                    first = pre.show(D)
        tally["search" if nopen == 0 else "needs-invariant"] += 1
        out.write(f"{nm}\t{len(pres)}\t{nopen}\t{','.join(sorted(subs))}\t{'; '.join(extra)}\t{first}\n")
        out.flush()
    out.close()
    print(f"{tally}  ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
