"""dump_open.py: ALL open pre-images (not excluded by any known invariant) of the given cases, in time-free spec form
($a -> Aa, $b -> Bb), deduplicated up to mutual subsumption. Agent-derived tool, 2026-12-02 ~13:45.
  python3 dump_open.py G28D_DIR LQ_FILE OUT.txt CASE.p ... | @LIST"""
import sys
from pathlib import Path
import pre
import classify2 as C2


def spec(D):
    ren = {"$a": "Aa", "$b": "Bb"}
    return ", ".join(f"{ren.get(x, x)}*{ren.get(y, y)}={ren.get(z, z)}" for x, y, z in D)


def main():
    g28d, lqfile, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    files = []
    for a in sys.argv[4:]:
        files += Path(a[1:]).read_text().split() if a.startswith("@") else [a]
    F = pre.Fresh()
    K = C2.known(g28d, lqfile, F)
    order = sorted(K, key=lambda n: len(K[n][0]))
    reps = []                 # (case, D)
    buckets = {}              # isomorphism-invariant signature -> list of D
    nall = 0

    def sig(D):
        deg = {}
        for x, y, z in D:
            for i, v in enumerate((x, y, z)):
                d = deg.setdefault(v, [0, 0, 0])
                d[i] += 1
        return (len(D), tuple(sorted(tuple(d) for d in deg.values())))
    seen_ex = set()
    for fp in files:
        nm = Path(fp).stem
        atoms, pos, extra, pend = C2.parse_case(Path(fp).read_text(), with_pend=True)
        if pos is None or extra:
            continue
        # the time-free spec renames the pending pair $a/$b to Aa/Bb: rename case variables of those names first
        # (bug found 14:35: Lq's own variables Aa, Bb collided, e.g. R*Aa=$a became the fake fixed point R*Aa=Aa)
        ren = {"Aa": "Aa0", "Bb": "Bb0"}
        atoms = [tuple(ren.get(v, v) for v in a) for a in atoms]
        pend = [tuple(ren.get(v, v) for v in q) for q in pend]
        pos = ren.get(pos, pos)
        P = pre.normalize(atoms)
        if P is None or pre.age_pruned(P, {pos}):
            continue
        for D, Dp in C2.preimages_pend(P, pos, pend, F):
            if any(C2.covers(K[n], D, Dp) for n in order):
                continue
            nall += 1
            ex = tuple(sorted(q for q in Dp if q != (pre.PA, pre.PB)))
            if ex:
                # extra pending pairs (from a pending core's own pair): no equivalence dedupe, exact duplicates only
                key = (D, ex)
                if key in seen_ex:
                    continue
                seen_ex.add(key)
                reps.append((nm, D, ex))
                continue
            b = buckets.setdefault(sig(D), [])
            if any(pre.subsumes(R, D) and pre.subsumes(D, R) for R in b):
                continue
            b.append(D)
            reps.append((nm, D, ()))
    reps.sort(key=lambda r: len(r[1]))
    ext = lambda v: {"$a": "Aa", "$b": "Bb"}.get(v, v)
    with open(outp, "w") as f:
        for i, (nm, D, ex) in enumerate(reps):
            col = ("\t" + ",".join(f"{ext(x)}.{ext(y)}" for x, y in ex)) if ex else ""
            f.write(f"{nm}#{i}\t{len(D)}\t{spec(D)}{col}\n")
    print(f"{nall} open pre-images, {len(reps)} up to equivalence", file=sys.stderr)


if __name__ == "__main__":
    main()
