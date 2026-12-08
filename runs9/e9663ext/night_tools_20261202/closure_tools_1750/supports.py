"""supports.py: merge coverage by SUPPORTS (2026-12-02 ~14:10; agent-derived diagnostic).

For a conjunct P (post-state pattern) and a variable V whose generic case is excluded (every {V}-pre-image is
subsumed by a known invariant), shrink P greedily to a sub-pattern P'_V that keeps every atom containing V and whose
own generic case at V is still excluded; S_V = vars(P'_V) - {V}.
Claim (sound): a merge case of P with W (independent, V in W, W & S_V empty) is impossible. In such an instance
P'_V holds in the post-state with V = w and every other variable of P'_V != w (they are in S_V), i.e. an instance of
the excluded generic case of P'_V at V. (Its proof is a reduced-base problem like the others.)
A merge W is COVERED if some V in W has S_V & W empty; the rest are HARD merges and need their own pre-image check.
Counts per conjunct: positions excluded, mean |S_V|, merge W-sets, covered, hard.
  python3 supports.py G28D_DIR SPEC_FILES OUT.tsv [CONJ_REGEX] [MAX_W_PER_CONJ]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
import time
from pathlib import Path

import pre
import classify2 as C2


def excluded(P, V, K, order, F):
    if V not in {v for a in P for v in a}:
        return False
    N = pre.normalize(P)
    if N is None:
        return True
    if pre.age_pruned(N, {V}):
        return True
    for D in pre.preimage(N, {V}, F):
        if not any(C2.covers(K[n], D, {(pre.PA, pre.PB)}) for n in order):
            return False
    return True


def shrink(P, V, K, order, F):
    keep = [a for a in P if V in a]
    rest = [a for a in P if V not in a]
    # farthest from V first
    d = {V: 0}
    changed = True
    while changed:
        changed = False
        for a in P:
            ks = [d[v] for v in a if v in d]
            if ks:
                for v in a:
                    if v not in d or d[v] > min(ks) + 1:
                        d[v] = min(ks) + 1
                        changed = True
    rest.sort(key=lambda a: -max(d.get(v, 99) for v in a))
    cur = list(rest)
    for a in list(rest):
        trial = [b for b in cur if b != a]
        if excluded(keep + trial, V, K, order, F):
            cur = trial
    return keep + cur


HARD = None
HSTAT = [0, 0]


def main():
    global HARD
    g28d, specs, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    if len(sys.argv) > 6:
        HARD = open(sys.argv[6], "w")             # optional: classify the hard merges into this TSV
    rx = sys.argv[4] if len(sys.argv) > 4 else "."
    maxw = int(sys.argv[5]) if len(sys.argv) > 5 else 400000
    F = pre.Fresh()
    K = C2.known(g28d, specs, F)
    order = sorted(K, key=lambda n: len(K[n][0]))
    out = open(outp, "w")
    out.write("conj\tnvars\tnexcl\tmeanS\tmerges\tcovered\thard\n")
    t0 = time.time()
    tot = [0, 0, 0]
    for f in sorted(Path(g28d).glob("d_st_*T_*__gnow.p")):
        name = f.stem.replace("__gnow", "")
        if not re.search(rx, name):
            continue
        P, _, extra = C2.parse_case(f.read_text())
        if extra:
            continue
        vs = sorted({v for a in P for v in a})
        S = {}
        for V in vs:
            if excluded(P, V, K, order, F):
                sub = shrink(P, V, K, order, F)
                S[V] = {v for a in sub for v in a} - {V}
        adj = {v: set() for v in vs}
        for a in P:
            for u in a:
                adj[u] |= set(a) - {u}
        cnt = [0, 0]

        hard = []

        def rec(i, chosen):
            if cnt[0] >= maxw:
                return
            for j in range(i, len(vs)):
                v = vs[j]
                if any(v in adj[c] for c in chosen):
                    continue
                W = chosen + [v]
                if len(W) >= 2:
                    cnt[0] += 1
                    Ws = set(W)
                    if any(u in S and not (S[u] & Ws) for u in W):
                        cnt[1] += 1
                    else:
                        hard.append(W)
                rec(j + 1, W)
        rec(0, [])
        if HARD is not None:
            # classify every hard merge by its own multi-W pre-images (pending pair ($a,$b))
            N = pre.normalize(P)
            for W in hard:
                pres = pre.preimage(N, set(W), F) if N is not None else []
                opn = [D for D in pres if not any(C2.covers(K[n], D, {(pre.PA, pre.PB)}) for n in order)]
                HARD.write(f"{name}\t{'.'.join(W)}\t{len(pres)}\t{len(opn)}\t{pre.show(opn[0]) if opn else ''}\n")
                HSTAT[0 if not opn else 1] += 1
            HARD.flush()
        ms = sum(len(s) for s in S.values()) / max(1, len(S))
        out.write(f"{name}\t{len(vs)}\t{len(S)}\t{ms:.1f}\t{cnt[0]}\t{cnt[1]}\t{cnt[0]-cnt[1]}\n")
        out.flush()
        tot[0] += cnt[0]; tot[1] += cnt[1]; tot[2] += cnt[0] - cnt[1]
    print(f"merges {tot[0]}, covered {tot[1]}, hard {tot[2]}; hard merges classified: excluded {HSTAT[0]}, "
          f"open {HSTAT[1]} ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
