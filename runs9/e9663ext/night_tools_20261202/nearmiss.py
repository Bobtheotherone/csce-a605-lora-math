"""nearmiss.py: WHY does a pre-image never occur?  (agent-derived diagnostic, 2026-12-02 ~12:45)

For a target family conjunct K and a set of positions, compute the exact pre-image conjuncts D (pre.preimage, step
model SR_P2G), drop those subsumed by the known invariants, and for each remaining D:
  - occurrence on a GA sample with $a*$b undefined (a VIOLATION would mean the invariant is not preserved);
  - near misses: for every atom x*y=z of D, all matches of D minus that atom (with $a*$b undefined), and what the
    product x*y actually is in those states: undefined, equal to one of D's variables, or another element.
    "always defined and equal to variable V" is a functional dependency: the rest of D forces x*y = V;
    "always undefined" means the rest of D only occurs while x*y is still pending.
  python3 nearmiss.py FAMILY CONJ_INDEX POS[,POS...] NSTATES SEED [MAXMATCH]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import sys
import time

import pre


def all_matches(S, atoms, pending, cap, budget=400000):
    out = []

    def acc(e):
        if pending and (e.get(pre.PA) is not None and e.get(pre.PB) is not None
                        and (e[pre.PA], e[pre.PB]) in S.T):
            return False
        out.append(dict(e))
        return len(out) >= cap

    try:
        pre.match(S, atoms, accept=acc, budget=budget)
    except TimeoutError:
        pass
    return out


def main():
    fam, ci, poss = sys.argv[1], int(sys.argv[2]), sys.argv[3].split(",")
    nst, seed = int(sys.argv[4]), int(sys.argv[5])
    cap = int(sys.argv[6]) if len(sys.argv) > 6 else 200
    t0 = time.time()
    F = pre.Fresh()
    known = pre.known_patterns(F)
    K = pre.normalize(pre.family(fam, F)[ci])
    print(f"# {fam}.{ci}: {pre.show(K)}", flush=True)
    states = pre.ga_sample(240, seed, nst)
    print(f"# sample {len(states)} states ({time.time()-t0:.0f}s)", flush=True)
    if poss == ["ALL"]:
        poss = list(pre.variables(K))
    for pos in poss:
        W = {pos}
        if pos not in pre.variables(K):
            print(f"## {pos}: not a variable of the conjunct", flush=True)
            continue
        why = pre.age_pruned(K, W)
        if why:
            print(f"## W={{{pos}}}: pruned by {why}", flush=True)
            continue
        for di, D in enumerate(pre.preimage(K, W, F)):
            sub = next((n for n, C in known.items() if pre.subsumes(C, D)), None)
            if sub:
                print(f"## W={{{pos}}} pre-image {di}: subsumed by {sub}", flush=True)
                continue
            print(f"## W={{{pos}}} pre-image {di} ({len(D)} atoms): {pre.show(D)}", flush=True)
            occ = sum(1 for S in states if all_matches(S, list(D), True, 1))
            print(f"   occurs (with $a*$b undefined) in {occ} of {len(states)} states", flush=True)
            for at in D:
                rest = [a for a in D if a != at]
                if not pre.components(rest) or len(pre.components(rest)) > 1:
                    pass
                tally = collections.Counter()
                nst_hit = 0
                for S in states:
                    ms = all_matches(S, rest, True, cap)
                    if ms:
                        nst_hit += 1
                    for e in ms:
                        x, y, z = (e.get(v, v) for v in at)
                        if x is None or y is None:
                            tally["arg unbound"] += 1
                            continue
                        v = S.T.get((x, y))
                        if v is None:
                            tally["undefined"] += 1
                        else:
                            names = sorted(k for k, val in e.items() if val == v)
                            tally["= " + "/".join(names) if names else "other"] += 1
                top = ", ".join(f"{k}: {n}" for k, n in tally.most_common(4))
                print(f"   drop {at[0]}*{at[1]}={at[2]}: {sum(tally.values())} matches in {nst_hit} states; "
                      f"product there: {top}", flush=True)
    print(f"# done {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
