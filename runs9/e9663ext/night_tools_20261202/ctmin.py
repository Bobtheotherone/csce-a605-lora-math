"""Greedy minimal never-occurring sub-configuration of open sub-cases (agent-derived, 2026-12-02 ~09:05).
Core case of the sub-case (every other variable strictly older than the youngest t; a, b as ordinary variables, the
"a*b undefined" condition dropped).  A fixed sample of GA states is generated once; atoms are dropped one at a time
while the rest still never occurs.  Prints the minimal pattern (or that the full core occurs).
  python3 ctmin.py CANDS_TSV NSTATES SEED0 SUBCASE...
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time
sys.path.insert(0, "/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663")
import ctmine as CM
import pateval as PE
from p9 import greedy9663 as G
import gen_ext27 as g27


def states(n, seed):
    out = []
    while len(out) < n:
        rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
        ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
        try:
            PE.drive(g, rnd, rnd.choice([300, 800, 1500]), ps, rc, pd); out.append(g)
        except G.Conflict:
            pass
        seed += 1
    return out


def occurs(pat, Ms):
    return any(M.exists(pat) for M in Ms)


def main():
    cands, n, seed, names = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4:]
    g27.patch(cands)
    import gen_ext11 as g11, ycase
    want = {x[2:] if x.startswith("y_") else x for x in names}
    t0 = time.time(); Ms = [CM.Matcher(g) for g in states(n, seed)]
    print(f"{n} states in {time.time() - t0:.0f} s", flush=True)
    for L in sorted({w.split("__")[0] for w in want}):
        for nm, k, t, conj in ycase.subproblems(L, g11.FAM[L]):
            if nm not in want: continue
            A = CM.core_atoms(conj, t)
            if A is None: print(nm, "skipped (implication)"); continue
            ren = lambda a: tuple("T" if v == t else v for v in a)
            A = [ren(a) for a in A]
            # every other variable older than t is enforced by the matcher (ok_partial); keep explicit ct atoms too
            t1 = time.time()
            if occurs(A, Ms):
                print(f"{nm}: FULL CORE OCCURS (without the a*b-undefined condition) [{time.time() - t1:.0f} s]", flush=True)
                continue
            cur = list(A)
            for a in sorted(A, key=lambda a: a[0] != "ct"):
                if a not in cur: continue
                trial = [x for x in cur if x != a]
                if not any("T" in x[1:] for x in trial if x[0] != "ct"): continue
                if not occurs(trial, Ms):
                    cur = trial
            print(f"{nm}: minimal never-occurring core ({len(cur)} of {len(A)} atoms) [{time.time() - t1:.0f} s]:", flush=True)
            print("    " + " & ".join(f"{x[0]}({','.join(x[1:])})" for x in cur), flush=True)


if __name__ == "__main__":
    main()
