"""Cross-check fast recursive prod() against brute-force least-fixed-point saturation
and against the naive witness-search decider, on full universes of small trees."""
import sys, time, random
import model as M


def check_universe(U, label, naive=True):
    t0 = time.time()
    Cf, rounds = M.lfp(U)
    by_a = {}
    for (a, b, o) in Cf:
        by_a.setdefault((a, b), set()).add(o)
    nonfunc = [(k, v) for k, v in by_a.items() if len(v) > 1]
    mism = 0
    nested = 0   # C facts whose derivation needed an exceptional S premise
    for a in U:
        if M.L[a] >= 0 and M.L[M.L[a]] >= 0:
            y = M.R[M.L[a]]
            bf = by_a.get((a, y), set())
            fast = M.prod(a, y)
            exp = next(iter(bf)) if len(bf) == 1 else M.NONE
            if fast != exp:
                mism += 1
                if mism < 5:
                    print("MISMATCH", M.show(a), M.show(y), bf, fast)
            if naive:
                ns = M.C_naive_set(a, y)
                if set(ns) != bf:
                    mism += 1
                    if mism < 5:
                        print("NAIVE MISMATCH", M.show(a), M.show(y))
            if fast != M.NONE:
                w = M.L[M.L[a]]
                u = M.R[a]
                x = fast
                if not (M.L[w] == y and M.R[w] == x) or not (M.L[u] == x):
                    nested += 1
    # facts with b != y never exist by construction of the rule; confirm prod agrees on random b
    rnd = random.Random(1)
    extra = 0
    for _ in range(20000):
        a = rnd.choice(U); b = rnd.choice(U)
        exp = by_a.get((a, b), set())
        f = M.prod(a, b)
        if (f == M.NONE) != (len(exp) == 0) or (exp and f not in exp):
            extra += 1
    print(f"{label}: |U|={len(U)} C-facts={len(Cf)} rounds={rounds} nonfunctional={len(nonfunc)} "
          f"mismatches={mism} random-b-mismatch={extra} facts-using-exceptional-premise={nested} "
          f"time={time.time()-t0:.1f}s")
    return len(nonfunc) == 0 and mism == 0 and extra == 0


ok = True
by_n = M.all_trees(2, 7)
U6 = [t for lev in by_n[:7] for t in lev]
ok &= check_universe(U6, "2 atoms, <=6 pairings", naive=True)
U7 = [t for lev in by_n[:8] for t in lev]
ok &= check_universe(U7, "2 atoms, <=7 pairings", naive=False)
by3 = M.all_trees(3, 5)
U35 = [t for lev in by3[:6] for t in lev]
ok &= check_universe(U35, "3 atoms, <=5 pairings", naive=False)
print("mixed free/exceptional candidates encountered:", M.STATS["mixed_candidates"])
print("ALL OK" if ok else "FAILURES")
