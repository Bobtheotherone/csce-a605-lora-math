"""Deep derivation chains: y_{n+1} = <<y_n, w>, u> with w,u chosen among the genuine
exceptional value y_n.left.left . y_n, the phantom free pair <y_n.left.left, y_n>, or a free
pair <atom, y_n>.  Then y_n . y_{n+1} = y_n.left.left with derivation depth ~ n.
Checks: construction value, R-vs-FC on the subtree closure (deep Kleene rounds), and the law
on triples built from the chain."""
import random, time
import tt
from tt import op, show
from run_adv import law, ZERO, cshape


def chain(rng, L, allow_big=True):
    ys = [((0, (1, 0)), (2, 0))]          # 0 . y0 = 1
    for n in range(L):
        y = ys[-1]
        a00 = y[0][0]
        v = op(a00, y)
        assert v != (a00, y)
        cw = [v] + ([(a00, y)] if allow_big else [])
        cu = [v, (a00, y), (rng.randrange(3), y)] if allow_big else [v, (rng.randrange(3), y)]
        w, u = rng.choice(cw), rng.choice(cu)
        y2 = ((y, w), u)
        if tt.npairs(y2) > 1200:
            break
        assert op(y, y2) == a00, "chain construction failed"
        ys.append(y2)
    return ys


def main():
    t0 = time.time()
    st, cex = dict(ZERO), []
    maxrounds = 0
    fc_ok = True
    depths = []
    for seed in range(24):
        rng = random.Random(seed)
        L = 10 if seed % 2 == 0 else 25
        ys = chain(rng, L, allow_big=(seed % 2 == 0))
        # FC vs R on the subtree closure of the whole chain
        U = set()
        for t in ys:
            U.update(tt.subtrees(t))
        U = list(U)
        Cf, rounds, _ = tt.fc_lfp(U)
        maxrounds = max(maxrounds, rounds)
        depths.append(len(ys))
        for b in U:
            if cshape(b):
                if Cf.get((b[0][0], b), set()) != set(tt.c_outputs(b[0][0], b)):
                    fc_ok = False
        # law on triples built from the chain
        for n, y in enumerate(ys):
            pool = ys[max(0, n - 4):n + 1] + [y[0][0], y[0][1], y[1], op(y[0][0], y), 0, 1, 2]
            if n >= 1:
                pool += [op(ys[n - 1], y), op(y, ys[n - 1]), (y, ys[n - 1]), (ys[n - 1], y)]
            pool += [(y, (q, y)) for q in pool[:4]]
            for x in pool:
                for z in pool:
                    law(x, y, z, st, cex)
        tt.clear_caches()
    print(f"DEEP chains ({len(depths)} chains, levels {min(depths)}..{max(depths)}):", st)
    print("   max Kleene rounds on chain closures:", maxrounds, " FC-vs-R agreement:", fc_ok)
    print("   max pairings in a chain tree (last seed):", max(tt.npairs(t) for t in ys))
    for c in cex[:5]:
        print("   COUNTEREXAMPLE", c)
    print(f"   {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
