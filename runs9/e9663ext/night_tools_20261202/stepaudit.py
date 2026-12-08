"""stepaudit.py: does the GA SIMULATOR (p9.greedy9663.GA, which saturates under the law after every step) agree with the
STEP MODEL of the proofs (l2_sr_p2g: a step adds a*b = w, X*w = Z and w*Y = Z, nothing else)?
(agent-derived audit, 2026-12-02 ~12:55)

For every call g.step(a, b) of the usual sample drivers it records:
  - decode: a*b was set to an EXISTING element (the step model always creates a fresh w);
  - foreign: products added in the step that do not involve the element created in the step (the step model has none);
  - conflict: the run raised G.Conflict (the sampler silently drops these runs);
  - for fresh steps: the added products are compared with the step model's formulas, evaluated on the pre-state.
  python3 stepaudit.py SECS SEED
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import os
import random
import sys
import time

LAB = os.environ.get("GALAB", "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path[:0] = [LAB, os.path.join(LAB, "runs9", "e9663ext"), os.path.dirname(os.path.abspath(__file__))]
import pateval as PE  # noqa: E402
from p9 import greedy9663 as G  # noqa: E402
_sv = list(sys.argv); sys.argv = [sys.argv[0], LAB]
import tf_fast as TF  # noqa: E402
sys.argv = _sv

stats = collections.Counter()
examples = collections.defaultdict(list)


def model_products(T, a, b, w):
    """the step model's new products for the step a*b = w on the pre-state table T"""
    left = collections.defaultdict(dict)
    right = collections.defaultdict(dict)
    for (x, y), v in T.items():
        left[x][y] = v
        right[y][x] = v
    elems = set(x for xy in T for x in xy) | set(T.values()) | {a, b}

    def rt(s, c):
        return c in right[s].values()

    def up(s, c):
        return any(left[x].get(q) == s for x, q in left[c].items())

    def rtp(s, c):
        return rt(s, c) or up(s, c)

    def fvs(s, f):            # all X with X*(X*s) = f
        return [x for x, p in right[s].items() if left[x].get(p) == f]

    def yy(s):
        return rtp(s, a) and any(left[x].get(p) is not None for x, p in right[s].items()) and \
            any(True for x in fvs(s, b))
    new = {(a, b): w}
    for X in elems:
        if rtp(X, a):
            for Z in fvs(X, b):
                new[(X, w)] = new.get((X, w), set()) if False else new.get((X, w))
                key = (X, w)
                new.setdefault(("R",) + key, set()).add(Z)
    # left products: w*Y = Z for yy(Z), fv(Z, XZ, b), Z*XZ = Q, C*Q = Y, coef(C)
    coefs = set(c for c, v in right[a].items() if v == b)            # C*a = b
    for Y1 in elems:
        if rtp(Y1, a):
            for C in fvs(Y1, b):
                coefs.add(C)                                         # fv(Y1, C, b)
    for Z in elems:
        if not rtp(Z, a):
            continue
        for XZ in fvs(Z, b):
            Q = left[Z].get(XZ)
            if Q is None:
                continue
            for C in coefs:
                Y = left[C].get(Q)
                if Y is not None:
                    new.setdefault(("L", w, Y), set()).add(Z)
    out = {(a, b): {w}}
    for k, v in new.items():
        if isinstance(k, tuple) and k and k[0] in ("R", "L"):
            out.setdefault((k[1], k[2]), set()).update(v)
    return out


class Audit(G.GA):
    def step(self, a, b):
        if (a, b) in self.T:
            return
        pre = dict(self.T)
        n0 = self.n
        super().step(a, b)
        stats["steps"] += 1
        added = {k: v for k, v in self.T.items() if k not in pre}
        v = self.T[(a, b)]
        if v < n0:
            stats["decode"] += 1
            if len(examples["decode"]) < 3:
                examples["decode"].append((a, b, v, len(pre)))
            return
        w = v
        foreign = {k: x for k, x in added.items() if w not in k and x != w}
        if foreign:
            stats["steps with foreign products"] += 1
            stats["foreign products"] += len(foreign)
            if len(examples["foreign"]) < 5:
                examples["foreign"].append((a, b, w, sorted(foreign.items())[:4], len(pre)))
        if stats["steps"] % 7 == 0:          # compare with the step model on a subsample (it is slow)
            mp = model_products(pre, a, b, w)
            sim = {k: x for k, x in added.items() if w in k or x == w}
            miss = [(k, x) for k, x in sim.items() if x not in mp.get(k, set())]
            extra = [(k, xs) for k, xs in mp.items() if k not in sim]
            multi = [(k, xs) for k, xs in mp.items() if len(xs) > 1]
            stats["model-checked steps"] += 1
            if miss:
                stats["sim w-products the model lacks"] += 1
                if len(examples["miss"]) < 5:
                    examples["miss"].append((a, b, w, miss[:3]))
            if extra:
                stats["model w-products the sim lacks"] += 1
                if len(examples["extra"]) < 5:
                    examples["extra"].append((a, b, w, extra[:3]))
            if multi:
                stats["model forces 2 values"] += 1


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs + 60
    runs = 0
    while time.time() - t0 < secs:
        rnd = random.Random(seed)
        g = Audit(rnd.choice([2, 2, 3, 4]))
        runs += 1
        try:
            if rnd.random() < 0.5:
                TF.advdrive(g, rnd, rnd.choice([800, 1500]), rnd.choice([6, 10, 14, 24]), rnd.choice([0, 10, 25]),
                            rnd.choice([0.3, 0.6, 0.9]), rnd.choice([0.1, 0.3, 0.5]))
            else:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), rnd.choice([4, 6, 8, 10, 14, 20, 30]),
                         rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
        except G.Conflict as e:
            stats["CONFLICT runs"] += 1
            if len(examples["conflict"]) < 5:
                examples["conflict"].append((seed, str(e)[:150]))
        except Exception as e:          # deadline etc.
            stats["other exit: " + type(e).__name__] += 1
        seed += 1
    print(f"# runs {runs}, {time.time()-t0:.0f}s")
    for k, v in sorted(stats.items()):
        print(f"{k}: {v}")
    for k, xs in examples.items():
        for x in xs:
            print(f"e.g. {k}: {x}")


if __name__ == "__main__":
    main()
