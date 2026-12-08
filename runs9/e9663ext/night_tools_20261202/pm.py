"""Time-free pattern matcher on GA states: for each named pattern (list of products "x*y=z" over variables; variables
may coincide), count in how many GA states it occurs (existence), with one example.
  python3 pm.py SECONDS SEED0 'NAME: x*y=z, ...' ['NAME2: ...' ...]
  optional atom forms:  'x*y=z!'  (z is a birth: fresh product)   'x*y=z~' (not a birth)
Agent-derived tool, 2026-12-02 (clock ~10:10).  Human-written (rule A1): Claude, lab agent."""
import random
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G


def parse(spec):
    name, body = spec.split(":", 1)
    atoms = []
    for a in body.split(","):
        a = a.strip()
        kind = None
        if a.endswith("!"):
            kind, a = "bth", a[:-1]
        elif a.endswith("~"):
            kind, a = "nbth", a[:-1]
        lhs, z = a.split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip(), kind))
    return name.strip(), atoms


def find(g, atoms):
    T, how = g.T, g.how
    order, bound, rest = [], set(), list(atoms)
    while rest:
        rest.sort(key=lambda a: -sum(v in bound for v in a[:3]))
        a = rest.pop(0)
        order.append(a)
        bound |= set(a[:3])

    def ext(i, e):
        if i == len(order):
            return dict(e)
        X, Y, Z, kind = order[i]
        x, y, z = e.get(X), e.get(Y), e.get(Z)
        if x is not None and y is not None:
            v = T.get((x, y))
            cands = [(x, y, v)] if v is not None else []
        elif x is not None:
            cands = [(x, yy, v) for yy, v in list(g.left[x].items())]
        elif y is not None:
            cands = [(xx, y, v) for xx, v in list(g.right[y].items())]
        elif z is not None:
            cands = [(xx, yy, z) for (xx, yy) in list(g.rev.get(z, ()))]
        else:
            cands = [(xx, yy, v) for (xx, yy), v in list(T.items())]
        for (xx, yy, v) in cands:
            if z is not None and v != z:
                continue
            fr = how.get((xx, yy)) == "fresh"
            if (kind == "bth" and not fr) or (kind == "nbth" and fr):
                continue
            e2 = dict(e)
            ok = True
            for var, val in ((X, xx), (Y, yy), (Z, v)):
                if var in e2 and e2[var] != val:
                    ok = False
                    break
                e2[var] = val
            if ok:
                r = ext(i + 1, e2)
                if r is not None:
                    return r
        return None

    return ext(0, {})


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
    pats = [parse(s) for s in sys.argv[3:]]
    hits = {n: 0 for n, _ in pats}
    ex = {}
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
    ns = 0
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), ps, rc, pd)
            except G.Conflict:
                seed += 1
                continue
            ns += 1
            for n, atoms in pats:
                r = find(g, atoms)
                if r is not None:
                    hits[n] += 1
                    ex.setdefault(n, (seed, r))
            seed += 1
    except PE.Deadline:
        pass
    print(f"states {ns}")
    for n, _ in pats:
        print(f"{hits[n]:7d}  {n}   e.g. {ex.get(n)}")


if __name__ == "__main__":
    main()
