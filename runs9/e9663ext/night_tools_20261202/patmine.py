"""Mine small time-free forbidden product patterns from the configurations of the open members (agent-derived,
2026-12-02 ~08:45).  A member configuration (rtp/yy/rt/up expanded into p-atoms, one variant per choice; a, b treated
as ordinary variables) is a list of p-atoms plus side conditions.  Every connected subset of 2..KMAX p-atoms is a
candidate pattern; candidates are canonicalised and counted on GA final states; those with 0 matches are reported,
and each member variant is marked COVERED if it contains a 0-match candidate.
  python3 patmine.py MEMBERS_TSV KMAX SECONDS SEED0 OUT_JSON
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, json, itertools, random, time, collections, re
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
import ycase


def variants(formula):
    """-> list of (atoms, neqs, nbths) with atoms = [(X,Y,Z)] p-atoms; constants a,b -> variables A_,B_"""
    vs, atoms, head = ycase.parse(formula)
    A = [ycase.atom(x) for x in atoms]
    n = [0]
    def fresh(s):
        n[0] += 1; return f"{s}_{n[0]}"
    c = lambda x: {"a": "A_", "b": "B_"}.get(x, x)
    base, choices, neqs, nbths = [], [], [], []
    for x in A:
        k = x[0]
        if k == "yy":
            Y = c(x[1]); R, X, Q = fresh("R"), fresh("X"), fresh("Q")
            choices.append([[(R, Y, "A_")], [("A_", X, Q), (X, Q, Y)]])
        elif k == "fv":
            S, X, F = map(c, x[1:]); P = fresh("P"); base += [(X, S, P), (X, P, F)]
        elif k in ("p", "bth"):
            base.append(tuple(map(c, x[1:])))
        elif k in ("rtp", "rt", "up"):
            S, C = map(c, x[1:]); R, X, Q = fresh("R"), fresh("X"), fresh("Q")
            rt, up = [(R, S, C)], [(C, X, Q), (X, Q, S)]
            choices.append([rt, up] if k == "rtp" else ([rt] if k == "rt" else [up]))
        elif k == "neq":
            neqs.append((c(x[1]), c(x[2])))
        elif k == "eq":
            return []                                  # equality in the body: skip member
        elif k == "old":
            continue
        else:
            return []
    if head is not None:
        h = head.strip()
        m = re.match(r"^\(?\s*([A-Za-z0-9_]+)\s*=\s*([A-Za-z0-9_]+)\s*\)?$", h)
        if m:
            neqs.append((c(m.group(1)), c(m.group(2))))
        else:
            m = re.match(r"^\(?\s*bth\(([^)]*)\)\s*\)?$", h)
            if m:
                nbths.append(tuple(c(v.strip()) for v in m.group(1).split(",")))
            else:
                return []                              # disjunctive or rtp heads: not handled
    out = []
    for combo in (itertools.product(*choices) if choices else [()]):
        out.append((base + [a for lst in combo for a in lst], neqs, nbths))
    return out


def canon(atoms):
    """canonical form of a set of p-atoms under variable renaming (brute force over atom orders, small k)"""
    best = None
    for perm in itertools.permutations(atoms):
        m, out = {}, []
        for a in perm:
            t = []
            for v in a:
                if v not in m: m[v] = f"V{len(m)}"
                t.append(m[v])
            out.append(tuple(t))
        key = tuple(out)
        if best is None or key < best: best = key
    return best


def connected_subsets(atoms, kmax):
    idx = range(len(atoms)); res = set()
    nb = {i: {j for j in idx if j != i and set(atoms[i]) & set(atoms[j])} for i in idx}
    def grow(cur, frontier):
        if len(cur) >= 2: res.add(frozenset(cur))
        if len(cur) == kmax: return
        for j in sorted(frontier):
            if j > min(cur) and j not in cur:
                grow(cur | {j}, (frontier | nb[j]) - (cur | {j}))
    for i in idx:
        grow({i}, nb[i])
    return res


class Matcher:
    def __init__(self, g):
        self.T, self.left, self.right, self.rev = g.T, g.left, g.right, g.rev

    def exists(self, pat):
        # order atoms: greedy most-bound-first
        order, bound = [], set()
        rest = list(pat)
        while rest:
            rest.sort(key=lambda a: -sum(v in bound for v in a))
            a = rest.pop(0); order.append(a); bound |= set(a)
        return self._ext(order, 0, {})

    def _ext(self, order, i, env):
        if i == len(order): return True
        X, Y, Z = order[i]; x, y, z = env.get(X), env.get(Y), env.get(Z)
        T = self.T
        if x is not None and y is not None:
            v = T.get((x, y)); cands = [(x, y, v)] if v is not None else []
        elif x is not None:
            cands = [(x, yy, v) for yy, v in self.left[x].items()]
        elif y is not None:
            cands = [(xx, y, v) for xx, v in self.right[y].items()]
        elif z is not None:
            cands = [(xx, yy, z) for (xx, yy) in self.rev.get(z, ())]
        else:
            cands = [(xx, yy, v) for (xx, yy), v in T.items()]
        for (xx, yy, v) in cands:
            if z is not None and v != z: continue
            e = dict(env); ok = True
            for var, val in ((X, xx), (Y, yy), (Z, v)):
                if var in e and e[var] != val: ok = False; break
                e[var] = val
            if ok and self._ext(order, i + 1, e): return True
        return False


def main():
    mfile, kmax, secs, seed, outp = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    members = [l.split("\t", 1) for l in open(mfile).read().splitlines() if l.strip()]
    mv, cands = {}, {}
    import os
    cache = {}
    for nm, f in members:
        vs = variants(f)
        if not vs: print("skipped", nm); continue
        mv[nm] = []
        if os.environ.get("BASEONLY"):
            common = [a for a in vs[0][0] if all(a in v[0] for v in vs)]
            vs = [(common, vs[0][1], vs[0][2])]
        for vi, (atoms, neqs, nbths) in enumerate(vs):
            keys = set()
            for sub in connected_subsets(atoms, kmax):
                pat = tuple(sorted(atoms[i] for i in sub))
                if pat not in cache: cache[pat] = canon(list(pat))
                key = cache[pat]; keys.add(key); cands.setdefault(key, list(pat))
            mv[nm].append(sorted(keys))
    print(len(cands), "candidate patterns from", len(mv), "members", flush=True)
    alive = set(cands); t0 = time.time(); PE.DEADLINE[0] = t0 + secs; nstates = 0
    try:
        while time.time() - t0 < secs and alive:
            rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), ps, rc, pd)
            except G.Conflict:
                seed += 1; continue
            M = Matcher(g); nstates += 1
            for key in list(alive):
                if M.exists(list(key)): alive.discard(key)
            seed += 1
    except PE.Deadline:
        pass
    print(f"states {nstates}; patterns never matched: {len(alive)} of {len(cands)}")
    cov = {}
    for nm, vl in mv.items():
        cov[nm] = [any(k in alive for k in keys) for keys in vl]
        print(f"{nm:14s} variants {len(vl):3d} covered {sum(cov[nm]):3d}")
    minimal = [k for k in alive if not any(set(k2) < set(k) for k2 in alive if len(k2) < len(k))]
    json.dump({"alive": [list(map(list, k)) for k in alive], "coverage": cov, "states": nstates}, open(outp, "w"))
    print("smallest never-matched patterns:")
    for k in sorted(alive, key=len)[:40]:
        print("  ", " & ".join(f"p({a},{b},{c})" for a, b, c in k))


if __name__ == "__main__":
    main()
