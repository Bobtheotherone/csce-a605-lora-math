"""pre.py: backward pattern saturation for time-free GA invariants (agent-derived tool, 2026-12-02, clock ~11:10).

A pattern is a conjunction of products x*y=z over variables (non-injective: variables may coincide).  A time-free
invariant says that a pattern never occurs in a GA state.  One GA step on the pending pair ($a,$b) adds exactly the
products of the base axiom l2_sr_p2g (round g23d, SR_P2G):
    $a*$b = w;   X*w = Z   if rtp(X,$a) & fv(X,Z,$b);
    w*Y = Z      if rtp(Z,$a) & fv(Z,XZ,$b) & Z*XZ = Q & C*Q = Y & (C*$a = $b | rtp(W,$a) & fv(W,C,$b))
with rtp(S,C) = (R*S = C | C*X = K & X*K = S) and fv(S,X,F) = (X*S = P & X*P = F), all on old elements.
So a post-step occurrence of pattern K in which the set W of variables equal to w is nonempty has a pre-step
"pre-image": the old atoms of K plus, for each atom meeting W, the condition above (DNF), plus $a*$b undefined.
For each pre-image conjunct D:  subsumed (some known core maps homomorphically into D)  /  never occurs on the GA
sample -> generalized greedily to a minimal never-occurring core (a new invariant candidate)  /  occurs with $a*$b
defined only (needs a pending-pair invariant)  /  occurs with $a*$b undefined (K would be reachable: violation).
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import itertools
import os
import random
import sys
import time

LAB = os.environ.get("GALAB", "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, LAB)
sys.path.insert(0, os.path.join(LAB, "runs9", "e9663ext"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
PA, PB = "$a", "$b"


class Fresh:
    def __init__(self):
        self.n = 0

    def __call__(self, base):
        self.n += 1
        return f"{base}_{self.n}"


# ---------------------------------------------------------------- DNF helpers (a DNF is a list of atom lists)
def atom(x, y, z):
    return [[(x, y, z)]]


def conj(*dnfs):
    out = [[]]
    for d in dnfs:
        out = [a + b for a in out for b in d]
    return out


def disj(*dnfs):
    return [c for d in dnfs for c in d]


def rtp(s, c, F):
    R, X, K = F("R"), F("X"), F("K")
    return [[(R, s, c)], [(c, X, K), (X, K, s)]]


def fv(s, x, f, F):
    P = F("P")
    return [[(x, s, P), (x, P, f)]]


def yy(s, xv, A, B, F):
    return conj(rtp(s, A, F), fv(s, xv, B, F))


def coef(cu, A, B, F):
    return disj(atom(cu, A, B), yy(F("W"), cu, A, B, F))


# ---------------------------------------------------------------- normalisation
def normalize(atoms):
    """apply ('=',u,v) equalities and functionality x*y unique; None if $a*$b becomes defined (pending pair)"""
    par = {}

    def find(v):
        while par.get(v, v) != v:
            par[v] = par.get(par[v], par[v])
            v = par[v]
        return v

    def union(u, v):
        u, v = find(u), find(v)
        if u == v:
            return
        if v in (PA, PB) and u not in (PA, PB):
            u, v = v, u
        if u == PB and v == PA:
            u, v = v, u
        par[v] = u

    prods = []
    for a in atoms:
        if a[0] == "=":
            union(a[1], a[2])
        else:
            prods.append(a)
    while True:
        seen, changed = {}, False
        for (x, y, z) in prods:
            k = (find(x), find(y))
            zz = find(z)
            if k in seen and seen[k] != zz:
                union(seen[k], zz)
                changed = True
                break
            seen[k] = zz
        if not changed:
            break
    out = sorted({(find(x), find(y), find(z)) for (x, y, z) in prods})
    if any(x == find(PA) and y == find(PB) for (x, y, z) in out) and PA in {v for a in out for v in a}:
        return None
    return tuple(out)


def variables(atoms):
    vs = []
    for a in atoms:
        for v in a:
            if v not in vs:
                vs.append(v)
    return vs


# ---------------------------------------------------------------- pre-image
def preimage(atoms, W, F):
    old, opts = [], []
    for (x, y, z) in atoms:
        k = (x in W) + (y in W) + (z in W)
        if k == 0:
            old.append((x, y, z))
            continue
        if k > 1:
            return []
        if z in W:
            opts.append([[("=", x, PA), ("=", y, PB)]])
        elif y in W:
            opts.append(yy(x, z, PA, PB, F))
        else:
            XZ, Q, C = F("XZ"), F("Q"), F("C")
            opts.append(conj(yy(z, XZ, PA, PB, F), atom(z, XZ, Q), atom(C, Q, y), coef(C, PA, PB, F)))
    res = []
    for combo in itertools.product(*opts):
        r = normalize(old + [a for part in combo for a in part])
        if r is not None:
            res.append(r)
    return res


def wsets(atoms, maxw):
    vs = variables(atoms)
    bad = set()
    for (x, y, z) in atoms:
        for u, v in ((x, y), (x, z), (y, z)):
            bad.add(frozenset((u, v)))
    out = []
    for k in range(1, maxw + 1):
        for W in itertools.combinations(vs, k):
            if any(frozenset((u, v)) in bad or u == v for u, v in itertools.combinations(W, 2)):
                continue
            if any(v in (PA, PB) for v in W):
                pass
            out.append(set(W))
    return out


# ---------------------------------------------------------------- structures and matching
class Struct:
    def __init__(self, T, label=""):
        self.T = T
        self.left = collections.defaultdict(dict)
        self.right = collections.defaultdict(dict)
        self.rev = collections.defaultdict(list)
        for (x, y), v in T.items():
            self.left[x][y] = v
            self.right[y][x] = v
            self.rev[v].append((x, y))
        self.label = label


def plan(atoms, bound=()):
    order, b, rest = [], set(bound), list(atoms)
    while rest:
        def score(a):
            x, y, z = a
            return (2 * ((x in b) and (y in b)) + (x in b) + (y in b) + (z in b))
        rest.sort(key=lambda a: -score(a))
        a = rest.pop(0)
        order.append(a)
        b |= set(a)
    return order


def match_old(S, atoms, accept=None, budget=None, und=None):
    """first assignment (dict) of the variables with all atoms in S, or None; dynamic atom order (fewest candidates).
    und: optional list of variable pairs (x, y) whose product must be UNDEFINED in S; checked as soon as both are bound
    (early pruning for pending-pair patterns; added 2026-12-02 14:05)"""
    atoms = list(dict.fromkeys(atoms))
    und = list(und or ())
    uvars = {v for pr in und for v in pr}
    deg = {}
    for a_ in atoms:
        for v in set(a_):
            deg[v] = deg.get(v, 0) + 1
    cnt = [0]
    T, left, right, rev = S.T, S.left, S.right, S.rev
    ntot = len(T)

    def ncand(a, e):
        x, y, z = e.get(a[0]), e.get(a[1]), e.get(a[2])
        if x is not None and y is not None:
            return 0
        if x is not None:
            return len(left.get(x, ()))
        if y is not None:
            return len(right.get(y, ()))
        if z is not None:
            return len(rev.get(z, ()))
        return ntot

    def ext(rest, e):
        if not rest:
            return dict(e) if (accept is None or accept(e)) else None
        cnt[0] += 1
        if budget is not None and cnt[0] > budget:
            raise TimeoutError
        i = min(range(len(rest)), key=lambda j: (ncand(rest[j], e),
                                                  -sum(1 for v in rest[j] if v in uvars and v not in e),
                                                  -sum(deg[v] for v in rest[j] if v not in e)))
        X, Y, Z = rest[i]
        rest2 = rest[:i] + rest[i + 1:]
        x, y, z = e.get(X), e.get(Y), e.get(Z)
        if x is not None and y is not None:
            v = T.get((x, y))
            if v is None or (z is not None and v != z):
                return None
            cands = ((x, y, v),)
        elif x is not None:
            cands = [(x, yy_, v) for yy_, v in left.get(x, {}).items()]
        elif y is not None:
            cands = [(xx, y, v) for xx, v in right.get(y, {}).items()]
        elif z is not None:
            cands = [(xx, yy_, z) for (xx, yy_) in rev.get(z, ())]
        else:
            cands = [(xx, yy_, v) for (xx, yy_), v in T.items()]
        for (cx, cy, cv) in cands:
            if z is not None and cv != z:
                continue
            new = []
            ok = True
            for var, val in ((X, cx), (Y, cy), (Z, cv)):
                cur = e.get(var)
                if cur is None:
                    e[var] = val
                    new.append(var)
                elif cur != val:
                    ok = False
                    break
            if ok and und and new:
                for (ux, uy) in und:
                    if (ux in new or uy in new) and ux in e and uy in e and (e[ux], e[uy]) in T:
                        ok = False
                        break
            r = ext(rest2, e) if ok else None
            for var in new:
                del e[var]
            if r is not None:
                return r
        return None

    return ext(atoms, {})


# ---- matcher v5 (2026-12-02 ~15:50, from match5.py): v4 (exact counts, forward checking, independent components
# with memo, projection of dangling variables) plus unit propagation, count-only forward checks and lazy tie-breaks;
# agrees with match_old on 2,838 comparisons (0 disagreements), 3-8x faster than v4 per state (speedcmp.py)
def match(S, atoms, accept=None, budget=None, und=None, stats=None):
    atoms = list(dict.fromkeys(atoms))
    und = list(und or ())
    uvars = {v for pr in und for v in pr}
    upart = {}
    for (ux, uy) in und:
        upart.setdefault(ux, []).append((ux, uy))
        upart.setdefault(uy, []).append((ux, uy))
    deg = {}
    for a_ in atoms:
        for v in set(a_):
            deg[v] = deg.get(v, 0) + 1
    cnt = [0]
    T, left, right, rev = S.T, S.left, S.right, S.rev
    ntot = len(T)
    E0 = {}
    memo = {}

    def und_ok(var, e):
        for (ux, uy) in upart.get(var, ()):
            if ux in e and uy in e and (e[ux], e[uy]) in T:
                return False
        return True

    def count_of(a, e):
        x, y, z = e.get(a[0]), e.get(a[1]), e.get(a[2])
        if x is not None:
            if z is not None:
                r = rev.get(z, ())
                lx = left.get(x, E0)
                if len(r) <= len(lx):
                    return sum(1 for (xx, _) in r if xx == x)
                return sum(1 for v in lx.values() if v == z)
            return len(left.get(x, E0))
        if y is not None:
            if z is not None:
                r = rev.get(z, ())
                ry = right.get(y, E0)
                if len(r) <= len(ry):
                    return sum(1 for (_, yy) in r if yy == y)
                return sum(1 for v in ry.values() if v == z)
            return len(right.get(y, E0))
        if z is not None:
            return len(rev.get(z, ()))
        return ntot

    def cands_of(a, e):
        x, y, z = e.get(a[0]), e.get(a[1]), e.get(a[2])
        if z is not None:
            r = rev.get(z, ())
            if x is not None:
                lx = left.get(x, E0)
                if len(r) <= len(lx):
                    return [(x, yy, z) for (xx, yy) in r if xx == x]
                return [(x, yy, z) for yy, v in lx.items() if v == z]
            if y is not None:
                ry = right.get(y, E0)
                if len(r) <= len(ry):
                    return [(xx, y, z) for (xx, yy) in r if yy == y]
                return [(xx, y, z) for xx, v in ry.items() if v == z]
            return [(xx, yy, z) for (xx, yy) in r]
        if x is not None:
            return [(x, yy, v) for yy, v in left.get(x, E0).items()]
        if y is not None:
            return [(xx, y, v) for xx, v in right.get(y, E0).items()]
        return [(xx, yy, v) for (xx, yy), v in T.items()]

    def comps(rest, e):
        groups = []                                   # [varset, atoms]
        for a in rest:
            us = {v for v in a if v not in e}
            hit = [g for g in groups if g[0] & us]
            if not hit:
                groups.append([us, [a]])
            else:
                base = hit[0]
                base[0] |= us
                base[1].append(a)
                for g in hit[1:]:
                    base[0] |= g[0]
                    base[1].extend(g[1])
                    groups.remove(g)
        if und and len(groups) > 1:
            changed = True
            while changed:
                changed = False
                for (ux, uy) in und:
                    if ux in e or uy in e:
                        continue
                    gx = next((g for g in groups if ux in g[0]), None)
                    gy = next((g for g in groups if uy in g[0]), None)
                    if gx is not None and gy is not None and gx is not gy:
                        gx[0] |= gy[0]
                        gx[1].extend(gy[1])
                        groups.remove(gy)
                        changed = True
        return [g[1] for g in groups]

    def ext(rest, e):
        cnt[0] += 1
        if budget is not None and cnt[0] > budget:
            raise TimeoutError
        bound = []                                    # variables bound by unit propagation at this node
        try:
            # (1) unit propagation
            changed = True
            while changed and rest:
                changed = False
                nxt = []
                for a in rest:
                    x, y = e.get(a[0]), e.get(a[1])
                    if x is not None and y is not None:
                        v = T.get((x, y))
                        if v is None:
                            return None
                        zv = e.get(a[2])
                        if zv is None:
                            e[a[2]] = v
                            bound.append(a[2])
                            if und and not und_ok(a[2], e):
                                return None
                            changed = True
                        elif zv != v:
                            return None
                        continue                      # satisfied: drop
                    nxt.append(a)
                rest = nxt
            if not rest:
                return dict(e) if (accept is None or accept(e)) else None
            # (2) counts, forward check, minimal-count atoms
            bn, ties, ncs = None, [], {}
            for a in rest:
                n = count_of(a, e)
                if n == 0:
                    return None
                ncs[a] = n
                if bn is None or n < bn:
                    bn, ties = n, [a]
                elif n == bn:
                    ties.append(a)
            # (4) independent components
            if accept is None and len(rest) >= 3:
                gs = comps(rest, e)
                if len(gs) > 1:
                    gs.sort(key=lambda g_: min(ncs[a] for a in g_))
                    out = dict(e)
                    for g_ in gs:
                        gv = {v for a in g_ for v in a}
                        dep = {v for v in gv if v in e}
                        for (ux, uy) in und:
                            if ux in gv and uy in e:
                                dep.add(uy)
                            if uy in gv and ux in e:
                                dep.add(ux)
                        mk = (tuple(sorted(g_)), tuple(sorted((v, e[v]) for v in dep)))
                        if mk in memo:
                            r = memo[mk]
                        else:
                            r = ext(g_, e)
                            if len(memo) < 50000:
                                memo[mk] = r
                        if r is None:
                            return None
                        out.update(r)
                    return out
            # (3) tie-break only among the minimal atoms
            if len(ties) > 1:
                ch = min(ties, key=lambda a: (-sum(1 for v in a if v in uvars and v not in e),
                                              -sum(deg[v] for v in a if v not in e)))
            else:
                ch = ties[0]
            c = cands_of(ch, e)
            if accept is None and len(c) > 1:
                occ = {}
                for a in rest:
                    if a is ch:
                        continue
                    for v in set(a):
                        if v not in e:
                            occ[v] = occ.get(v, 0) + 1
                dv = [i for i, v in enumerate(ch) if v not in e and v not in occ and v not in uvars and ch.count(v) == 1]
                if dv:
                    keep = [i for i in range(3) if i not in dv]
                    seen, c2 = set(), []
                    for t in c:
                        k = tuple(t[i] for i in keep)
                        if k not in seen:
                            seen.add(k)
                            c2.append(t)
                    c = c2
            X, Y, Z = ch
            rest2 = [a for a in rest if a is not ch]
            for (cx, cy, cv) in c:
                new = []
                ok = True
                for var, val in ((X, cx), (Y, cy), (Z, cv)):
                    cur = e.get(var)
                    if cur is None:
                        e[var] = val
                        new.append(var)
                    elif cur != val:
                        ok = False
                        break
                if ok and und and new:
                    for var in new:
                        if not und_ok(var, e):
                            ok = False
                            break
                r = ext(rest2, e) if ok else None
                for var in new:
                    del e[var]
                if r is not None:
                    return r
            return None
        finally:
            for var in bound:
                del e[var]

    try:
        return ext(atoms, {})
    finally:
        if stats is not None:
            stats.append(cnt[0])


def pat_struct(atoms):
    return Struct({(x, y): z for (x, y, z) in atoms})


def subsumes(core, D):
    return match(pat_struct(D), list(core)) is not None


def components(atoms):
    atoms = list(atoms)
    comp = []
    left = set(range(len(atoms)))
    while left:
        i = left.pop()
        cv, ca = set(atoms[i]), [atoms[i]]
        grow = True
        while grow:
            grow = False
            for j in list(left):
                if cv & set(atoms[j]):
                    cv |= set(atoms[j])
                    ca.append(atoms[j])
                    left.discard(j)
                    grow = True
        comp.append(tuple(sorted(ca)))
    return comp


# ---------------------------------------------------------------- GA sample
def ga_sample(secs, seed, maxstates, adv=True):
    import pateval as PE
    from p9 import greedy9663 as G
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    _sv = list(sys.argv); sys.argv = [sys.argv[0], LAB]
    import tf_fast as TF
    sys.argv = _sv
    out = []
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs + 60
    while time.time() - t0 < secs and len(out) < maxstates:
        rnd = random.Random(seed)
        g = G.GA(rnd.choice([2, 2, 3, 4]))
        try:
            if adv and rnd.random() < 0.5:
                TF.advdrive(g, rnd, rnd.choice([800, 1500]), rnd.choice([6, 10, 14, 24]), rnd.choice([0, 10, 25]),
                            rnd.choice([0.3, 0.6, 0.9]), rnd.choice([0.1, 0.3, 0.5]))
            else:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500]), rnd.choice([4, 6, 8, 10, 14, 20, 30]),
                         rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
        except G.Conflict:
            seed += 1
            continue
        out.append(Struct(dict(g.T), label=str(seed)))
        seed += 1
    return out


class Oracle:
    def __init__(self, states, budget=60000):
        self.states = states
        self.budget = budget
        self.cache = {}
        self.timeouts = 0

    def occurs(self, atoms, pending=False):
        key = (tuple(sorted(atoms)), pending)
        if key in self.cache:
            return self.cache[key]
        acc = None
        if pending:
            def acc(e):
                return e.get(PA) is None or e.get(PB) is None or (e[PA], e[PB]) not in self.S.T
        res = None
        for S in self.states:
            self.S = S
            try:
                m = match(S, list(atoms), accept=acc, budget=self.budget)
            except TimeoutError:
                self.timeouts += 1
                continue
            if m is not None:
                res = (S.label, m)
                break
        self.cache[key] = res
        return res


def generalize(D, oracle, keep_pending=False):
    """minimal never-occurring sub-pattern of D (greedy atom dropping; components first)"""
    cur = None
    for c in sorted(components(D), key=len):
        if oracle.occurs(c) is None:
            cur = list(c)
            break
    if cur is None:
        return None
    for at in sorted(cur, key=lambda a: (PA in a or PB in a, a)):
        trial = [a for a in cur if a != at]
        if not trial:
            continue
        comps = components(trial)
        for c in sorted(comps, key=len):
            if oracle.occurs(c) is None:
                cur = list(c)
                break
    return tuple(sorted(cur))


def show(atoms):
    return ", ".join(f"{x}*{y}={z}" for (x, y, z) in atoms)


# ---------------------------------------------------------------- targets
def target(name, F):
    A, B = "A", "B"
    if name.startswith("PAT:"):
        atoms = []
        for a in name[4:].split(","):
            lhs, z = a.strip().split("=")
            x, y = lhs.split("*")
            atoms.append((x.strip(), y.strip(), z.strip()))
        return [atoms]
    if name == "K2":
        return [[("Y", "C", "Q"), ("C", "Q", "U"), ("U", "Y", "S"), ("Z", "S", "P"), ("Z", "P", "U")]]
    if name == "K3":
        return [[("C", "Y", "D"), ("C", "Y2", "D"), ("Y", "C", "Q"), ("C", "Q", "U"), ("U", "Y", "S"),
                 ("Y2", "C", "Q2"), ("C", "Q2", "U2"), ("Z", "S", "P"), ("Z", "P", "U2")]]
    if name == "M3G":
        return conj(yy("Y", "XY", A, B, F), atom("Y", "XY", "Q"), atom("CU", "Q", "U"), coef("CU", A, B, F),
                    atom("U", "Y", "S"), yy("Y2", "XY2", A, B, F), atom("Y2", "XY2", "Q2"), atom("CU2", "Q2", "U2"),
                    coef("CU2", A, B, F), atom("Z", "S", "P"), atom("Z", "P", "U2"))
    raise KeyError(name)


def run(names, maxw, secs_sample, nstates, seed, depth, tlimit, log):
    t0 = time.time()
    F = Fresh()
    states = ga_sample(secs_sample, seed, nstates)
    log(f"# sample: {len(states)} GA states, {sum(len(S.T) for S in states)} products, {time.time()-t0:.0f}s")
    orc = Oracle(states)
    cores = {}            # name -> atoms
    queue = []
    for nm in names:
        for i, c in enumerate(target(nm, F)):
            c = normalize(c)
            occ = orc.occurs(c)
            log(f"# target {nm}.{i}: {len(c)} atoms; occurs on sample: {occ is not None}")
            cores[f"{nm}.{i}"] = c
            queue.append((f"{nm}.{i}", 0))
    stats = collections.Counter()
    issues = []
    while queue and time.time() - t0 < tlimit:
        kn, d = queue.pop(0)
        K = cores[kn]
        for W in wsets(K, maxw):
            pres = preimage(K, W, F)
            log(f"#  {kn} W={sorted(W)}: {len(pres)} pre-image conjuncts ({time.time()-t0:.0f}s)")
            for D in pres:
                stats["pre"] += 1
                if any(subsumes(C, D) for C in cores.values()):
                    stats["subsumed"] += 1
                    continue
                occ = orc.occurs(D)
                if occ is not None:
                    occp = orc.occurs(D, pending=True)
                    kind = "VIOLATION" if occp is not None else "needs-pending"
                    stats[kind] += 1
                    issues.append((kind, kn, sorted(W), D, occp or occ))
                    log(f"!! {kind}: {kn} W={sorted(W)}: {show(D)}  e.g. {(occp or occ)[0]}")
                    continue
                core = generalize(D, orc)
                nn = f"P{len(cores)}"
                cores[nn] = core
                stats["new"] += 1
                log(f"+ {nn} (from {kn} W={sorted(W)}, depth {d+1}): {show(core)}")
                if d + 1 < depth:
                    queue.append((nn, d + 1))
            if time.time() - t0 > tlimit:
                log("# time limit reached inside the queue")
                break
    log(f"# stats {dict(stats)}; cores {len(cores)}; queue left {len(queue)}; oracle timeouts {orc.timeouts}; {time.time()-t0:.0f}s")
    return cores, issues


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("targets", nargs="+")
    ap.add_argument("--maxw", type=int, default=1)
    ap.add_argument("--sample", type=float, default=60)
    ap.add_argument("--nstates", type=int, default=120)
    ap.add_argument("--seed", type=int, default=500000)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--tlimit", type=float, default=200)
    a = ap.parse_args()
    cores, issues = run(a.targets, a.maxw, a.sample, a.nstates, a.seed, a.depth, a.tlimit, lambda s: print(s, flush=True))
    print("# CORES")
    for k, v in cores.items():
        print(f"{k}: {show(v)}")


# ---------------------------------------------------------------- v2 (2026-12-02 ~11:55): ages and known families
def age_pruned(atoms, W):
    """True if the post-step creation-time invariants exclude the positions W (w is the youngest element):
    ct_noage2 (no X*S=P, X*P=F with X youngest), ct_noage_rl (no Z*X=V, X*Z=P), ct_noage_x (no Z*X=V, X*V=P)"""
    byl = collections.defaultdict(list)
    for (x, y, z) in atoms:
        byl[x].append((y, z))
    for (x, s, p) in atoms:
        if x in W and s not in W and p not in W:
            for (y2, f) in byl[x]:
                if y2 == p and f not in W:
                    return "ct_noage2"
    for (z, x, v) in atoms:
        if x in W and z not in W and v not in W:
            for (y2, p) in byl[x]:
                if y2 == z and p not in W:
                    return "ct_noage_rl"
                if y2 == v and p not in W:
                    return "ct_noage_x"
    return None


BASE_PATTERNS = {          # static invariants of the base (i_*) and the time-free ones validated this morning
    "nolfp": [("R", "S", "S")], "noidem": [("X", "X", "X")], "nosemi": [("Y", "X", "Q"), ("X", "Q", "Y")],
    "noxxx": [("X", "X", "Q"), ("X", "Q", "X")], "noswap": [("X", "S", "Q"), ("X", "Q", "S")],
    "C1": [("X", "Y", "Q"), ("Y", "X", "F"), ("X", "F", "U"), ("X", "U", "Q")],
    "C1b": [("Y", "X", "F"), ("X", "F", "U"), ("X", "U", "Y")], "C1c": [("Y", "X", "F"), ("X", "F", "U"), ("X", "U", "X")],
    "C1d": [("Y", "X", "F"), ("X", "F", "U"), ("X", "U", "F")], "S1": [("Y", "X", "F"), ("X", "F", "X")],
    "K2": [("Y", "C", "Q"), ("C", "Q", "U"), ("U", "Y", "S"), ("Z", "S", "P"), ("Z", "P", "U")],
    "K3": [("C", "Y", "D"), ("C", "Y2", "D"), ("Y", "C", "Q"), ("C", "Q", "U"), ("U", "Y", "S"),
           ("Y2", "C", "Q2"), ("C", "Q2", "U2"), ("Z", "S", "P"), ("Z", "P", "U2")],
    "fixfv": [("X", "Y", "P"), ("X", "P", "Y")], "P3": [("A", "S", "B"), ("X", "S", "P"), ("X", "P", "B")],
    "fv2cyc": [("X1", "S", "P1"), ("X1", "P1", "F"), ("X2", "F", "P2"), ("X2", "P2", "S")],
    "Ufv_min": [("Y", "XY", "Q"), ("XY", "Q", "U"), ("X", "U", "P2"), ("X", "P2", "Y")],
    "K2S_noZ": [("B", "C", "Q"), ("C", "Q", "A"), ("Z", "P", "A"), ("P", "Z", "P1"), ("P", "P1", "B")],
    # 2026-12-02 ~13:00, 0 hits in 4,370 + 6,460 fresh states (pretest.py); RR: x*y=z, x in Rt+(y), y in Rt+(z)
    "RRrr": [("X", "Y", "Z"), ("R", "Y", "X"), ("R2", "Z", "Y")],
    "RRru": [("X", "Y", "Z"), ("R", "Y", "X"), ("Y", "U", "K"), ("U", "K", "Z")],
    "RRur": [("X", "Y", "Z"), ("X", "U", "K"), ("U", "K", "Y"), ("R2", "Z", "Y")],
    "RRuu": [("X", "Y", "Z"), ("X", "U", "K"), ("U", "K", "Y"), ("Y", "U2", "K2"), ("U2", "K2", "Z")],
    # crossed fv pair with Aa in Rt+(A)
    "Xfvr": [("Bb", "Aa", "P1"), ("Bb", "P1", "B"), ("B", "A", "P"), ("B", "P", "Bb"), ("R", "A", "Aa")],
    "Xfvu": [("Bb", "Aa", "P1"), ("Bb", "P1", "B"), ("B", "A", "P"), ("B", "P", "Bb"), ("Aa", "U", "K"), ("U", "K", "A")],
}


def l2arg(y, xy, u, A, B, F):
    """U = CU*(Y*XY) with Y in Y(A,B), XY its x-value, CU virtual or cross"""
    Q, CU = F("Q"), F("CU")
    return conj(yy(y, xy, A, B, F), atom(y, xy, Q), atom(CU, Q, u), coef(CU, A, B, F))


def family(name, F):
    A, B = "A", "B"
    if name == "M7":
        return conj(l2arg("Y", "XY", "U", A, B, F), yy("U", "XU", A, B, F))
    if name == "M2":
        return conj(l2arg("Y", "XY", "U", A, B, F), yy("Y2", "U", A, B, F))
    if name == "ub":
        return conj(l2arg("Y", "XY", "U", A, B, F), fv(B, "Z", "U", F))
    if name == "cs3":
        return conj(l2arg("Y", "XY", "U", A, B, F), atom("U", A, B))
    if name == "aUb":
        return conj(l2arg("Y", "XY", "U", A, B, F), atom(A, "U", B))
    if name == "YRt":
        return conj(yy("Y1", "X1", A, B, F), yy("Y2", "X2", A, B, F), rtp("Y2", "Y1", F))
    if name == "R2":
        return conj(atom(A, "S", B), yy("Y", "XY", A, B, F), rtp("S", "Y", F))
    if name == "aQb":
        return conj(yy("Y", "XY", A, B, F), atom("Y", "XY", "Q"), atom(A, "Q", B))
    if name == "M3G":
        return target("M3G", F)
    raise KeyError(name)


FAMS2 = ["M7", "M2", "ub", "cs3", "aUb", "YRt", "R2", "aQb", "M3G"]


def known_patterns(F, extra_json=None):
    """name -> normalized atom tuple, for all positive invariants known (base, validated, families in DNF)"""
    out = {}
    for k, v in BASE_PATTERNS.items():
        out[k] = normalize(v)
    for fam in FAMS2:
        for i, c in enumerate(family(fam, F)):
            r = normalize(c)
            if r is not None:
                out[f"{fam}.{i}"] = r
    if extra_json:
        import json
        for i, c in enumerate(json.load(open(extra_json))):
            out[f"cat{i}"] = tuple(map(tuple, c))
    return out
