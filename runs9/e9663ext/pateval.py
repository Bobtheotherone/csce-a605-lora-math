"""Evaluate step-lemma formulas (family members, ycase translations) on the simulated GA construction, at every fresh
step (a,b) BEFORE the step: counts the steps at which a formula is violated (it should be 0 for a true step lemma).
Formula syntax: ![vars]: ~(A1 & ... ) or ![vars]: ((A1 & ...) => HEAD); atoms p, bth, yy, fv, rtp, rt, X = Y, X != Y,
~?[V9]: p(X,Y,V9) (undefined product), ~?[S9,X9,F9]: (...p(X9,F9,B)) (B is no u_y), ~yy(S); HEAD an equality, or a
conjunction of equalities, or bth(..).
  python3 pateval.py FORMULAFILE SECONDS [SEED0]      FORMULAFILE: lines  NAME<TAB>FORMULA
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import random
import re
import sys
import time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p9 import greedy9663 as G  # noqa: E402
import ycase  # noqa: E402


def parse_atom(a):
    a = a.strip()
    m = re.match(r"^~\?\[Vu9\]:\s*p\(([^,]+),([^,]+),Vu9\)$", a)
    if m:
        return ("undef", m.group(1), m.group(2))
    m = re.match(r"^~\?\[Su9,Xu9,Fu9\]:.*p\(Xu9,Fu9,([A-Za-z0-9_]+)\)\)$", a)
    if m:
        return ("notu", m.group(1))
    m = re.match(r"^~yy\(([^()]*)\)$", a)
    if m:
        return ("nyy", m.group(1))
    m = re.match(r"^~bth\(([^()]*)\)$", a)
    if m:
        return ("nbth",) + tuple(x.strip() for x in m.group(1).split(","))
    return ycase.atom(ycase.strip_par(a))


def parse(f):
    f = f.strip(); vs = []
    m = re.match(r"^!\[([^\]]*)\]:\s*(.*)$", f)
    if m:
        vs = [v.strip() for v in m.group(1).split(",")]; f = m.group(2).strip()
    f = ycase.strip_par(f)
    if f.startswith("~(") and ycase.strip_par(f[1:]) != f[1:]:
        body, head = ycase.strip_par(f[1:]), None
    else:
        parts = ycase.split_top(f, "=>")
        if len(parts) == 1:
            body, head = ycase.strip_par(f[1:]), None
        else:
            body, head = ycase.strip_par(parts[0]), ycase.strip_par(parts[1])
    atoms = [parse_atom(x) for x in ycase.split_top(body, "&")]
    heads = None
    if head is not None:
        heads = [parse_atom(ycase.strip_par(h)) for h in ycase.split_top(head, "&")]
    return atoms, heads


class Ev:
    def __init__(self, g, a, b):
        self.g, self.a, self.b = g, a, b
        T = g.T
        cand = {y for (r, y) in g.rev.get(a, ())}
        for x, q in g.left[a].items():
            u = T.get((x, q))
            if u is not None:
                cand.add(u)
        self.Y = {}
        for y in cand:
            if a not in g.rtplus(y):
                continue
            for (x, p) in g.rev.get(b, ()):
                if T.get((x, y)) == p:
                    self.Y[y] = x
        self._U = None
        self._upinv = None

    def U(self):
        if self._U is None:
            T = self.g.T; self._U = set()
            for y, x in self.Y.items():
                f = T.get((y, x))
                if f is not None and (x, f) in T:
                    self._U.add(T[(x, f)])
        return self._U

    def upinv(self):
        if self._upinv is None:
            self._upinv = collections.defaultdict(set)
            for u, ys in self.g.up.items():
                for y in ys:
                    self._upinv[y].add(u)
        return self._upinv

    def val(self, env, z):
        if z == "a":
            return self.a
        if z == "b":
            return self.b
        return env.get(z)

    def gen(self, at, env):
        """yield extensions of env satisfying atom at (None result = cannot generate yet)"""
        g, T = self.g, self.g.T
        k = at[0]; V = lambda z: self.val(env, z)
        def bind(pairs):
            e = dict(env)
            for var, v in pairs:
                cur = self.val(e, var)
                if cur is None:
                    e[var] = v
                elif cur != v:
                    return None
            return e
        if k in ("p", "bth"):
            x, y, z = (V(t) for t in at[1:])
            def ok(xx, yy_):
                return k == "p" or g.how.get((xx, yy_)) == "fresh"
            if x is not None and y is not None:
                v = T.get((x, y))
                if v is not None and ok(x, y):
                    e = bind([(at[3], v)])
                    if e is not None:
                        yield e
            elif x is not None:
                for yy_, v in list(g.left[x].items()):
                    if (z is None or v == z) and ok(x, yy_):
                        e = bind([(at[2], yy_), (at[3], v)])
                        if e is not None:
                            yield e
            elif y is not None:
                for xx, v in list(g.right[y].items()):
                    if (z is None or v == z) and ok(xx, y):
                        e = bind([(at[1], xx), (at[3], v)])
                        if e is not None:
                            yield e
            elif z is not None:
                for (xx, yy_) in list(g.rev.get(z, ())):
                    if ok(xx, yy_):
                        e = bind([(at[1], xx), (at[2], yy_)])
                        if e is not None:
                            yield e
            else:
                raise LookupError
        elif k == "yy":
            s = V(at[1])
            if s is not None:
                if s in self.Y:
                    yield env
            else:
                for s in self.Y:
                    yield bind([(at[1], s)])
        elif k == "fv":
            s, x, f = (V(t) for t in at[1:])
            if s is not None:
                xs = [x] if x is not None else list(g.right[s].keys())
                for xx in xs:
                    p = T.get((xx, s))
                    if p is None:
                        continue
                    ff = T.get((xx, p))
                    if ff is not None and (f is None or ff == f):
                        e = bind([(at[2], xx), (at[3], ff)])
                        if e is not None:
                            yield e
            elif f is not None:
                for (xx, p) in list(g.rev.get(f, ())):
                    if x is not None and xx != x:
                        continue
                    for ss, v in list(g.left[xx].items()):
                        if v == p:
                            e = bind([(at[1], ss), (at[2], xx)])
                            if e is not None:
                                yield e
            else:
                raise LookupError
        elif k in ("rtp", "rt"):
            s, c = V(at[1]), V(at[2])
            if s is not None:
                cs = g.rtplus(s) if k == "rtp" else set(g.right[s].values())
                if c is not None:
                    if c in cs:
                        yield env
                else:
                    for cc in cs:
                        yield bind([(at[2], cc)])
            elif c is not None:
                ss = {yy_ for (r, yy_) in g.rev.get(c, ())}
                if k == "rtp":
                    ss |= self.upinv().get(c, set())
                for s2 in ss:
                    yield bind([(at[1], s2)])
            else:
                raise LookupError
        elif k in ("eq", "neq"):
            l, r = V(at[1]), V(at[2])
            if l is not None and r is not None:
                if (l == r) == (k == "eq"):
                    yield env
            elif k == "eq" and (l is not None or r is not None):
                yield bind([(at[1], r)]) if l is None else bind([(at[2], l)])
            else:
                raise LookupError
        elif k == "ct":
            x, y = V(at[1]), V(at[2])
            if x is None or y is None:
                raise LookupError
            if x < y:
                yield env
        elif k == "nbth":
            x, y, z = (V(t) for t in at[1:])
            if x is None or y is None:
                raise LookupError
            if T.get((x, y)) == z and g.how.get((x, y)) != "fresh":
                yield env
        elif k == "undef":
            x, y = V(at[1]), V(at[2])
            if x is None or y is None:
                raise LookupError
            if (x, y) not in T:
                yield env
        elif k == "notu":
            u = V(at[1])
            if u is None:
                raise LookupError
            if u not in self.U():
                yield env
        elif k == "nyy":
            s = V(at[1])
            if s is None:
                raise LookupError
            if s not in self.Y:
                yield env
        else:
            raise ValueError(at)

    def cost(self, at, env):
        V = lambda z: self.val(env, z)
        free = [t for t in at[1:] if V(t) is None]
        k = at[0]
        if not free:
            return 0
        if k in ("undef", "notu", "nyy", "neq", "ct", "nbth"):
            return 10 ** 9
        if k == "eq":
            return 1 if len(free) == 1 else 10 ** 9
        if k in ("p", "bth"):
            if len(free) == 1:
                return 1 if V(at[1]) is not None and V(at[2]) is not None else 5
            if len(free) == 2:
                return 20
            return 10 ** 9
        if k == "yy":
            return 3
        if k == "fv":
            return 8 if V(at[1]) is not None else 30 if V(at[3]) is not None else 10 ** 9
        if k in ("rtp", "rt"):
            return 10 if V(at[1]) is not None else 25 if V(at[2]) is not None else 10 ** 9
        return 10 ** 9

    def sat(self, atoms, env, heads):
        if not atoms:
            if heads is None:
                return True
            for h in heads:          # violation needs some head conjunct false
                if h[0] == "eq":
                    if self.val(env, h[1]) != self.val(env, h[2]):
                        return True
                elif h[0] == "bth":
                    x, y, z = (self.val(env, t) for t in h[1:])
                    if not (self.g.T.get((x, y)) == z and self.g.how.get((x, y)) == "fresh"):
                        return True
            return False
        i = min(range(len(atoms)), key=lambda j: self.cost(atoms[j], env))
        at = atoms[i]; rest = atoms[:i] + atoms[i + 1:]
        if self.cost(at, env) >= 10 ** 9:
            raise RuntimeError(f"cannot order atoms {atoms} env {env}")
        for e in self.gen(at, env):
            if e is not None and self.sat(rest, e, heads):
                return True
        return False


class Deadline(Exception):
    pass


DEADLINE = [float("inf")]


class H(G.GA):
    def __init__(g, k, forms, stats):
        super().__init__(k); g.forms = forms; g.stats = stats

    def step(g, a, b):
        if (a, b) in g.T:
            return
        if time.time() > DEADLINE[0]:
            raise Deadline()
        if not g.forced_value(a, b):
            ev = Ev(g, a, b)
            g.stats["steps"] += 1
            for nm, (atoms, heads) in g.forms.items():
                if ev.sat(atoms, {}, heads):
                    g.stats[nm] += 1
                    g.stats.setdefault("ex_" + nm, (a, b, g.n))
        super().step(a, b)


def drive(g, rnd, steps, pool_small, recent, pdrive):
    for _ in range(steps):
        n = g.n
        pool = list(range(min(n, pool_small))) + (list(range(max(0, n - recent), n)) if recent else [])
        if rnd.random() < pdrive:
            x, y, z = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
            g.step(z, y); p1 = g.T[(z, y)]; g.step(x, y); p2 = g.T[(x, y)]
            g.step(x, p2); p3 = g.T[(x, p2)]; g.step(p1, p3); p4 = g.T[(p1, p3)]; g.step(y, p4)
        else:
            g.step(rnd.choice(pool), rnd.choice(pool))


def main():
    path, secs = sys.argv[1], float(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 9000
    forms = {}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            nm, f = line.split("\t", 1)
            if f.strip() in ("TRUE", "None"):
                continue
            forms[nm] = parse(f)
    stats = collections.Counter()
    t0 = time.time(); s0 = seed
    DEADLINE[0] = t0 + secs
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            g = H(rnd.choice([2, 3]), forms, stats)
            drive(g, rnd, rnd.choice([1500, 4000, 8000]), rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9]))
            seed += 1
    except Deadline:
        pass
    print(f"seeds {s0}..{seed - 1}, steps checked {stats['steps']}")
    for nm in forms:
        print(f"{stats[nm]:8d}  {nm}  {stats.get('ex_' + nm, '')}")


if __name__ == "__main__":
    main()
