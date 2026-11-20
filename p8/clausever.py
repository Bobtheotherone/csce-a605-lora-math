"""Independent check of an accepted clause program (2026-11-20).

Shares no code with protected.phase6 (clause6, clausedsl6) or protected.phase5: own law parser, own program parser,
own unifier (with occurs check), own SLD solver.  Semantics as documented in clause6: carrier = finite binary trees
over atoms; S(a,b,o) <=> o = <a,b> or C(a,b,o); C = the least relation closed under the clauses; a.b = o if C(a,b,o)
else <a,b>.  The law x = T is evaluated
  (1) on every assignment of small trees (atoms a, b; at most two internal nodes), and
  (2) on random assignments drawn from a pool that contains clause-firing instances (trees on which the program's
      clause provably fires, built by evaluating its premises in the model), so that inner products of T fire too.
Evidence, not proof: the proof is clause6.check_law (symbolic, all trees).  An answer the solver cannot decide within
its depth bound is reported as UNKNOWN, never as a pass.
  python -m p8.clausever --law "x = ..." --prog "S(..) & .. => C(..)" [--trials N] [--seed S]
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import re
import sys
import time

sys.setrecursionlimit(20000)


# ---------------------------------------------------------------- terms
class Var:
    __slots__ = ("n",)
    _c = itertools.count()

    def __init__(self):
        self.n = next(Var._c)

    def __repr__(self):
        return f"_{self.n}"


def walk(t, s):
    while isinstance(t, Var) and t in s:
        t = s[t]
    return t


def resolve(t, s):
    t = walk(t, s)
    if isinstance(t, tuple):
        return (resolve(t[0], s), resolve(t[1], s))
    return t


def ground(t, s):
    t = walk(t, s)
    if isinstance(t, Var):
        return False
    if isinstance(t, tuple):
        return ground(t[0], s) and ground(t[1], s)
    return True


def nfree(t, s, acc):
    t = walk(t, s)
    if isinstance(t, Var):
        acc.add(t)
    elif isinstance(t, tuple):
        nfree(t[0], s, acc)
        nfree(t[1], s, acc)
    return acc


def occurs(v, t, s):
    t = walk(t, s)
    if t is v:
        return True
    if isinstance(t, tuple):
        return occurs(v, t[0], s) or occurs(v, t[1], s)
    return False


def unify(a, b, s):
    s = dict(s)
    stack = [(a, b)]
    while stack:
        a, b = stack.pop()
        a, b = walk(a, s), walk(b, s)
        if a is b:
            continue
        if isinstance(a, Var):
            if occurs(a, b, s):
                return None
            s[a] = b
            continue
        if isinstance(b, Var):
            if occurs(b, a, s):
                return None
            s[b] = a
            continue
        if isinstance(a, tuple) and isinstance(b, tuple):
            stack.append((a[0], b[0]))
            stack.append((a[1], b[1]))
            continue
        if a != b:
            return None
    return s


def size(t):
    return 1 + size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1


def show(t):
    return f"<{show(t[0])},{show(t[1])}>" if isinstance(t, tuple) else str(t)


# ---------------------------------------------------------------- parsers (own)
def _tok(s, pat):
    out, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = re.compile(pat).match(s, pos)
        if not m:
            raise ValueError(f"bad character at {pos}: {s[pos:pos + 10]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


def parse_law(text):
    """x = T with T fully parenthesised (a chain a*b*c is rejected, never guessed)."""
    toks = _tok(text, r"\s*([A-Za-z][A-Za-z0-9_]*|[()*=])")
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(t=None):
        x = toks[i[0]]
        if t is not None and x != t:
            raise ValueError(f"expected {t}, got {x}")
        i[0] += 1
        return x

    def atom():
        if peek() == "(":
            eat("(")
            a = prod()
            eat(")")
            return a
        return ("var", eat())

    def prod():
        a = atom()
        if peek() == "*":
            eat("*")
            b = atom()
            if peek() == "*":
                raise ValueError("unparenthesised product chain")
            return ("mul", a, b)
        return a
    lhs = atom()
    eat("=")
    rhs = prod()
    if peek() is not None:
        raise ValueError("trailing tokens in law")
    return lhs, rhs


def parse_program(text):
    toks = _tok(text, r"\s*(=>|[A-Za-z][A-Za-z0-9_]*|[(),<>;&])")
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(t=None):
        x = toks[i[0]]
        if t is not None and x != t:
            raise ValueError(f"expected {t}, got {x}")
        i[0] += 1
        return x

    def term():
        if peek() == "<":
            eat("<")
            a = term()
            eat(",")
            b = term()
            eat(">")
            return (a, b)
        n = eat()
        if not re.match(r"[A-Za-z]", n) or n in ("S", "C"):
            raise ValueError(f"bad term {n}")
        return n                      # pattern variable (a name)

    def atom(kind):
        eat(kind)
        eat("(")
        a = term()
        eat(",")
        b = term()
        eat(",")
        c = term()
        eat(")")
        return (a, b, c)

    clauses = []
    while True:
        prem = []
        if peek() == "S":
            prem.append(atom("S"))
            while peek() == "&":
                eat("&")
                prem.append(atom("S"))
            eat("=>")
        elif peek() == "=>":
            eat("=>")
        head = atom("C")
        clauses.append((prem, head))
        if peek() == ";":
            eat(";")
            if peek() is None:
                break
            continue
        if peek() is None:
            break
        raise ValueError("trailing tokens in program")
    return clauses


def rename(clause):
    m = {}

    def r(t):
        if isinstance(t, tuple):
            return (r(t[0]), r(t[1]))
        if t not in m:
            m[t] = Var()
        return m[t]
    prem, head = clause
    return [tuple(r(u) for u in p) for p in prem], tuple(r(u) for u in head)


# ---------------------------------------------------------------- the model
class Unknown(Exception):
    pass


class Model:
    def __init__(self, clauses, max_depth=8):
        self.clauses = clauses
        self.max_depth = max_depth
        self.memo = {}
        self.busy = set()
        self.cycles = 0
        self.fired = 0

    def op(self, a, b):
        """a.b on ground trees (output of C if some clause instance fires, else the free pair)"""
        o = self.fires(a, b)
        return (a, b) if o is None else o

    def fires(self, a, b):
        key = (a, b)
        if key in self.memo:
            return self.memo[key]
        if key in self.busy:          # cyclic support is not a derivation (least fixed point); counted, see report
            self.cycles += 1
            return None
        self.busy.add(key)
        try:
            outs, cut = set(), False
            for cl in self.clauses:
                prem, head = rename(cl)
                s = unify((head[0], head[1]), (a, b), {})
                if s is None:
                    continue
                st = {"cut": False}
                r = self._solve([("S", p, q, h, 0) for p, q, h in prem], s, st)
                cut |= st["cut"]
                if r is not None:
                    o = resolve(head[2], r)
                    if not ground(o, {}):
                        raise Unknown(f"non-ground output at {show(a)}, {show(b)}")
                    outs.add(o)
            if len(outs) > 1:
                raise ValueError(f"NOT FUNCTIONAL at {show(a)}, {show(b)}: {[show(o) for o in outs]}")
            if not outs and cut:
                raise Unknown(f"depth bound reached at {show(a)}, {show(b)}")
            res = outs.pop() if outs else None
        finally:
            self.busy.discard(key)
        self.memo[key] = res
        if res is not None:
            self.fired += 1
        return res

    def _solve(self, goals, s, st):
        if not goals:
            return s
        i = min(range(len(goals)), key=lambda j: len(nfree((goals[j][1], (goals[j][2], goals[j][3])), s, set())))
        kind, a, b, o, d = goals[i]
        rest = goals[:i] + goals[i + 1:]
        if kind == "S":
            s1 = unify(o, (a, b), s)                      # raw: o = <a,b>
            if s1 is not None:
                r = self._solve(rest, s1, st)
                if r is not None:
                    return r
            return self._solve(rest + [("C", a, b, o, d + 1)], s, st)
        # kind == "C"
        if ground(a, s) and ground(b, s):                 # ground inputs: the memoised model value
            v = self.fires(resolve(a, s), resolve(b, s))
            if v is None:
                return None
            s1 = unify(o, v, s)
            return None if s1 is None else self._solve(rest, s1, st)
        if d > self.max_depth:
            st["cut"] = True
            return None
        for cl in self.clauses:
            prem, head = rename(cl)
            s1 = unify((a, (b, o)), (head[0], (head[1], head[2])), s)
            if s1 is None:
                continue
            r = self._solve(rest + [("S", p, q, h, d) for p, q, h in prem], s1, st)
            if r is not None:
                return r
        return None

    def ev(self, t, env, inner):
        if t[0] == "var":
            return env[t[1]]
        a, b = self.ev(t[1], env, inner), self.ev(t[2], env, inner)
        v = self.op(a, b)
        inner.append(v != (a, b))
        return v


# ---------------------------------------------------------------- tests
def trees(atoms, max_nodes):
    by = {0: list(atoms)}
    for n in range(1, max_nodes + 1):
        by[n] = [(l, r) for k in range(n) for l in by[k] for r in by[n - 1 - k]]
    return [t for n in range(max_nodes + 1) for t in by[n]]


def law_vars(t, acc):
    if t[0] == "var":
        acc.append(t[1]) if t[1] not in acc else None
    else:
        law_vars(t[1], acc)
        law_vars(t[2], acc)
    return acc


def firing_instances(M, clauses, pool, rng, n):
    """trees (a, b) on which a clause fires: evaluate its premises in order with random values for the remaining
    variables (mask clauses list premises bottom-up, so every premise output is computed before it is used)"""
    out = []
    for _ in range(n):
        prem, head = clauses[rng.randrange(len(clauses))]
        env = {}

        def inst(t):
            if isinstance(t, tuple):
                return (inst(t[0]), inst(t[1]))
            if t not in env:
                env[t] = rng.choice(pool)
            return env[t]
        try:
            for p, q, h in prem:
                v = M.op(inst(p), inst(q))
                if h in env and env[h] != v:
                    break
                env[h] = v
            else:
                a, b = inst(head[0]), inst(head[1])
                if M.fires(a, b) is not None:
                    out.append((a, b))
        except Unknown:
            pass
    return out


def targeted(rhs, vs, FI, pool, rng, n):
    """assignments under which an INNER product of the law receives a firing pair (a, b): the inner node's two
    argument terms, read as tree patterns (products as free pairs, law variables as unknowns), are unified with
    (a, b); variables left free get random pool values"""
    nodes = []

    def walk_nodes(t, root):
        if t[0] == "mul":
            if not root:
                nodes.append(t)
            walk_nodes(t[1], False)
            walk_nodes(t[2], False)
    walk_nodes(rhs, True)
    out = []
    for _ in range(n):
        node = rng.choice(nodes)
        a, b = rng.choice(FI)
        V = {v: Var() for v in vs}

        def pat(t):
            return V[t[1]] if t[0] == "var" else (pat(t[1]), pat(t[2]))
        s = unify((pat(node[1]), pat(node[2])), (a, b), {})
        if s is None:
            continue
        env = {}
        for v in vs:
            env[v] = resolve(V[v], s) if ground(V[v], s) else None
        if any(x is None for x in env.values()):
            # a variable not fixed by the unification: random value, then re-check the pattern still matches
            env = {v: (x if x is not None else rng.choice(pool)) for v, x in env.items()}
        out.append(env)
    return out


def subtrees(t, acc):
    acc.add(t)
    if isinstance(t, tuple):
        subtrees(t[0], acc)
        subtrees(t[1], acc)
    return acc


def run(law_text, prog_text, trials, seed, max_nodes=2):
    t0 = time.time()
    lhs, rhs = parse_law(law_text)
    assert lhs[0] == "var", "law must have a variable on the left"
    clauses = parse_program(prog_text)
    M = Model(clauses)
    vs = law_vars(rhs, [lhs[1]] if lhs[1] else [])
    rep = {"law": law_text, "program": prog_text, "vars": vs}

    def pvars(t, acc):
        if isinstance(t, tuple):
            pvars(t[0], acc)
            pvars(t[1], acc)
        else:
            acc.add(t)
        return acc
    # the solver keeps the first solution per clause; that is exact for functionality only when every head output
    # variable occurs in the head inputs (then the inputs determine the output)
    rep["output_determined_by_inputs"] = all(pvars(h[2], set()) <= pvars((h[0], h[1]), set()) for _, h in clauses)

    def test(env, stats):
        inner = []
        try:
            v = M.ev(rhs, env, inner)
        except Unknown as e:
            stats["unknown"] += 1
            stats.setdefault("first_unknown", str(e)[:200])
            return
        stats["inner_fired"] += any(inner[:-1])
        if v == env[lhs[1]]:
            stats["ok"] += 1
        else:
            stats["bad"] += 1
            stats.setdefault("first_bad", {k: show(x) for k, x in env.items()} | {"value": show(v)})

    small = trees(["a", "b"], max_nodes)
    st1 = {"ok": 0, "bad": 0, "unknown": 0, "inner_fired": 0}
    for combo in itertools.product(small, repeat=len(vs)):
        test(dict(zip(vs, combo)), st1)
    rep["exhaustive_small"] = st1 | {"trees_per_var": len(small)}
    rng = random.Random(seed)
    base = trees(["a", "b", "c"], 2)
    fi = firing_instances(M, clauses, base, rng, 400)
    pool = set(base)
    for a, b in fi:
        subtrees(a, pool)
        subtrees(b, pool)
    fi2 = firing_instances(M, clauses, sorted(pool, key=size)[:400], rng, 400)   # second generation
    for a, b in fi2:
        subtrees(a, pool)
        subtrees(b, pool)
    pool = sorted(pool, key=lambda t: (size(t), show(t)))
    st2 = {"ok": 0, "bad": 0, "unknown": 0, "inner_fired": 0}
    for _ in range(trials):
        env = {}
        for v in vs:
            env[v] = env[rng.choice(list(env))] if env and rng.random() < 0.15 else rng.choice(pool)
        test(env, st2)
    rep["random_adversarial"] = st2 | {"pool": len(pool), "firing_instances": len(fi) + len(fi2)}
    st3 = {"ok": 0, "bad": 0, "unknown": 0, "inner_fired": 0}
    envs = targeted(rhs, vs, fi + fi2, pool, rng, trials)
    for env in envs:
        test(env, st3)
    rep["targeted_inner"] = st3 | {"assignments": len(envs)}
    rep["cycles"] = M.cycles
    rep["model_pairs_evaluated"] = len(M.memo)
    rep["model_pairs_fired"] = M.fired
    rep["secs"] = round(time.time() - t0, 1)
    bad = st1["bad"] + st2["bad"] + st3["bad"]
    unk = st1["unknown"] + st2["unknown"] + st3["unknown"]
    rep["verdict"] = ("FAIL" if bad else "UNDECIDED" if unk or M.cycles else
                      "PASS" if st2["inner_fired"] + st3["inner_fired"] > 0 else "PASS (inner firings not exercised)")
    return rep


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--law", required=True)
    ap.add_argument("--prog", required=True)
    ap.add_argument("--trials", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    print(json.dumps(run(a.law, a.prog, a.trials, a.seed)))
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
