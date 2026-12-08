"""Role D1 of the swarm of 2026-11-20: a much faster symbolic clause arm.

General machinery, developed and tuned on NON-target laws only (A1).  Nothing here is specific to a law.

Mathematics (details and proofs in research/swarm_20261120/D1.md):
  Carrier: finite binary trees over atoms; a program is a set of clauses S(p,q,h) & ... => C(L,R,O); C is the least
  relation closed under the clauses, with S(a,b,o) <=> o = <a,b> or C(a,b,o); a.b = o if C(a,b,o), else <a,b>
  (semantics of protected.phase6.clause6).
  1. EXACT THREE-VALUED EVALUATION.  op(a, b) on concrete (hash-consed) trees returns a definite tree or UNKNOWN.
     A definite fire is a real derivation (every premise satisfied raw or by a definite sub-product); a definite
     no-fire is an exhaustive search in which every premise's candidate set {<p,q>} u {p.q} was known.  UNKNOWN is
     returned on cycles (the least fixed point is not decided by recursion), at the depth bound, and when a premise's
     inputs are not determined by the head (its exceptional witnesses are not enumerated).
     LEMMA.  If the program is functional, every definite answer equals the model's product.  (Induction on the
     recursion: positive answers are derivations, unique by functionality; negative answers used only definite
     sub-answers, each exact by induction.)
  2. SOUND FAST REJECTION.  If on some assignment every product of the law's evaluation is definite and the value is
     not x, then the program is either not functional or not a model of the law.  clause6.check_law accepts only
     functional programs whose model satisfies the law, so it cannot accept: skipping the program loses nothing.
     The rejector never accepts anything; acceptance is always clause6.check_law with max_branches 20000.
  3. CPU-TIME SLICES.  clause6.check_law (max_branches 20000, unchanged) runs inside a CPU-time slice; a watchdog
     thread interrupts it when the slice is used up (check_law keeps no state between calls, so an interrupted call
     has no effect).  A finished call is exactly the current arm's verdict; unfinished masks are re-checked at the
     next level with a slice `growth` times larger (geometric restarts), so cheap masks are decided first and an
     expensive failing mask no longer blocks the cheap valid ones.  Only the order and the work change.
  4. MASK ORDER.  Masks are tried in the order of a score fitted on non-held-out development laws (held-out rule:
     first hex digit of sha256(str(class_key)) in 0-3).

Drop-in use:  from p8.fastmask import solve_fast;  rec = solve_fast(law_text, progs, cap)   (record format of
p8.clausebox.solve; frozen weights runs8/swarm/D1/order_weights_v1.json; settings={'prune_rule': True} adds the
unsound rule pruning used in the target runs).

Commands (from lab/, PYTHONPATH = compat;lab):
  python -m p8.fastmask devset                         -> runs8/swarm/D1/devset.json (non-target development laws)
  python -m p8.fastmask census --n N --cap S --tag T --strata AB [--ops 8] [--mask-slice 10]
                                                       -> census_T.jsonl (check_law on every mask: ground truth)
  python -m p8.fastmask fit --tag c1 --rej --cap 30 --write   -> order_weights.json (non-held-out laws only)
  python -m p8.fastmask selftest --tag s1                -> selftest_s1.json (evaluator vs p8.clausever)
  python -m p8.fastmask bench --laws A6,B6,F6x8 --arms base:30,fast:30,fastrule:30 --tag b1 --weights W
                                                       -> bench_b1.jsonl (held-out development laws, both arms)
  python -m p8.fastmask targets --tag t1 --cap 10 --rule --weights W --budget-tags t1,t1a,t2 [--after t1] [--anchor]
                                                       -> targets_t1.jsonl, targets_t1_prov.json (frozen settings)
  python -m p8.fastmask report                         -> report_tables.txt (every table from the stored files)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from itertools import combinations
from pathlib import Path

from protected.phase5.terms5 import class_key, dual, parse_law, show_law
from protected.phase5.rewrite5 import unify, subst
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K

OUT = K.LAB / "runs8" / "swarm" / "D1"
MB = 20000                      # the current arm's branch limit (p8.clausebox.MB)
UNK = -2                        # three-valued product: UNKNOWN
# the recursion limit is NOT changed: clause6.check_law reports RecursionError as a failure, so the limit is part of
# the current arm's verdicts (the evaluator here recurses at most 2 * maxdepth frames)


def cpu() -> float:
    return time.process_time()


# ================================================================== development sets (non-target only)
def held_out(law_text: str) -> bool:
    """The swarm's held-out rule."""
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def excluded_keys() -> set:
    """Classes never used for development: the firewall (frozen open list, listed order-five laws, ladder units) and
    every ALPS class whose status is OPEN (the O targets), AUSTIN_PROVEN, NO_FINITE_MODEL or SATISFIABLE_ONLY.
    Allowed: laws ALPS does not list, and ALPS TRIVIAL (sanity) and HAS_FINITE_MODEL (controls) laws."""
    bad = set(K.firewall_keys())
    rows = json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    for r in rows:
        if r["status"] not in ("TRIVIAL", "HAS_FINITE_MODEL"):
            bad.add(K.key(parse_law(r["law"])))
    return bad


def build_devset() -> dict:
    """Strata: A = laws of the certified clause rows (runs8/clause/rows_clause.json: non-open laws with a certified
    program); B = phase-5 development pools, status HARD (train, search, reserve); F = ALPS HAS_FINITE_MODEL laws;
    T = ALPS TRIVIAL laws (sanity: no clause model may ever be accepted).  Excluded classes removed, one law per class,
    fixed pseudo-random order inside each stratum."""
    bad = excluded_keys()
    rows = json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    alps = {}
    for r in rows:
        alps.setdefault(K.key(parse_law(r["law"])), r["status"])
    seen, strata = set(), {"A": [], "B": [], "F": [], "T": []}

    def add(s, text):
        L = parse_law(text)
        k = K.key(L)
        if k in bad or k in seen or not D.x_ok(L):
            return
        seen.add(k)
        strata[s].append(show_law(L))
    for r in json.loads((K.LAB / "runs8" / "clause" / "rows_clause.json").read_text()):
        add("A", r["law"])
    for sp in ("train", "search", "reserve"):
        for _, t in K.dev_laws(sp, ("HARD",)):
            add("B", t)
    for r in rows:
        if r["status"] == "HAS_FINITE_MODEL":
            add("F", r["law"])
    for r in rows:
        if r["status"] == "TRIVIAL":
            add("T", r["law"])
    for s in strata:
        strata[s].sort(key=lambda t: hashlib.sha256(("d1|" + str(class_key(parse_law(t)))).encode()).hexdigest())
    return {"written": K.now(), "excluded_classes": len(bad), "strata": strata,
            "counts": {s: len(v) for s, v in strata.items()},
            "held_out": {s: sum(held_out(t) for t in v) for s, v in strata.items()}}


def devset() -> dict:
    p = OUT / "devset.json"
    if not p.exists():
        OUT.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(build_devset()))
    return json.loads(p.read_text())


# ================================================================== masks
def n_inner(law) -> int:
    return len(C.internal_nodes(law[1])) - 1


def mask_bits(mask, n) -> str:
    return "".join("1" if i in mask else "0" for i in range(n))


def bits_mask(bits: str) -> set:
    return {i for i, b in enumerate(bits) if b == "1"}


def orient(law, o: str):
    return law if o in ("L", "law") else dual(law)


def baseline_order(law):
    """The current arm's mask order (p8.variants.greedy): law orientation, masks by size then lexicographic; then
    the dual orientation."""
    out = []
    for o in ("L", "D"):
        L = orient(law, o)
        if not D.x_ok(L):
            continue
        n = n_inner(L)
        for size in range(n + 1):
            for m in combinations(range(n), size):
                out.append((o, mask_bits(set(m), n)))
    return out


def mask_program(law, o, bits):
    L = orient(law, o)
    return L, [C.mask_clause(L, bits_mask(bits))]


# ================================================================== hash-consed trees
class Forest:
    """Trees as integer ids: atoms are 0..natoms-1 (L = R = -1); a pair is created once (hash-consing), so equality
    of trees is equality of ids."""
    __slots__ = ("L", "R", "P", "natoms")

    def __init__(self, natoms: int = 64):
        self.L = [-1] * natoms
        self.R = [-1] * natoms
        self.P = {}
        self.natoms = natoms

    def mk(self, a: int, b: int) -> int:
        k = (a << 32) | b
        i = self.P.get(k)
        if i is None:
            i = len(self.L)
            self.L.append(a)
            self.R.append(b)
            self.P[k] = i
        return i

    def term(self, t, atom) -> int:
        """t: a term (ints are variables mapped to atoms by atom(v); 2-tuples are pairs)."""
        if isinstance(t, int):
            return atom(t)
        return self.mk(self.term(t[0], atom), self.term(t[1], atom))

    def show(self, i: int) -> str:
        if self.L[i] < 0:
            return "abcdefghijklmnopqrstuvwxyz"[i] if i < 26 else f"a{i}"
        return f"<{self.show(self.L[i])},{self.show(self.R[i])}>"

    def nodes(self, i: int) -> int:
        return 1 if self.L[i] < 0 else 1 + self.nodes(self.L[i]) + self.nodes(self.R[i])


# ================================================================== program compiler
def _vars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


class _Ctx:
    def __init__(self):
        self.k = 0

    def tmp(self) -> str:
        self.k += 1
        return f"t{self.k}"


def _match(pat, expr: str, bound: set, ctx: _Ctx) -> list:
    """Conditions (to be joined with 'and') that match pattern pat against the tree id expr, binding the pattern's
    unbound variables (walrus) and comparing bound ones.  Updates bound (static analysis)."""
    if isinstance(pat, int):
        n = f"v{pat}"
        if pat in bound:
            return [f"{n} == {expr}"]
        bound.add(pat)
        return [f"({n} := {expr}) >= 0"]
    t = ctx.tmp()
    out = [f"L[({t} := {expr})] >= 0"]
    out += _match(pat[0], f"L[{t}]", bound, ctx)
    out += _match(pat[1], f"R[{t}]", bound, ctx)
    return out


def _build(pat) -> str:
    if isinstance(pat, int):
        return f"v{pat}"
    return f"mk({_build(pat[0])}, {_build(pat[1])})"


def _schedule(clause, bound: set):
    """Static order of the premises: FORWARD when its inputs are bound (candidates <p,q> and p.q are computable),
    BACKWARD when only its output is bound (raw case matched; exceptional witnesses not enumerated: incomplete),
    STUCK when neither."""
    bound = set(bound)
    rem = list(range(len(clause.prem)))
    sched = []
    while rem:
        pick = None
        for i in rem:
            p, q, h = clause.prem[i]
            if _vars(p) | _vars(q) <= bound:
                pick = ("F", i)
                break
        if pick is None:
            for i in rem:
                p, q, h = clause.prem[i]
                if _vars(h) <= bound:
                    pick = ("B", i)
                    break
        if pick is None:
            sched.append(("S", None))
            return sched
        sched.append(pick)
        rem.remove(pick[1])
        p, q, h = clause.prem[pick[1]]
        bound |= _vars(p) | _vars(q) | _vars(h)
    return sched


def _can_fire(p, q, h, clauses) -> bool:
    """Static test: can S(p, q, h) hold EXCEPTIONALLY, i.e. can (p, q, h) be an instance of some clause head
    (L, R, O)?  Necessary condition: (p, q, h) unifies with a renamed copy of the head.  False means only the raw
    case <p, q> = h is possible (sound: an exceptional instance would be a common instance)."""
    allv = _vars((p, (q, h)))
    k = max(allv) + 1 if allv else 0
    for c in clauses:
        cv = c.all_vars()
        k2 = k + (max(cv) + 1 if cv else 0)
        hd = tuple(_shift(u, k2) for u in c.head)
        if unify((p, (q, h)), (hd[0], (hd[1], hd[2]))) is not None:
            return True
    return False


_PRIV = 50_000_000      # private namespace for unification variables in generated conditions


def _exc_cond(p, q, h, bound: set, clauses, ctx: _Ctx):
    """Runtime necessary condition for S(p, q, h) to hold EXCEPTIONALLY when the variables in bound carry concrete
    values: some clause head (L, R, O) has an instance equal to the premise's instance.  With mu = mgu of (p, q, h)
    and the renamed head, every solution is an instance of mu, so the bound variables' values must match the
    patterns mu(v) simultaneously.  Returns a Python condition, or None if no head unifies at all."""
    allv = _vars((p, (q, h)))
    k = max(allv) + 1 if allv else 0
    conds = []
    for c in clauses:
        cv = c.all_vars()
        k2 = k + (max(cv) + 1 if cv else 0)
        hd = tuple(_shift(u, k2) for u in c.head)
        mu = unify((p, (q, h)), (hd[0], (hd[1], hd[2])))
        if mu is None:
            continue

        def ren(t):
            if isinstance(t, int):
                return t if t in bound else t + _PRIV
            return (ren(t[0]), ren(t[1]))
        b2 = set(bound)
        parts = []
        for v in sorted(allv & bound):
            parts += _match(ren(subst(v, mu)), f"v{v}", b2, ctx)
        conds.append("(" + " and ".join(parts) + ")" if parts else "True")
    if not conds:
        return None
    return " or ".join(conds)


def _gen_clause(ci: int, clause, lines: list, clauses=None):
    clauses = clauses if clauses is not None else [clause]
    ctx = _Ctx()
    Lp, Rp, Op = clause.head
    lines.append(f"    def _c{ci}(a, b):")
    lines.append("        inc = False")
    bound: set = set()
    conds = _match(Lp, "a", bound, ctx) + _match(Rp, "b", bound, ctx)
    lines.append(f"        if not ({' and '.join(conds)}):")
    lines.append("            return None")
    sched = _schedule(clause, bound)

    def emit(step, ind, bound):
        sp = " " * ind
        if step == len(sched):
            if _vars(Op) <= bound:
                lines.append(f"{sp}return {_build(Op)}")
            else:
                lines.append(f"{sp}inc = True")
            return
        kind, i = sched[step]
        if kind == "S":
            lines.append(f"{sp}inc = True")
            return
        p, q, h = clause.prem[i]
        if kind == "F":
            lines.append(f"{sp}P{i} = {_build(p)}")
            lines.append(f"{sp}Q{i} = {_build(q)}")
            if isinstance(h, int) and h in bound:
                lines.append(f"{sp}if L[v{h}] == P{i} and R[v{h}] == Q{i}:")
                lines.append(f"{sp}    ok{i} = True")
                lines.append(f"{sp}else:")
                lines.append(f"{sp}    e{i} = op(P{i}, Q{i})")
                lines.append(f"{sp}    if e{i} == -2:")
                lines.append(f"{sp}        inc = True")
                lines.append(f"{sp}        ok{i} = False")
                lines.append(f"{sp}    else:")
                lines.append(f"{sp}        ok{i} = e{i} == v{h}")
                lines.append(f"{sp}if ok{i}:")
                emit(step + 1, ind + 4, bound)
                return
            lines.append(f"{sp}r{i} = mk(P{i}, Q{i})")
            lines.append(f"{sp}for k{i} in (0, 1):")
            lines.append(f"{sp}    if k{i} == 0:")
            lines.append(f"{sp}        c{i} = r{i}")
            lines.append(f"{sp}    else:")
            lines.append(f"{sp}        c{i} = op(P{i}, Q{i})")
            lines.append(f"{sp}        if c{i} == -2:")
            lines.append(f"{sp}            inc = True")
            lines.append(f"{sp}            break")
            lines.append(f"{sp}        if c{i} == r{i}:")
            lines.append(f"{sp}            break")
            b2 = set(bound)
            cs = _match(h, f"c{i}", b2, ctx)
            lines.append(f"{sp}    if {' and '.join(cs)}:")
            emit(step + 1, ind + 8, b2)
            return
        # BACKWARD: output bound, inputs not: only the raw case is enumerated; the exceptional case is left open
        # (incomplete) unless no clause head can produce this instance of (p, q, h)
        ec = _exc_cond(p, q, h, bound, clauses, ctx)
        if ec == "True":
            lines.append(f"{sp}inc = True")
        elif ec is not None:
            lines.append(f"{sp}if {ec}:")
            lines.append(f"{sp}    inc = True")
        lines.append(f"{sp}hb{i} = {_build(h)}")
        b2 = set(bound)
        cs = [f"L[hb{i}] >= 0"] + _match(p, f"L[hb{i}]", b2, ctx) + _match(q, f"R[hb{i}]", b2, ctx)
        lines.append(f"{sp}if {' and '.join(cs)}:")
        emit(step + 1, ind + 4, b2)

    emit(0, 8, bound)
    lines.append("        return -2 if inc else None")


def _gen_cands(clauses, lines: list):
    """cands(a, b): a list containing every possible value of a.b (the free pair, and the head-determined output of
    each clause whose head matches), or None when a matching clause's output is not determined by its head inputs.
    Sound over-approximation used when op(a, b) is UNKNOWN (by functionality a.b is one of these)."""
    lines.append("    def cands(a, b):")
    lines.append("        out = [mk(a, b)]")
    for c in clauses:
        ctx = _Ctx()
        Lp, Rp, Op = c.head
        bound: set = set()
        conds = _match(Lp, "a", bound, ctx) + _match(Rp, "b", bound, ctx)
        lines.append(f"        if {' and '.join(conds)}:")
        if _vars(Op) <= bound:
            lines.append(f"            o = {_build(Op)}")
            lines.append("            if o not in out:")
            lines.append("                out.append(o)")
        else:
            lines.append("            return None")
    lines.append("        return out")


def gen_source(clauses) -> str:
    lines = ["def _make(L, R, mk, memo, busy, st, MAXD, MAXSTEPS, Budget):"]
    for ci, c in enumerate(clauses):
        _gen_clause(ci, c, lines, clauses)
    _gen_cands(clauses, lines)
    lines += [
        "    def op(a, b):",
        "        k = (a << 32) | b",
        "        r = memo.get(k)",
        "        if r is not None:",
        "            return r",
        "        if k in busy:",
        "            st[0] += 1",
        "            return -2",
        "        if len(busy) >= MAXD:",
        "            st[1] += 1",
        "            return -2",
        "        st[2] += 1",
        "        if st[2] > MAXSTEPS:",
        "            raise Budget()",
        "        c0 = st[0] + st[1]",
        "        busy.add(k)",
        "        inc = False",
        "        res = None",
    ]
    for ci in range(len(clauses)):
        ind = "        " + "    " * 0
        lines += [
            f"{ind}if res is None:",
            f"{ind}    o = _c{ci}(a, b)",
            f"{ind}    if o is not None:",
            f"{ind}        if o == -2:",
            f"{ind}            inc = True",
            f"{ind}        else:",
            f"{ind}            res = o",
        ]
    lines += [
        "        busy.discard(k)",
        "        if res is None:",
        "            if inc:",
        "                if st[0] + st[1] == c0:",
        "                    memo[k] = -2",
        "                return -2",
        "            res = mk(a, b)",
        "        memo[k] = res",
        "        return res",
        "    return op, cands",
    ]
    return "\n".join(lines) + "\n"


class Budget(Exception):
    pass


_SRC_CACHE: dict = {}


class Model:
    """The clause model of a program, compiled into a specialised evaluator over a Forest.
    st = [cycles, depth cuts, steps]."""

    def __init__(self, forest: Forest, clauses, maxdepth: int = 40, maxsteps: int = 4000):
        self.F = forest
        self.memo: dict = {}
        self.busy: set = set()
        self.st = [0, 0, 0]
        src = gen_source(clauses)
        code = _SRC_CACHE.get(src)
        if code is None:
            code = compile(src, "<fastmask>", "exec")
            if len(_SRC_CACHE) < 4096:
                _SRC_CACHE[src] = code
        ns: dict = {}
        exec(code, ns)
        self.op, self.cands = ns["_make"](forest.L, forest.R, forest.mk, self.memo, self.busy, self.st, maxdepth,
                                          maxsteps, Budget)

    def reset_budget(self):
        self.busy.clear()
        self.st[2] = 0


# ================================================================== the law, evaluated in a model
class LawEval:
    """x = t compiled into straight-line code over op; returns the list of inner-node values (post-order; the last
    is the root) or None when some product is UNKNOWN."""

    def __init__(self, law):
        self.law = law
        self.x, self.t = law
        self.nodes = C.internal_nodes(self.t)
        self.nv = D.nvars(law)
        idx = {}
        lines = ["def ev(op, env):"]
        for j, u in enumerate(self.nodes):
            idx[id(u)] = j

            def ref(w):
                return f"env[{w}]" if isinstance(w, int) else f"n{idx[id(w)]}"
            lines.append(f"    n{j} = op({ref(u[0])}, {ref(u[1])})")
            lines.append(f"    if n{j} == -2:")
            lines.append("        return None")
        lines.append(f"    return [{', '.join(f'n{j}' for j in range(len(self.nodes)))}]")
        ns: dict = {}
        exec(compile("\n".join(lines) + "\n", "<law>", "exec"), ns)
        self.ev = ns["ev"]
        self.refs = [tuple((0, w) if isinstance(w, int) else (1, idx[id(w)]) for w in u) for u in self.nodes]

    def _branch(self, M, env, j, vals, budget):
        """every possible root value when UNKNOWN products are replaced by their candidate sets (M.cands)"""
        if j == len(self.nodes):
            return [vals[-1]]
        (k0, i0), (k1, i1) = self.refs[j]
        a = env[i0] if k0 == 0 else vals[i0]
        b = env[i1] if k1 == 0 else vals[i1]
        v = M.op(a, b)
        if v != UNK:
            cs = (v,)
        else:
            cs = M.cands(a, b)
            if cs is None:
                return None
        out = []
        for c in cs:
            budget[0] -= 1
            if budget[0] < 0:
                return None
            vals.append(c)
            r = self._branch(M, env, j + 1, vals, budget)
            vals.pop()
            if r is None:
                return None
            out.extend(r)
        return out

    def test(self, M: Model, env: list, branch_budget: int = 64):
        """'ok' (law holds here), 'cex' (definite counterexample), 'unk' (some product undecided or budget).
        A counterexample through UNKNOWN products requires the law to fail on EVERY candidate branch."""
        M.reset_budget()
        try:
            vals = self.ev(M.op, env)
            if vals is not None:
                return "ok" if vals[-1] == env[self.x] else "cex"
            roots = self._branch(M, env, 0, [], [branch_budget])
        except (Budget, RecursionError):
            M.busy.clear()
            return "unk"
        if roots is None:
            return "unk"
        xv = env[self.x]
        if all(r != xv for r in roots):
            return "cex"
        if all(r == xv for r in roots):
            return "ok"
        return "unk"


# ================================================================== adversarial assignments
def _shift(t, k):
    return t + k if isinstance(t, int) else (_shift(t[0], k), _shift(t[1], k))


def _unify_more(sigma: dict, a, b):
    """extend the idempotent substitution sigma by the mgu of sigma(a) and sigma(b), or None"""
    mu = unify(subst(a, sigma), subst(b, sigma))
    if mu is None:
        return None
    out = {v: subst(t, mu) for v, t in sigma.items()}
    for v, t in mu.items():
        if v not in out:
            out[v] = t
    return out


def _instances(L, sigma: dict, tag):
    """two ground instances of the law variables under sigma: remaining variables to distinct atoms, and all to one
    atom"""
    nv = D.nvars(L)
    terms = [subst(v, sigma) for v in range(nv)]
    rest = sorted(set().union(*[_vars(t) for t in terms]))
    distinct = {v: i % 60 for i, v in enumerate(rest)}
    return [(tag, terms, distinct), (tag + "1", terms, {v: 0 for v in rest})]


def free_firings(L, kmax: int = 2, limit: int = 400):
    """MASK-INDEPENDENT assignments.  With every premise raw, a mask clause of x = t is the instance
    C(t0, t1, x) of the law's own free pattern, so in EVERY mask model a product fires on any instance of (t0, t1).
    Symbolic evaluation of t in which up to kmax inner nodes fire this way (their inputs unified with a renamed copy
    of (t0, t1), their value the copy's x); each surviving branch gives the most general assignment realising it."""
    x, t = L
    nodes = C.internal_nodes(t)
    nv = D.nvars(L)
    idx = {id(u): j for j, u in enumerate(nodes)}
    out = []
    base = [nv + 100]

    def val(w, vals):
        return w if isinstance(w, int) else vals[idx[id(w)]]

    def dfs(j, vals, sigma, fires):
        if len(out) >= limit:
            return
        if j == len(nodes) - 1:
            if fires:
                out.extend(_instances(L, sigma, f"ff{fires}"))
            return
        u = nodes[j]
        A, B = val(u[0], vals), val(u[1], vals)
        vals[j] = (A, B)
        dfs(j + 1, vals, sigma, fires)
        if fires < kmax:
            k = base[0]
            base[0] += nv + 1
            s2 = _unify_more(sigma, (A, B), (_shift(t[0], k), _shift(t[1], k)))
            if s2 is not None:
                vals[j] = x + k
                dfs(j + 1, vals, s2, fires + 1)
        vals[j] = None
    dfs(0, [None] * len(nodes), {}, 0)
    return out


def head_firings(L, clause, limit: int = 200):
    """MASK-SPECIFIC assignments: one inner node's inputs unified with the clause head (L, R) (premise outputs free),
    then each premise made raw (h = <p, q>) where that unifies, in post-order."""
    x, t = L
    nodes = C.internal_nodes(t)
    nv = D.nvars(L)
    idx = {id(u): j for j, u in enumerate(nodes)}
    allv = clause.all_vars()
    k = max(allv | {nv}) + 200
    Lp, Rp, Op = (_shift(u, k) for u in clause.head)
    prem = [tuple(_shift(u, k) for u in p) for p in clause.prem]
    free = [(u[0], u[1]) for u in nodes]

    def sym(w):
        return w if isinstance(w, int) else (sym(w[0]), sym(w[1]))
    out = []
    for j, u in enumerate(nodes[:-1]):
        s = _unify_more({}, (sym(u[0]), sym(u[1])), (Lp, Rp))
        if s is None:
            continue
        for p, q, h in prem:
            s2 = _unify_more(s, h, (p, q))
            if s2 is not None:
                s = s2
        out.extend(_instances(L, s, "hf"))
        if len(out) >= limit:
            break
    return out


def random_pool(L, rng, n: int, F: Forest):
    """random small trees over three atoms (a weak control generator)"""
    nv = D.nvars(L)
    return [("rnd", [C._rand_tree(rng, rng.randint(0, 3), [0, 1, 2]) for _ in range(nv)], {0: 0, 1: 1, 2: 2})
            for _ in range(n)]


class Rejector:
    """Sound fast rejection of clause programs for one oriented law (see the module docstring)."""

    def __init__(self, L, kmax: int = 2):
        self.L = L
        self.E = LawEval(L)
        self.F = Forest()
        self.free = free_firings(L, kmax)
        self.free_envs = [self._env(a) for a in self.free]
        self.stats = {"ok": 0, "cex": 0, "unk": 0}

    def _env(self, a):
        tag, terms, atoms = a
        return tag, [self.F.term(tm, lambda v: atoms.get(v, 0)) for tm in terms]

    def reject(self, prog, stages=("ff", "hf"), budget: float = 0.08):
        """(True, stage, witness) if a definite counterexample is found, else (False, None, None).  Stops after
        budget CPU seconds (an optimisation only: stopping early never rejects)."""
        t0 = cpu()
        if len(self.F.L) > 2_000_000:          # keep memory bounded on long runs
            self.F = Forest()
            self.free_envs = [self._env(a) for a in self.free]
        M = Model(self.F, prog)
        if "ff" in stages:
            for tag, env in self.free_envs:
                r = self.E.test(M, env)
                self.stats[r] += 1
                if r == "cex":
                    return True, tag, [self.F.show(e) for e in env]
                if cpu() - t0 > budget:
                    return False, None, None
        if "hf" in stages and len(prog) == 1:
            for a in head_firings(self.L, prog[0]):
                tag, env = self._env(a)
                r = self.E.test(M, env)
                self.stats[r] += 1
                if r == "cex":
                    return True, tag, [self.F.show(e) for e in env]
                if cpu() - t0 > budget:
                    return False, None, None
        return False, None, None


# ================================================================== mask features and order
class LawInfo:
    """Per oriented law: inner nodes, which non-root nodes admit a FREE FIRING (their inputs unify with a renamed
    copy of the root's inputs (t0, t1): then, in every mask model, an assignment exists under which that node's
    product fires with all premises raw), and each law variable's leaf positions."""

    def __init__(self, L):
        self.L = L
        x, t = L
        self.nodes = C.internal_nodes(t)
        self.n = len(self.nodes) - 1
        nv = D.nvars(L)
        k = nv + 100
        t0r, t1r = _shift(t[0], k), _shift(t[1], k)
        self.ovl = [unify((u[0], u[1]), (t0r, t1r)) is not None for u in self.nodes[:-1]]
        # ancestors (non-root) of each variable occurrence: x in head inputs iff some occurrence has no active ancestor
        self.occ = {}

        def walk(u, anc):
            if isinstance(u, int):
                self.occ.setdefault(u, []).append(anc)
                return
            j = self.idx[id(u)]
            a2 = anc if j == self.n else anc | {j}
            walk(u[0], a2)
            walk(u[1], a2)
        self.idx = {id(u): j for j, u in enumerate(self.nodes)}
        walk(t, frozenset())
        self.x = x
        self.nv = nv
        # depth of each non-root node (root children have depth 1)
        self.depth = [0] * (self.n + 1)

        def dwalk(u, d):
            if isinstance(u, int):
                return
            self.depth[self.idx[id(u)]] = d
            dwalk(u[0], d + 1)
            dwalk(u[1], d + 1)
        dwalk(t, 0)

    def in_head(self, v, mask) -> bool:
        return any(not (anc & mask) for anc in self.occ.get(v, []))


FEATURES = ["bias", "x_head", "all_head", "size", "ovl_inactive", "ovl_active", "plain_active", "dual",
            "max_active_depth", "maximal_active"]


def mask_features(info: LawInfo, o: str, mask: set) -> list:
    n = max(1, info.n)
    ovl_in = sum(1 for j in range(info.n) if info.ovl[j] and j not in mask)
    ovl_ac = sum(1 for j in mask if info.ovl[j])
    plain = len(mask) - ovl_ac
    # maximal active nodes: active nodes without an active proper ancestor
    anc = {}
    for j in range(info.n):
        anc[j] = set()

    def aw(u, a):
        if isinstance(u, int):
            return
        j = info.idx[id(u)]
        if j < info.n:
            anc[j] = set(a)
            a = a | {j}
        aw(u[0], a)
        aw(u[1], a)
    aw(info.L[1], set())
    maximal = sum(1 for j in mask if not (anc[j] & mask))
    return [1.0,
            1.0 if info.in_head(info.x, mask) else 0.0,
            1.0 if all(info.in_head(v, mask) for v in range(info.nv)) else 0.0,
            len(mask) / n,
            ovl_in,
            ovl_ac,
            plain / n,
            1.0 if o == "D" else 0.0,
            max((info.depth[j] for j in mask), default=0) / 4.0,
            maximal / n]


def score(feats: list, w: dict) -> float:
    """log-odds of validity minus predicted log cost (both linear in the features)"""
    a = sum(f * w.get("valid", {}).get(k, 0.0) for k, f in zip(FEATURES, feats))
    b = sum(f * w.get("cost", {}).get(k, 0.0) for k, f in zip(FEATURES, feats))
    return a - w.get("cost_weight", 0.0) * b


def p_valid(feats: list, w: dict) -> float:
    import math
    if not w.get("valid"):
        return 1.0
    a = sum(f * w["valid"].get(k, 0.0) for k, f in zip(FEATURES, feats))
    return 1.0 / (1.0 + math.exp(-max(-50.0, min(50.0, a))))


def load_weights(path=None) -> dict:
    """default: the frozen weights of the target runs (order_weights_v1.json), else the latest fit"""
    if path:
        p = Path(path)
    else:
        p = OUT / "order_weights_v1.json"
        if not p.exists():
            p = OUT / "order_weights.json"
    return json.loads(p.read_text()) if p.exists() else {}


# ================================================================== CPU-time slices for clause6.check_law
class SliceTimeout(BaseException):
    """raised asynchronously in the checking thread when its CPU slice is used up (check_law catches only
    TooManyBranches and RecursionError, so this propagates; check_law keeps no state between calls)"""


def run_sliced(fn, slice_cpu: float):
    """fn() with a CPU-time slice (process CPU seconds).  Returns (finished, value).  A watchdog thread injects
    SliceTimeout into this thread (CPython PyThreadState_SetAsyncExc) when the slice is used up."""
    import ctypes
    import threading
    if slice_cpu == float("inf"):
        return True, fn()
    tid = threading.get_ident()
    t0 = cpu()
    done = threading.Event()

    def watch():
        while not done.wait(0.004):
            if cpu() - t0 > slice_cpu:
                if not done.is_set():
                    ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(tid), ctypes.py_object(SliceTimeout))
                return
    w = threading.Thread(target=watch, daemon=True)
    w.start()
    try:
        try:
            v = fn()
        finally:
            done.set()
            w.join()
            # clear an injection that raced with the end of fn (NULL clears the thread's pending async exception)
            ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(tid), None)
        return True, v
    except SliceTimeout:
        return False, None


def check_sliced(L, prog, slice_cpu: float, mb: int = MB):
    """clause6.check_law(L, prog, max_branches=mb) within a CPU slice: ('ok' | 'fail' | 'slice', reason, cpu s,
    FAIL snapshot).  A finished call is exactly the current arm's verdict."""
    t0 = cpu()
    try:
        fin, v = run_sliced(lambda: C.check_law(L, prog, max_branches=mb), slice_cpu)
    except RecursionError:
        fin, v = True, (False, "recursion")
    except SliceTimeout:              # delivered just after the call returned: treat as a finished-late call
        fin, v = False, None
    secs = cpu() - t0
    if not fin:
        return "slice", "", secs, None
    ok, why = v
    return ("ok" if ok else "fail"), str(why)[:80], secs, (None if ok else dict(C.FAIL))


# ================================================================== the scheduler (shared by live runs and simulation)
DEFAULTS = {"s0": 0.04, "growth": 4.0, "reject_level": 1, "lora_share": 0.5}


def schedule(items, check, reject, budget: float, clock, s0: float, growth: float, reject_level: int = 1,
             first=None):
    """Time-sliced checking in priority order.  Level 0 gives every item a slice of s0 CPU seconds; items whose check
    did not finish go to the next level with a slice growth times larger (geometric restarts).  From reject_level
    on, an item is first offered to the sound rejector.  first(item) -> None or (slice, reject_first): an item
    marked PROMISING gets that larger level-0 slice (no restart waste for the likely-valid masks) and, if
    reject_first, the rejector before its first check.  check(item, slice) -> 'ok' | 'fail' | 'slice';
    reject(item) -> bool.  Returns (accepted item or None, stats)."""
    stats = {"checks": 0, "slices": 0, "fails": 0, "rejected": 0, "levels": 0, "timeout": False}
    pending = list(items)
    sl = s0
    level = 0
    offered = set()
    big = {}
    if first is not None:
        for it in pending:
            f = first(it)
            if f is not None:
                big[id(it)] = f
    while pending:
        stats["levels"] = level + 1
        nxt = []
        for it in pending:
            rem = budget - clock()
            if rem <= 1e-3:
                stats["timeout"] = True
                return None, stats
            b = big.get(id(it))
            if reject is not None and id(it) not in offered and (level >= reject_level or (b is not None and b[1])):
                offered.add(id(it))
                if reject(it):
                    stats["rejected"] += 1
                    continue
                if budget - clock() <= 1e-3:
                    stats["timeout"] = True
                    return None, stats
            this = max(sl, b[0]) if b is not None else sl
            if b is not None and level > 0:
                this = max(sl, b[0] * growth ** level)
            st = check(it, min(this, budget - clock()))
            stats["checks"] += 1
            if st == "ok":
                return it, stats
            if st == "fail":
                stats["fails"] += 1
                continue
            stats["slices"] += 1
            nxt.append(it)
        pending = nxt
        level += 1
        sl *= growth
    return None, stats


# ================================================================== the fast arm: drop-in for p8.clausebox.solve
class _Item:
    __slots__ = ("kind", "o", "L", "prog", "text", "bits", "score", "fail", "pval")

    def __init__(self, kind, o, L, prog, text, bits=None, score=0.0):
        self.kind, self.o, self.L, self.prog, self.text, self.bits, self.score = kind, o, L, prog, text, bits, score
        self.fail = None
        self.pval = 1.0


def _oname(o):
    return {"L": "law", "D": "dual"}.get(o, o)


def solve_fast(law_text: str, progs: list, cap: float, weights: dict | None = None, settings: dict | None = None,
               log: list | None = None) -> dict:
    """Same contract and record format as p8.clausebox.solve: the LoRA's programs first (law and dual
    orientation, at most half the budget), then the symbolic arm (masks of both orientations, then greedy repairs)
    until cap CPU seconds.  Every acceptance is clause6.check_law(max_branches=20000) finishing with True.
    Extra record fields: cpu (CPU s), cpu_accept, mask ('L:bits' / 'D:bits'), pruned, sched, fast.
    Rule pruning (skip masks with an inactive free-firing node; NOT sound) is off unless
    settings={'prune_rule': True} (the target runs of 2026-11-20 used it)."""
    from p8 import variants as V
    w = weights if weights is not None else load_weights()
    st = dict(DEFAULTS)
    st.update(w.get("settings", {}))     # the fitted settings stored with the weights, then the caller's on top
    st.update(settings or {})            # (every measured run passed the full settings, so they are unaffected)
    t0 = cpu()
    w0 = time.time()

    def clock():
        return cpu() - t0
    law = parse_law(law_text)
    rec = {"law": law_text, "lora_programs": len(progs), "lora_parsed": 0, "lora_checked": 0}
    rejectors = {}

    def rejector(o, L):
        if o not in rejectors:
            rejectors[o] = Rejector(L)
        return rejectors[o]
    counters = {"calls": 0, "rej_cpu": 0.0, "check_cpu": 0.0}
    lora_seen = set()

    def check(it, sl):
        if it.kind == "lora" and id(it) not in lora_seen:   # as in p8.clausebox.solve: distinct LoRA (orientation,
            lora_seen.add(id(it))                          # program) pairs that reached the checker
            rec["lora_checked"] = len(lora_seen)
        s, why, secs, fail = check_sliced(it.L, it.prog, sl)
        counters["calls"] += 1
        counters["check_cpu"] += secs
        if s == "fail":
            it.fail = fail
        if log is not None:
            log.append([it.kind, it.o, it.bits or it.text[:60], s, round(sl, 4), round(secs, 4), why[:40]])
        return s

    def reject(it):
        t1 = cpu()
        try:
            hit, stage, wit = rejector(it.o, it.L).reject(it.prog)
        except Exception:                 # the rejector is an optimisation: any failure means "not rejected"
            hit = False
        counters["rej_cpu"] += cpu() - t1
        if log is not None and hit:
            log.append([it.kind, it.o, it.bits or it.text[:60], "rejected", 0, round(cpu() - t1, 4), ""])
        return hit

    def done(it, by):
        LL = it.L
        rec["cpu_accept"] = round(clock(), 3)          # CPU at acceptance (before the 200-trial semantic test)
        rec.update(accepted=True, by=by, orientation=_oname(it.o), program=V.text(LL, it.prog), clauses=len(it.prog),
                   concrete=list(C.semantic_test(LL, it.prog, trials=200)[:2]))
        if it.bits is not None:
            rec["mask"] = f"{it.o}:{it.bits}"
        return finish()

    def finish():
        rec["sym_calls"] = counters["calls"]
        rec.setdefault("accepted", False)
        rec["secs"] = round(time.time() - w0, 1)
        rec["cpu"] = round(clock(), 2)
        rec["fast"] = {k: round(v, 3) if isinstance(v, float) else v for k, v in counters.items()}
        return rec

    # ---- 1. the LoRA's programs (as p8.clausebox.solve: both orientations, duplicates merged, half the budget)
    items, seen = [], set()
    for tx in progs:
        for o, LL in (("law", law), ("dual", dual(law))):
            try:
                prog = D.parse_program(tx, D.nvars(LL))
            except Exception:
                continue
            rec["lora_parsed"] += o == "law"
            key = (o, D.show_program(prog, D.nvars(LL)))
            if key in seen:
                continue
            seen.add(key)
            items.append(_Item("lora", o, LL, prog, key[1]))
    rec["lora_queued"] = len(items)
    if items:
        it, s1 = schedule(items, check, reject, cap * st["lora_share"], clock, st["s0"], st["growth"],
                          st["reject_level"])
        if it is not None:
            return done(it, "lora")
    # ---- 2. masks of both orientations, in the fitted order (optionally without the masks whose fitted validity
    #         is below p_min: a learned pruning, NOT sound, off unless settings['p_min'] > 0)
    items = []
    pruned = 0
    for o in ("L", "D"):
        LL = orient(law, o)
        if not D.x_ok(LL):
            continue
        info = LawInfo(LL)
        for size in range(info.n + 1):
            for m in combinations(range(info.n), size):
                mask = set(m)
                f = mask_features(info, o, mask)
                if st.get("p_min", 0.0) > 0 and p_valid(f, w) < st["p_min"]:
                    pruned += 1
                    continue
                if st.get("prune_rule") and f[FEATURES.index("ovl_inactive")] > 0:
                    pruned += 1                    # an inactive node admits a free firing (never valid on dev)
                    continue
                bits = mask_bits(mask, info.n)
                prog = [C.mask_clause(LL, mask)]
                itm = _Item("mask", o, LL, prog, "", bits, score(f, w))
                itm.pval = p_valid(f, w)
                items.append(itm)
    items.sort(key=lambda it: -it.score)          # stable: ties keep the current arm's order
    rec["pruned"] = pruned
    fst = None
    if st.get("p_hi", 0) > 0 and st.get("s_hi", 0) > 0 and w.get("valid"):
        fst = lambda it3: (st["s_hi"], True) if it3.pval >= st["p_hi"] else None
    it, s2 = schedule(items, check, reject, cap, clock, st["s0"], st["growth"], st["reject_level"], fst)
    rec["sched"] = s2
    if it is not None:
        return done(it, "symbolic:mask")
    if s2["timeout"]:
        rec["sym_timeout"] = True
        return finish()
    # ---- 3. greedy repairs (p8.variants.greedy's second stage), masks whose check failed with an obstruction
    failed = [it for it in items if it.fail is not None and V.obstruction(it.fail) is not None]
    for allp in (True, False):
        for base in failed:
            prog = list(base.prog)
            ob = V.obstruction(base.fail)
            for _ in range(2):
                if ob is None:
                    break
                prog = prog + [V.repair_clause(ob, set(range(len(ob[3]))) if allp else set())]
                rit = _Item("repair", base.o, base.L, prog, "", None)
                rem = cap - clock()
                if rem <= 1e-3:
                    rec["sym_timeout"] = True
                    return finish()
                s = check(rit, rem)
                if s == "ok":
                    return done(rit, "symbolic:greedy-repair")
                if s == "slice":
                    rec["sym_timeout"] = True
                    return finish()
                ob = V.obstruction(rit.fail) if rit.fail else None
    return finish()


# ================================================================== the current arm, with a CPU-time budget
class _CpuTimeout(Exception):
    pass


def solve_baseline(law_text: str, progs: list, cap: float, sym_budget: int = 400, kill: float = 1.5) -> dict:
    """p8.clausebox.solve with the wall clock replaced by this process's CPU clock (the machine is shared), and the
    outer kill of the box driver (a law's process is killed at kill * cap) emulated by a CPU slice."""
    from p8 import variants as V
    t0 = cpu()
    w0 = time.time()

    class CpuSearch(V.Search):
        def __init__(self, law, mb, depth, deadline):
            super().__init__(law, mb, depth)
            self.deadline = deadline

        def check(self, o, prog):
            if cpu() > self.deadline:
                raise _CpuTimeout()
            n0 = self.calls
            c0 = cpu() - t0
            r = super().check(o, prog)
            if self.calls > n0:
                state["last_call_start"] = round(c0, 3)
            return r

    def body():
        L = parse_law(law_text)
        rec = {"law": law_text, "lora_programs": len(progs), "lora_parsed": 0, "lora_checked": 0}
        seen = set()
        for tx in progs:
            for o, LL in (("law", L), ("dual", dual(L))):
                if cpu() - t0 > cap * 0.5:
                    break
                try:
                    prog = D.parse_program(tx, D.nvars(LL))
                except Exception:
                    continue
                rec["lora_parsed"] += o == "law"
                key = (o, D.show_program(prog, D.nvars(LL)))
                if key in seen:
                    continue
                seen.add(key)
                rec["lora_checked"] += 1
                try:
                    ok, _ = C.check_law(LL, prog, max_branches=MB)
                except RecursionError:
                    ok = False
                if ok:
                    rec.update(accepted=True, by="lora", orientation=o, program=key[1], clauses=len(prog),
                               concrete=list(C.semantic_test(LL, prog, trials=200)[:2]))
                    return rec
        s = CpuSearch(L, MB, 2, t0 + cap)
        state["s"] = s
        try:
            r = V.greedy(s, sym_budget)
        except _CpuTimeout:
            r = None
            rec["sym_timeout"] = True
        rec["sym_calls"] = s.calls
        if r is not None:
            o, prog, kind = r
            LL = s.orient[o]
            rec["cpu_accept"] = round(cpu() - t0, 3)
            rec.update(accepted=True, by="symbolic:" + kind, orientation=o, program=V.text(LL, prog),
                       clauses=len(prog), concrete=list(C.semantic_test(LL, prog, trials=200)[:2]))
        else:
            rec["accepted"] = False
        return rec
    state = {}
    fin, rec = run_sliced(body, cap * kill)
    if not fin:
        s = state.get("s")
        rec = {"law": law_text, "accepted": False, "killed": True, "sym_calls": s.calls if s else 0}
    rec["secs"] = round(time.time() - w0, 1)
    rec["cpu"] = round(cpu() - t0, 2)
    rec["last_call_start"] = state.get("last_call_start")     # replay at smaller caps (accepted iff the accepting
    return rec                                                  # call started before the cap and ended by kill*cap)


# ================================================================== census: check_law on every mask (ground truth)
def check_cpu(L, prog, mb=MB):
    t0 = cpu()
    try:
        ok, why = C.check_law(L, prog, max_branches=mb)
    except RecursionError:
        ok, why = False, "recursion"
    return bool(ok), str(why)[:80], round(cpu() - t0, 4)


def _prio(a):
    """BELOW_NORMAL only with --low.  On 2026-11-20 twenty agents share the laptop at 100 % load; a below-normal
    process got about 3 % of a core, so jobs run at the default (normal) priority, at most two at a time."""
    if getattr(a, "low", False):
        K.low_priority()


def cmd_devset(a):
    p = OUT / "devset.json"
    if p.exists() and not a.force:
        d = json.loads(p.read_text())
    else:
        OUT.mkdir(parents=True, exist_ok=True)
        d = build_devset()
        p.write_text(json.dumps(d))
    print(json.dumps({k: d[k] for k in ("written", "excluded_classes", "counts", "held_out")}))
    return 0


def census_laws(n: int, strata: str, ops: int = 0, skip: int = 0):
    """the first n/len(strata) laws of each stratum (fixed order), optionally only laws with ops products, after
    skipping the first skip laws of each stratum"""
    ds = devset()["strata"]
    out = []
    per = max(1, n // len(strata))
    for s in strata:
        pool = [t for t in ds[s] if not ops or len(C.internal_nodes(parse_law(t)[1])) == ops]
        out += [(s, t) for t in pool[skip:skip + per]]
    return out


def cmd_census(a):
    """check_law (max_branches 20000) on every mask of each law, in the current arm's order, until cap CPU seconds
    per law; one JSON line per law."""
    _prio(a)
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / f"census_{a.tag}.jsonl"
    done = {json.loads(x)["law"] for x in path.read_text().splitlines()} if path.exists() else set()
    laws = census_laws(a.n, a.strata, a.ops, a.skip)
    print(f"census {a.tag}: {len(laws)} laws, {len(done)} done; cap {a.cap} CPU s per law", flush=True)
    for s, text in laws:
        if text in done:
            continue
        if not K.on_ac():
            print("on battery: stopping (resumable)")
            return 2
        law = parse_law(text)
        t0 = cpu()
        w0 = time.time()
        recs = []
        for o, bits in baseline_order(law):
            if cpu() - t0 > a.cap:
                break
            L, prog = mask_program(law, o, bits)
            if a.mask_slice > 0:
                status, why, secs, _ = check_sliced(L, prog, a.mask_slice)
                ok = True if status == "ok" else (None if status == "slice" else False)
                why = why if status != "slice" else "slice"
                secs = round(secs, 4)
            else:
                ok, why, secs = check_cpu(L, prog)
            recs.append([o, bits, ok, why, secs])
        row = {"law": text, "stratum": s, "held_out": held_out(text), "n_masks": len(baseline_order(law)),
               "checked": len(recs), "cpu": round(cpu() - t0, 2), "wall": round(time.time() - w0, 2),
               "accepted": [r[:2] for r in recs if r[2]], "recs": recs, "when": K.now()}
        with path.open("a") as fh:
            fh.write(json.dumps(row) + "\n")
        print(f"{K.now()} {s} {text}: checked {len(recs)}/{row['n_masks']} cpu {row['cpu']} accepted {len(row['accepted'])}",
              flush=True)
    return 0


def cmd_analyze(a):
    """Fast rejection against the census (check_law verdicts): soundness (no accepted mask may be rejected) and
    effectiveness (failing masks rejected, check_law CPU time they cost)."""
    rows = []
    for tag in a.tag.split(","):
        rows += [json.loads(x) for x in (OUT / f"census_{tag}.jsonl").read_text().splitlines()]
    tot = {"masks": 0, "acc": 0, "acc_rejected": 0, "fail": 0, "fail_rejected": 0, "fail_cpu": 0.0,
           "fail_cpu_rejected": 0.0, "fast_cpu": 0.0, "tmb": 0, "tmb_rejected": 0}
    by_reason = {}
    by_stage = {}
    bad = []
    for r in rows:
        law = parse_law(r["law"])
        rej = {o: Rejector(orient(law, o)) for o in ("L", "D") if D.x_ok(orient(law, o))}
        for o, bits, ok, why, secs in r["recs"]:
            L, prog = mask_program(law, o, bits)
            t0 = cpu()
            hit, stage, wit = rej[o].reject(prog)
            tot["fast_cpu"] += cpu() - t0
            tot["masks"] += 1
            if ok:
                tot["acc"] += 1
                if hit:
                    tot["acc_rejected"] += 1
                    bad.append((r["law"], o, bits, stage, wit))
                continue
            tot["fail"] += 1
            tot["fail_cpu"] += secs
            reason = why.split(" on ")[0].split(":")[0][:40]
            b = by_reason.setdefault(reason, [0, 0, 0.0, 0.0])
            b[0] += 1
            b[2] += secs
            if why.startswith("too many"):
                tot["tmb"] += 1
            if hit:
                tot["fail_rejected"] += 1
                tot["fail_cpu_rejected"] += secs
                b[1] += 1
                b[3] += secs
                by_stage[stage] = by_stage.get(stage, 0) + 1
                if why.startswith("too many"):
                    tot["tmb_rejected"] += 1
    print(json.dumps({k: round(v, 3) if isinstance(v, float) else v for k, v in tot.items()}))
    print("by check_law reason: [failing masks, rejected fast, check_law cpu, cpu of the rejected]")
    for k, v in sorted(by_reason.items(), key=lambda kv: -kv[1][2]):
        print(f"  {k:42s} {v[0]:6d} {v[1]:6d} {v[2]:9.2f} {v[3]:9.2f}")
    print("rejections by stage:", by_stage)
    print("SOUNDNESS VIOLATIONS (accepted by check_law, rejected fast):", len(bad))
    for b in bad[:10]:
        print("  ", b)
    return 0


# ================================================================== self-test against the independent evaluator
def _to_tuple(F: Forest, i: int):
    if F.L[i] < 0:
        return "abcdefghijklmnopqrstuvwxyz"[i] if i < 26 else f"a{i}"
    return (_to_tuple(F, F.L[i]), _to_tuple(F, F.R[i]))


def cmd_selftest(a):
    """Lemma 1 checked empirically: every DEFINITE product of the compiled evaluator is compared with p8.clausever
    (independent code: own parser, unifier and SLD solver) on the same concrete trees.  Programs: masks of
    development laws (stratum A and B, held-out included: no learning here) and the certified multi-clause rows of
    runs8/clause/rows_clause.json (non-open laws).  Pairs: products met while evaluating the law on the rejector's
    assignments and on random small trees."""
    import random
    from p8 import clausever as CV
    rng = random.Random(a.seed)
    ds = devset()["strata"]
    progs = []
    for t in ds["A"][:a.n] + ds["B"][:a.n]:
        law = parse_law(t)
        for o in ("L", "D"):
            L = orient(law, o)
            if not D.x_ok(L):
                continue
            n = n_inner(L)
            for _ in range(a.k):
                bits = "".join(rng.choice("01") for _ in range(n))
                progs.append((L, [C.mask_clause(L, bits_mask(bits))]))
    bad_keys = excluded_keys()
    for r in json.loads((K.LAB / "runs8" / "clause" / "rows_clause.json").read_text()):
        L = parse_law(r["law"])
        if K.key(L) in bad_keys:
            continue
        prog = D.parse_program(r["target"], D.nvars(L))
        if len(prog) > 1:
            progs.append((L, prog))
    tot = {"programs": len(progs), "pairs": 0, "definite": 0, "agree": 0, "disagree": 0, "cv_unknown": 0,
           "cv_nonfunctional": 0, "unk": 0}
    examples = []
    for L, prog in progs:
        rej = Rejector(L)
        F = rej.F                                  # one forest: tree ids are forest-specific
        M = Model(F, prog)
        E = LawEval(L)
        text = D.show_program(prog, D.nvars(L))
        cvm = CV.Model(CV.parse_program(text))
        pairs = set()
        envs = [env for _, env in rej.free_envs]
        envs += [rej._env(x)[1] for x in head_firings(L, prog[0])] if len(prog) == 1 else []
        for _ in range(a.m):
            envs.append([F.term(C._rand_tree(rng, rng.randint(0, 3), [0, 1, 2]), lambda v: v) for _ in range(E.nv)])
        for env in envs:
            vals = {}
            for j, u in enumerate(E.nodes):
                (k0, i0), (k1, i1) = E.refs[j]
                if k0 == 1 and i0 not in vals or k1 == 1 and i1 not in vals:
                    break
                x0 = env[i0] if k0 == 0 else vals[i0]
                x1 = env[i1] if k1 == 0 else vals[i1]
                M.reset_budget()
                try:
                    v = M.op(x0, x1)
                except (Budget, RecursionError):
                    M.busy.clear()
                    v = UNK
                pairs.add((x0, x1, v))
                if v == UNK:
                    break
                vals[j] = v
        pairs = sorted(pairs)
        rng.shuffle(pairs)
        for x0, x1, v in pairs[:a.maxpairs]:
            tot["pairs"] += 1
            if v == UNK:
                tot["unk"] += 1
                continue
            tot["definite"] += 1
            try:
                fin, w = run_sliced(lambda: cvm.op(_to_tuple(F, x0), _to_tuple(F, x1)), a.pair_slice)
            except CV.Unknown:
                tot["cv_unknown"] += 1
                continue
            except ValueError:
                tot["cv_nonfunctional"] += 1
                continue
            except RecursionError:
                tot["cv_unknown"] += 1
                continue
            if not fin:
                tot["cv_timeout"] = tot.get("cv_timeout", 0) + 1
                cvm.busy.clear()
                continue
            if w == _to_tuple(F, v):
                tot["agree"] += 1
            else:
                mine_fires = v != F.P.get((x0 << 32) | x1, -1)
                cv_fires = w != (_to_tuple(F, x0), _to_tuple(F, x1))
                kind = ("both fire, outputs differ (non-functional program or bug)" if mine_fires and cv_fires else
                        "fastmask fires, clausever does not" if mine_fires else "clausever fires, fastmask does not")
                tot["disagree"] += 1
                tot[kind] = tot.get(kind, 0) + 1
                if len(examples) < 8:
                    examples.append({"law": show_law(L), "program": text, "a": F.show(x0), "b": F.show(x1),
                                     "fastmask": F.show(v), "clausever": str(w)[:200]})
    out = {"written": K.now(), "seed": a.seed, "totals": tot, "examples": examples}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"selftest_{a.tag}.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))
    return 0


# ================================================================== fitting the order on census data (non-held-out)
def _logreg(X, y, lam=1.0, iters=200):
    import numpy as np
    w = np.zeros(X.shape[1])
    for _ in range(iters):                       # Newton / IRLS with L2 (bias not penalised)
        p = 1 / (1 + np.exp(-(X @ w)))
        g = X.T @ (p - y) + lam * np.r_[0.0, w[1:]]
        H = (X * (p * (1 - p))[:, None]).T @ X + lam * np.diag(np.r_[1e-6, np.ones(X.shape[1] - 1)])
        step = np.linalg.solve(H, g)
        w -= step
        if np.abs(step).max() < 1e-8:
            break
    return w


def _ridge(X, y, lam=1.0):
    import numpy as np
    R = lam * np.diag(np.r_[0.0, np.ones(X.shape[1] - 1)])
    return np.linalg.solve(X.T @ X + R, X.T @ y)


def census_table(tags: str, with_rejector: bool = False):
    """one row per (law, orientation, mask) of the census: features, valid, check_law CPU s, [rejected, rej s]"""
    rows = []
    for tag in tags.split(","):
        p = OUT / f"census_{tag}.jsonl"
        if p.exists():
            rows += [json.loads(x) for x in p.read_text().splitlines()]
    laws = []
    stratum_of = {t: s for s, v in devset()["strata"].items() for t in v}   # (census rows before 13:21 stored a
    for r in rows:                                                          # wrong 'stratum' field: recomputed)
        r["stratum"] = stratum_of.get(r["law"], "?")
        law = parse_law(r["law"])
        infos = {o: LawInfo(orient(law, o)) for o in ("L", "D") if D.x_ok(orient(law, o))}
        rej = {o: Rejector(orient(law, o)) for o in infos} if with_rejector else {}
        recs = []
        for o, bits, ok, why, secs in r["recs"]:
            f = mask_features(infos[o], o, bits_mask(bits))
            item = {"o": o, "bits": bits, "ok": ok, "why": why, "secs": secs, "f": f}
            if with_rejector:
                L, prog = mask_program(law, o, bits)
                t1 = cpu()
                hit, stage, _ = rej[o].reject(prog)
                item["rej"] = bool(hit)
                item["rej_s"] = cpu() - t1
                item["stage"] = stage
            recs.append(item)
        laws.append({"law": r["law"], "held_out": r["held_out"], "complete": r["checked"] == r["n_masks"],
                     "stratum": r["stratum"], "recs": recs})
    return laws


def simulate(law_rec, order, budget, s0, growth, slicing=True, use_rej=False, reject_level=1, kill=1.5, first=None):
    """replay the census of one law under a schedule; returns (accepted, cpu).  A census mask stopped by its own
    slice (verdict None) is replayed as a failure at its recorded cost (both arms alike)."""
    clk = [0.0]
    recs = [law_rec["recs"][i] for i in order]
    if not slicing:
        for r in recs:
            if clk[0] > budget:
                return False, clk[0]
            clk[0] += r["secs"]
            if clk[0] > kill * budget:
                return False, kill * budget
            if r["ok"]:
                return True, clk[0]
        return False, clk[0]

    def check(r, sl):
        if r["secs"] <= sl:
            clk[0] += r["secs"]
            return "ok" if r["ok"] else "fail"
        clk[0] += sl
        return "slice"

    def reject(r):
        clk[0] += r.get("rej_s", 0.0)
        return r.get("rej", False)
    it, stt = schedule(recs, check, reject if use_rej else None, budget, lambda: clk[0], s0, growth, reject_level,
                       first)
    return it is not None, clk[0]


def _first_fn(p_hi: float, s_hi: float, w: dict, getf=lambda it: it["f"]):
    if p_hi <= 0 or s_hi <= 0:
        return None
    return lambda it: (s_hi, True) if p_valid(getf(it), w) >= p_hi else None


def cmd_fit(a):
    import numpy as np
    laws = census_table(a.tag, with_rejector=a.rej)
    tr = [l for l in laws if not l["held_out"]]
    te = [l for l in laws if l["held_out"]]
    X = np.array([r["f"] for l in tr for r in l["recs"]])
    y = np.array([1.0 if r["ok"] else 0.0 for l in tr for r in l["recs"]])
    c = np.array([np.log10(r["secs"] + 1e-3) for l in tr for r in l["recs"]])
    wv = _logreg(X, y, lam=a.lam)
    wc = _ridge(X, c, lam=a.lam)
    out = {"features": FEATURES, "valid": dict(zip(FEATURES, map(float, wv))), "cost": dict(zip(FEATURES, map(float, wc))),
           "fit_on": {"laws": len(tr), "masks": int(len(y)), "valid": int(y.sum()), "tags": a.tag},
           "written": K.now()}
    budget = a.cap

    def orders(l, w, p_min=0.0, rule=False):
        sc = [score(r["f"], w) for r in l["recs"]]
        keep = [i for i in range(len(l["recs"])) if (p_min <= 0 or p_valid(l["recs"][i]["f"], w) >= p_min)
                and (not rule or l["recs"][i]["f"][FEATURES.index("ovl_inactive")] == 0)]
        return sorted(keep, key=lambda i: -sc[i])
    # choose cost_weight, s0, growth, and the promising-mask slice on the TRAINING laws (complete censuses only)
    best = None
    trc = [l for l in tr if l["complete"]]
    for cw in (0.0, 0.5):
        w = dict(out, cost_weight=cw)
        for s0 in (0.02, 0.05, 0.5, 2.0):
            for g in (4.0, 6.0):
                for p_hi, s_hi in ((0.0, 0.0), (0.05, 0.5), (0.05, 2.0), (0.05, 5.0), (0.1, 2.0), (0.1, 5.0)):
                    fst = _first_fn(p_hi, s_hi, w)
                    res = [simulate(l, orders(l, w), budget, s0, g, True, a.rej, first=fst) for l in trc]
                    acc = sum(r[0] for r in res)
                    t = sum(r[1] for r in res)
                    key = (-acc, round(t, 3))
                    if best is None or key < best[0]:
                        best = (key, cw, s0, g, p_hi, s_hi)
    out["cost_weight"] = best[1]
    out["settings"] = {"s0": best[2], "growth": best[3], "p_hi": best[4], "s_hi": best[5]}
    print("chosen on training laws (-accepted, cpu), cost_weight, s0, growth, p_hi, s_hi:", best)
    fbest = _first_fn(best[4], best[5], out)
    # learned pruning threshold: the largest p_min that loses no acceptance on the training laws
    pm_rows = {}
    for pm in (0.0, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2):
        res = [simulate(l, orders(l, out, pm), budget, best[2], best[3], True, a.rej, first=fbest) for l in trc]
        pm_rows[pm] = (sum(r[0] for r in res), round(sum(r[1] for r in res), 2))
    base_acc = pm_rows[0.0][0]
    p_min = max(pm for pm, v in pm_rows.items() if v[0] == base_acc)
    out["p_min_candidates_train"] = {str(k): v for k, v in pm_rows.items()}
    out["p_min"] = p_min
    print("pruning on training laws {p_min: (accepted, cpu)}:", pm_rows, "-> p_min", p_min)

    def report(ls, name):
        ls = [l for l in ls if l["complete"]]
        rows = {}
        base_o = lambda l: list(range(len(l["recs"])))
        for arm, fn in (("current arm (baseline order, no slices)", lambda l: simulate(l, base_o(l), budget, 0, 0, False)),
                        ("baseline order + slices + rejector", lambda l: simulate(l, base_o(l), budget, best[2], best[3], True, a.rej)),
                        ("fitted order, no slices", lambda l: simulate(l, orders(l, out), budget, 0, 0, False)),
                        ("fitted order + slices + rejector", lambda l: simulate(l, orders(l, out), budget, best[2], best[3], True, a.rej, first=fbest)),
                        ("... + learned pruning (p_min)", lambda l: simulate(l, orders(l, out, p_min), budget, best[2], best[3], True, a.rej, first=fbest)),
                        ("... + rule pruning (inactive free-firing node)", lambda l: simulate(l, orders(l, out, 0.0, True), budget, best[2], best[3], True, a.rej, first=fbest)),
                        ("fitted order, rule pruning, no slices", lambda l: simulate(l, orders(l, out, 0.0, True), budget, 0, 0, False))):
            res = [fn(l) for l in ls]
            acc = sum(r[0] for r in res)
            t = sum(r[1] for r in res)
            rows[arm] = {"laws": len(ls), "accepted": acc, "cpu": round(t, 2), "cpu_per_acc": round(t / max(1, acc), 2)}
        print(name, json.dumps(rows, indent=1))
        return rows
    out["sim_train"] = report(tr, "TRAIN (non-held-out)")
    out["sim_heldout"] = report(te, "HELD-OUT")
    out["sim_budget"] = budget
    if a.rej:
        n_acc_rej = sum(1 for l in laws for r in l["recs"] if r["ok"] and r["rej"])
        print("soundness: accepted masks rejected by the rejector:", n_acc_rej)
        out["rejector_check"] = {"accepted_rejected": n_acc_rej,
                                 "failing": sum(1 for l in laws for r in l["recs"] if not r["ok"]),
                                 "failing_rejected": sum(1 for l in laws for r in l["recs"] if not r["ok"] and r["rej"])}
    print(json.dumps({k: out[k] for k in ("valid", "cost", "cost_weight", "settings", "fit_on")}, indent=1))
    if a.write:
        (OUT / "order_weights.json").write_text(json.dumps(out, indent=1))
        print("wrote", OUT / "order_weights.json")
    return 0


# ================================================================== benchmark on development laws
def bench_laws(spec: str):
    """spec like 'A8,B8,F8x8': stratum, optional 'x<ops>' filter, count; held-out laws only, fixed order;
    an optional '@<skip>' suffix skips the first <skip> laws of that pool (b2 = 'A6@6,B6@6,F6x8@6': the next 6)"""
    ds = devset()["strata"]
    out = []
    for part in spec.split(","):
        s = part[0]
        rest = part[1:]
        skip = 0
        if "@" in rest:
            rest, sk = rest.split("@")
            skip = int(sk)
        ops = 0
        if "x" in rest:
            rest, o = rest.split("x")
            ops = int(o)
        n = int(rest)
        pool = [t for t in ds[s] if held_out(t) and (not ops or len(C.internal_nodes(parse_law(t)[1])) == ops)]
        out += [(s, t) for t in pool[skip:skip + n]]
    return out


def run_arm(arm: str, law_text: str, weights: dict, settings: dict):
    name, cap = arm.split(":")
    cap = float(cap)
    if name == "base":
        return solve_baseline(law_text, [], cap)
    if name == "fast":
        return solve_fast(law_text, [], cap, weights=weights, settings=settings)
    if name == "fastnoorder":
        return solve_fast(law_text, [], cap, weights={}, settings=settings)
    if name == "fastnorej":
        return solve_fast(law_text, [], cap, weights=weights, settings=dict(settings, reject_level=99))
    if name == "fastprune":
        return solve_fast(law_text, [], cap, weights=weights, settings=dict(settings, p_min=weights.get("p_min", 0.0)))
    if name == "fastrule":
        return solve_fast(law_text, [], cap, weights=weights, settings=dict(settings, prune_rule=True))
    raise ValueError(arm)


def cmd_bench(a):
    """both arms on held-out development laws, interleaved in one process (same machine conditions); one JSON line
    per (law, arm); resumable"""
    _prio(a)
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / f"bench_{a.tag}.jsonl"
    done = set()
    if path.exists():
        for x in path.read_text().splitlines():
            r = json.loads(x)
            done.add((r["law"], r["arm"]))
    laws = bench_laws(a.laws)
    if a.shard:
        i, k = map(int, a.shard.split("/"))
        laws = laws[i::k]
    w = load_weights(a.weights) if a.weights else load_weights()
    settings = dict(DEFAULTS)
    settings.update(w.get("settings", {}))
    arms = a.arms.split(",")
    prov_p = OUT / f"bench_{a.tag}_prov.json"
    if not prov_p.exists():          # provenance before the first check (added after bench b1, which has none)
        wp = Path(a.weights) if a.weights else OUT / "order_weights_v1.json"
        prov_p.write_text(json.dumps({
            "written": K.now(), "role": "D1", "command": " ".join(sys.argv), "arms": arms, "settings": settings,
            "weights_file": str(wp), "weights_sha256": K.sha_file(wp) if wp.exists() else None,
            "fastmask_sha256": K.sha_file(Path(__file__)),
            "clause6_sha256": K.sha_file(K.LAB / "protected" / "phase6" / "clause6.py"),
            "laws": [{"stratum": s, "law": t} for s, t in laws],
            "note": "held-out development laws only (no target); progs = []"}, indent=1))
    print(f"{K.now()} bench {a.tag}: {len(laws)} laws, arms {arms}, settings {settings}", flush=True)
    for j, (s, text) in enumerate(laws):
        order = arms if j % 2 == 0 else arms[::-1]
        for arm in order:
            if (text, arm) in done:
                continue
            if not K.on_ac():
                print("on battery: stopping (resumable)")
                return 2
            r = run_arm(arm, text, w, settings)
            r.update(arm=arm, stratum=s, held_out=True, when=K.now())
            with path.open("a") as fh:
                fh.write(json.dumps(r) + "\n")
            print(f"{K.now()} {s} {arm:10s} acc={r.get('accepted')} cpu={r.get('cpu')} calls={r.get('sym_calls')} "
                  f"{r.get('mask', '')} {text}", flush=True)
    return 0


def summarize_runs(rows, key="arm"):
    out = {}
    for r in rows:
        d = out.setdefault(r[key], {"laws": 0, "accepted": 0, "cpu": 0.0, "cpu_accepted": 0.0, "killed": 0})
        d["laws"] += 1
        d["accepted"] += bool(r.get("accepted"))
        d["cpu"] += r.get("cpu", 0.0)
        d["killed"] += bool(r.get("killed"))
        if r.get("accepted"):
            d["cpu_accepted"] += r.get("cpu", 0.0)
    for d in out.values():
        d["cpu"] = round(d["cpu"], 2)
        d["cpu_accepted"] = round(d["cpu_accepted"], 2)
        d["cpu_per_acceptance"] = round(d["cpu"] / d["accepted"], 2) if d["accepted"] else None
    return out


def cmd_benchreport(a):
    rows = []
    for tag in a.tag.split(","):
        rows += [json.loads(x) for x in (OUT / f"bench_{tag}.jsonl").read_text().splitlines()]
    laws = sorted({r["law"] for r in rows})
    arms = sorted({r["arm"] for r in rows})
    complete = [l for l in laws if all(any(r["law"] == l and r["arm"] == m for r in rows) for m in arms)]
    rows = [r for r in rows if r["law"] in complete]
    print(f"laws with every arm: {len(complete)} of {len(laws)}")
    print(json.dumps(summarize_runs(rows), indent=1))
    by = {}
    for r in rows:
        by.setdefault(r["law"], {})[r["arm"]] = r
    print("per law: arm -> (accepted, cpu, mask)")
    for l in complete:
        print("  ", l, {m: (bool(by[l][m].get("accepted")), by[l][m].get("cpu"), by[l][m].get("mask", "")) for m in arms})
    if len(arms) >= 2:
        both = {m: sum(1 for l in complete if by[l][m].get("accepted")) for m in arms}
        print("accepted per arm:", both)
        for m in arms:
            for m2 in arms:
                if m < m2:
                    only1 = [l for l in complete if by[l][m].get("accepted") and not by[l][m2].get("accepted")]
                    only2 = [l for l in complete if by[l][m2].get("accepted") and not by[l][m].get("accepted")]
                    print(f"  {m} only: {len(only1)}   {m2} only: {len(only2)}")
    return 0


# ================================================================== targets (settings frozen in advance)
def target_laws():
    """the 56 laws of runs8/sweep/budget_probe.jsonl (texts from the frozen open list) and the 16 laws of the box
    slice (the first 16 entries of runs8/clause/targets.json); ids and law texts only"""
    ol = {e["id"]: e["law"] for e in K.open_list()["entries"]}
    bp = [json.loads(x) for x in (K.LAB / "runs8" / "sweep" / "budget_probe.jsonl").read_text().splitlines()]
    out = [{"id": "hunt:" + r["id"], "law": ol[r["id"]], "sets": ["budget_probe"]} for r in bp]
    box = json.loads((K.LAB / "runs8" / "clause" / "targets.json").read_text())[:16]
    have = {e["id"]: e for e in out}
    for e in box:
        if e["id"] in have:
            have[e["id"]]["sets"].append("box_slice")
        else:
            d = {"id": e["id"], "law": e["law"], "sets": ["box_slice"]}
            out.append(d)
            have[e["id"]] = d
    return out


def cmd_targets(a):
    """the frozen fast arm on the target laws; provenance written before the first check (A5); total CPU capped
    (a.total seconds over all runs of this tag, counted from the stored records); resumable"""
    _prio(a)
    OUT.mkdir(parents=True, exist_ok=True)
    prov_p = OUT / f"targets_{a.tag}_prov.json"
    path = OUT / f"targets_{a.tag}.jsonl"
    laws = target_laws()
    w = load_weights(a.weights) if a.weights else load_weights()
    settings = dict(DEFAULTS)
    settings.update(w.get("settings", {}))
    if a.rule:
        settings["prune_rule"] = True
    if not prov_p.exists():
        wp = Path(a.weights) if a.weights else OUT / "order_weights.json"
        prov = {"written": K.now(), "role": "D1", "command": " ".join(sys.argv),
                "arm": ("current arm (p8.clausebox.solve logic, CPU clock, kill at 1.5 x cap)" if a.anchor else
                        "fast arm" + (" with rule pruning" if a.rule else "")),
                "cap_per_law_cpu_s": a.cap, "total_cpu_cap_s": a.total, "settings": settings,
                "weights_file": str(wp), "weights_sha256": K.sha_file(wp) if wp.exists() else None,
                "fastmask_sha256": K.sha_file(Path(__file__)),
                "clause6_sha256": K.sha_file(K.LAB / "protected" / "phase6" / "clause6.py"),
                "open_list_sha256": K.OPEN_LIST_SHA, "laws": laws,
                "note": "settings fixed before any target was run; no LoRA programs (progs = []); every acceptance "
                        "is clause6.check_law(max_branches=20000)"}
        prov_p.write_text(json.dumps(prov, indent=1))
    prov = json.loads(prov_p.read_text())
    assert prov["cap_per_law_cpu_s"] == a.cap and prov["settings"] == settings, "settings changed after freezing"
    done, used = set(), 0.0
    if path.exists():
        for x in path.read_text().splitlines():
            r = json.loads(x)
            done.add(r["id"])
    for t in sorted(set(a.budget_tags.split(",")) | {a.tag}) if a.budget_tags else [a.tag]:
        p = OUT / f"targets_{t}.jsonl"
        if p.exists():
            used += sum(json.loads(x).get("cpu", 0.0) for x in p.read_text().splitlines())
    only = None
    if a.after:                     # pass 2: only laws whose run in targets_<after> ended by the time cap
        prev = [json.loads(x) for x in (OUT / f"targets_{a.after}.jsonl").read_text().splitlines()]
        only = {r["id"] for r in prev if not r.get("accepted") and r.get("sym_timeout")}
    if a.anchor:                    # the 7 laws the stored current-arm run accepted
        bp = [json.loads(x) for x in (K.LAB / "runs8" / "sweep" / "budget_probe.jsonl").read_text().splitlines()]
        only = {"hunt:" + r["id"] for r in bp if r.get("accepted")}
    print(f"{K.now()} targets {a.tag}: {len(laws)} laws, {len(done)} done, {used:.1f} of {a.total} CPU s used"
          + (f", pass 2 over {len(only)} laws" if only is not None else ""), flush=True)
    for e in laws:
        if e["id"] in done or (only is not None and e["id"] not in only):
            continue
        if used + a.cap * (1.5 if a.anchor else 1.0) > a.total:
            print(f"{K.now()} total CPU cap reached ({used:.1f} s used); resumable with a larger --total")
            return 0
        if not K.on_ac():
            print("on battery: stopping (resumable)")
            return 2
        if a.anchor:                # the current arm on the laws the stored run accepted (same machine conditions)
            r = solve_baseline(e["law"], [], a.cap)
            r["arm"] = f"base:{a.cap:g}"
        else:
            r = solve_fast(e["law"], [], a.cap, weights=w, settings=settings)
            r["arm"] = ("fastrule:" if settings.get("prune_rule") else "fast:") + f"{a.cap:g}"
        r.update(id=e["id"], sets=e["sets"], when=K.now())
        used += r["cpu"]
        with path.open("a") as fh:
            fh.write(json.dumps(r) + "\n")
        print(f"{K.now()} {e['id']} acc={r.get('accepted')} cpu={r.get('cpu')} {r.get('mask', '')} {r.get('program', '')}",
              flush=True)
    return 0


def cmd_evalbench(a):
    """speed of the compiled evaluator against the two evaluators the lab already had, on identical random
    assignments of small trees (3 atoms, depth <= 3) for random masks of development laws: clause6.Concrete (the
    semantic test's evaluator; witnesses restricted to subtrees) and p8.clausever.Model (exact SLD).  CPU seconds per
    law evaluation, fresh model (empty memo) per program and evaluator."""
    import random
    from p8 import clausever as CV
    rng = random.Random(a.seed)
    ds = devset()["strata"]
    SL = a.pair_slice                 # per-evaluation CPU slice for every evaluator (a timeout is counted)
    tot = {"programs": 0, "evals": 0, "fast_s": 0.0, "concrete_s": 0.0, "clausever_s": 0.0, "fast_unknown": 0,
           "fast_timeout": 0, "concrete_timeout": 0, "clausever_timeout": 0, "slice_s": SL, "cap_s": a.cap,
           "stopped_by_cap": False}
    t_start = cpu()
    for _ in range(300):              # the slicing overhead itself (watchdog thread start and join), per call
        run_sliced(lambda: None, SL)
    tot["slice_overhead_us"] = round(1e6 * (cpu() - t_start) / 300, 1)
    t_start = cpu()
    names = "xyzwuv"
    for t in ds["A"][:a.n] + ds["B"][:a.n]:
        if cpu() - t_start > a.cap:
            tot["stopped_by_cap"] = True
            break
        law = parse_law(t)
        n = n_inner(law)
        for _ in range(a.k):
            bits = "".join(rng.choice("01") for _ in range(n))
            L, prog = mask_program(law, "L", bits)
            nv = D.nvars(L)
            envs = [[C._rand_tree(rng, rng.randint(0, 3), ["a", "b", "c"]) for _ in range(nv)] for _ in range(a.m)]
            tot["programs"] += 1
            tot["evals"] += len(envs)
            F = Forest()
            ienvs = [[F.term(_strs_to_int(e), lambda v: v) for e in env] for env in envs]
            M = Model(F, prog)
            E = LawEval(L)
            cm = C.Concrete(prog)

            def ev(u, env):
                return env[u] if isinstance(u, int) else cm.op(ev(u[0], env), ev(u[1], env))
            cvm = CV.Model(CV.parse_program(D.show_program(prog, nv)))
            cvt = CV.parse_law(show_law(L))[1]
            for env, ienv in zip(envs, ienvs):
                t1 = cpu()
                try:
                    fin, v = run_sliced(lambda: E.test(M, ienv), SL)
                    tot["fast_timeout"] += not fin
                    tot["fast_unknown"] += fin and v == "unk"
                except (RecursionError, ValueError):
                    pass
                tot["fast_s"] += cpu() - t1
                t1 = cpu()
                try:
                    fin, _ = run_sliced(lambda: ev(L[1], env), SL)
                    tot["concrete_timeout"] += not fin
                except (RecursionError, ValueError):
                    pass
                tot["concrete_s"] += cpu() - t1
                t1 = cpu()
                try:
                    fin, _ = run_sliced(lambda: cvm.ev(cvt, {names[i]: env[i] for i in range(nv)}, []), SL)
                    tot["clausever_timeout"] += not fin
                except (CV.Unknown, ValueError, RecursionError):
                    pass
                tot["clausever_s"] += cpu() - t1
    out = {k: round(v, 3) if isinstance(v, float) else v for k, v in tot.items()}
    for k in ("fast_s", "concrete_s", "clausever_s"):
        out[k.replace("_s", "_us_per_eval")] = round(1e6 * tot[k] / max(1, tot["evals"]), 1)
    out["speedup_vs_concrete"] = round(tot["concrete_s"] / max(1e-9, tot["fast_s"]), 1)
    out["speedup_vs_clausever"] = round(tot["clausever_s"] / max(1e-9, tot["fast_s"]), 1)
    ovh = 1e-6 * tot["slice_overhead_us"] * tot["evals"]       # the same overhead was paid by all three
    out["speedup_vs_concrete_minus_overhead"] = round((tot["concrete_s"] - ovh) / max(1e-9, tot["fast_s"] - ovh), 1)
    out["speedup_vs_clausever_minus_overhead"] = round((tot["clausever_s"] - ovh) / max(1e-9, tot["fast_s"] - ovh), 1)
    out["note"] = ("every evaluation capped at slice_s CPU s; a capped evaluation counts its slice, so the speedups "
                   "are lower bounds when the slower evaluator times out")
    out["written"] = K.now()
    (OUT / f"evalbench_{a.tag}.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))
    return 0


def _strs_to_int(t):
    if isinstance(t, str):
        return {"a": 0, "b": 1, "c": 2}[t]
    return (_strs_to_int(t[0]), _strs_to_int(t[1]))


def cmd_rejcheck(a):
    """the rejector on every mask of a census: accepted masks rejected (must be 0), failing masks rejected, their
    check_law CPU, the rejector's CPU; stored in rejcheck_<tag>.json"""
    t0 = cpu()
    laws = census_table(a.tag, with_rejector=True)
    out = {"written": K.now(), "tag": a.tag, "laws": len(laws), "accepted_masks": 0, "accepted_rejected": 0,
           "failing_masks": 0, "failing_rejected": 0, "failing_check_cpu": 0.0, "failing_rejected_check_cpu": 0.0,
           "rejector_cpu": 0.0, "stages": {}}
    for l in laws:
        for r in l["recs"]:
            out["rejector_cpu"] += r["rej_s"]
            if r["ok"]:
                out["accepted_masks"] += 1
                out["accepted_rejected"] += r["rej"]
            else:
                out["failing_masks"] += 1
                out["failing_check_cpu"] += r["secs"]
                if r["rej"]:
                    out["failing_rejected"] += 1
                    out["failing_rejected_check_cpu"] += r["secs"]
                    out["stages"][r["stage"]] = out["stages"].get(r["stage"], 0) + 1
    out = {k: round(v, 2) if isinstance(v, float) else v for k, v in out.items()}
    out["cpu_total"] = round(cpu() - t0, 1)
    (OUT / f"rejcheck_{a.tag}.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))
    return 0


def cmd_one(a):
    """CLI drop-in for 'python -m p8.clausebox one --id I --law L --progs P --cap S': the same 'REC <json>' line, from
    solve_fast with the frozen weights (sound; --rule adds the unsound rule pruning of the target runs)"""
    rec = solve_fast(a.law, json.loads(a.progs), a.cap, settings={"prune_rule": True} if a.rule else None)
    rec["id"] = a.id
    print("REC " + json.dumps(rec), flush=True)
    return 0


def _order_positions(law, w, target):
    """positions (1-based) of the mask `target` = (o, bits) in the frozen order of solve_fast, without and with the
    rule pruning; also the totals"""
    items = []
    for o in ("L", "D"):
        LL = orient(law, o)
        if not D.x_ok(LL):
            continue
        info = LawInfo(LL)
        for size in range(info.n + 1):
            for m in combinations(range(info.n), size):
                f = mask_features(info, o, set(m))
                items.append((score(f, w), o, mask_bits(set(m), info.n), f[FEATURES.index("ovl_inactive")] > 0))
    order = sorted(range(len(items)), key=lambda i: -items[i][0])          # stable, as in solve_fast
    pos = next((k + 1 for k, i in enumerate(order) if (items[i][1], items[i][2]) == target), None)
    kept = [i for i in order if not items[i][3]]
    pos_r = next((k + 1 for k, i in enumerate(kept) if (items[i][1], items[i][2]) == target), None)
    return pos, len(items), pos_r, len(kept)


def cmd_rulecheck(a):
    """the unsound rule pruning and the frozen order against STORED checker-accepted target masks.  No checker is
    run and nothing is searched: for each stored accepted single-clause program, its mask is identified (the mask
    whose clause prints as the stored text), then: does an inactive node admit a free firing (the rule would prune
    the mask)?  fitted validity, position in the frozen order of solve_fast (both orientations), with and without
    the rule.  CPU capped at a.cap seconds (charged to the target budget); stored in rulecheck_<tag>.json"""
    t0 = cpu()
    w = load_weights(a.weights) if a.weights else load_weights()
    recs = []
    for r in (json.loads(x) for x in (K.LAB / "runs8" / "sweep" / "clause.jsonl").read_text().splitlines()):
        if r.get("accepted") and r.get("clauses", 1) == 1:
            recs.append(("sweep/clause.jsonl", r["id"], r["law"], r["program"]))
    for r in (json.loads(x) for x in (K.LAB / "runs8" / "sweep" / "budget_probe.jsonl").read_text().splitlines()):
        if r.get("accepted") and r.get("clauses", 1) == 1:
            recs.append(("sweep/budget_probe.jsonl", r["id"], None, r["program"]))
    for r in (json.loads(x) for x in (K.LAB / "runs8" / "clause" / "open_probe.jsonl").read_text().splitlines()):
        if r.get("accepted") and r.get("clauses", 1) == 1:
            recs.append(("clause/open_probe.jsonl", r["id"], r.get("law"), r["program"]))
    for r in (json.loads(x) for x in (K.LAB / "runs8" / "clause" / "r10_s0_vet.jsonl").read_text().splitlines()):
        if (r.get("check_law") or [False])[0] and " => " in r["program"] and r["program"].count("=>") == 1:
            recs.append(("clause/r10_s0_vet.jsonl", r["id"], r["law"], r["program"]))
    ol = {e["id"]: e["law"] for e in K.open_list()["entries"]}
    out_rows, seen = [], set()
    tot = {"records": len(recs), "distinct": 0, "matched": 0, "unmatched": 0, "rule_prunes": 0, "covered": 0}
    for src, rid, law_text, prog_text in recs:
        if cpu() - t0 > a.cap:
            break
        tot["covered"] += 1
        if law_text is None:
            law_text = ol.get(rid.split(":")[-1])
        if law_text is None:
            continue
        key = (str(class_key(parse_law(law_text))), prog_text)
        if key in seen:
            continue
        seen.add(key)
        tot["distinct"] += 1
        law = parse_law(law_text)
        npre = prog_text.split(" => ")[0].count("S(") if " => " in prog_text else 0
        hit = None
        for o in ("L", "D"):
            LL = orient(law, o)
            if not D.x_ok(LL):
                continue
            n = n_inner(LL)
            for m in combinations(range(n), npre):
                if D.show_program([C.mask_clause(LL, set(m))], D.nvars(LL)) == prog_text:
                    hit = (o, LL, set(m), n)
                    break
            if hit:
                break
        if hit is None:
            tot["unmatched"] += 1
            out_rows.append({"src": src, "id": rid, "matched": False})
            continue
        o, LL, mask, n = hit
        info = LawInfo(LL)
        f = mask_features(info, o, mask)
        ovl = f[FEATURES.index("ovl_inactive")]
        bits = mask_bits(mask, n)
        row = {"src": src, "id": rid, "matched": True, "mask": f"{o}:{bits}", "ovl_inactive": ovl,
               "x_head": f[FEATURES.index("x_head")], "p_valid": round(p_valid(f, w), 4), "_law": law_text}
        tot["matched"] += 1
        tot["rule_prunes"] += ovl > 0
        out_rows.append(row)
    m = [r for r in out_rows if r.get("matched")]
    tot["cpu_phase1"] = round(cpu() - t0, 2)
    if a.rank:                       # phase 2: positions in the frozen order, as far as the CPU cap allows
        for r in m:
            if cpu() - t0 > a.cap:
                break
            o, bits = r["mask"].split(":")
            pos, nm, pos_r, nr = _order_positions(parse_law(r["_law"]), w, (o, bits))
            r.update(pos=pos, n_masks=nm, pos_rule=pos_r, n_rule=nr)
        rk = [r for r in m if r.get("pos")]
        tot["ranked"] = len(rk)
        if rk:
            fr = sorted(r["pos"] / r["n_masks"] for r in rk)
            tot["median_pos_fraction"] = round(fr[len(fr) // 2], 4)
            tot["pos_le_5"] = sum(r["pos"] <= 5 for r in rk)
            tot["pos_le_20"] = sum(r["pos"] <= 20 for r in rk)
            tot["median_pos"] = sorted(r["pos"] for r in rk)[len(rk) // 2]
            tot["median_n_masks"] = sorted(r["n_masks"] for r in rk)[len(rk) // 2]
    for r in m:
        r.pop("_law", None)
    tot["x_head_1"] = sum(r["x_head"] > 0 for r in m)
    tot["p_valid_ge_p_hi"] = sum(r["p_valid"] >= w.get("settings", {}).get("p_hi", 0.05) for r in m)
    tot["cpu"] = round(cpu() - t0, 2)
    out = {"written": K.now(), "tag": a.tag, "weights_sha256": K.sha_file(Path(a.weights) if a.weights else
                                                                        OUT / "order_weights_v1.json"),
           "fastmask_sha256": K.sha_file(Path(__file__)), "totals": tot,
           "pruned_examples": [r for r in m if r["ovl_inactive"] > 0][:20], "rows": out_rows}
    (OUT / f"rulecheck_{a.tag}.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(tot, indent=1))
    return 0


# ================================================================== report tables (every number from a stored file)
def _q(a, p):
    a = sorted(a)
    return a[min(len(a) - 1, int(p * len(a)))] if a else None


def replay_cap(r, b, kill=1.5):
    """would this stored run have accepted with a per-law cap b?  fast arms: accepted iff the acceptance happened by
    b (the schedule's trajectory up to the acceptance does not depend on the cap, since a slice is only shortened
    when it would end after the deadline); current arm: the accepting call started before b and ended by kill*b"""
    if not r.get("accepted"):
        return False
    t = r.get("cpu_accept", r.get("cpu"))
    if r.get("arm", "").startswith("base"):
        st = r.get("last_call_start")
        return st is not None and st <= b and t <= kill * b
    return t <= b


def cmd_report(a):
    lines = []
    P = lines.append
    ds = json.loads((OUT / "devset.json").read_text())
    P(f"devset ({ds['written']}): counts {ds['counts']}, held out {ds['held_out']}, excluded classes {ds['excluded_classes']}")
    for tag in ("c1", "c2"):
        p = OUT / f"census_{tag}.jsonl"
        if not p.exists():
            continue
        laws = census_table(tag)
        recs = [r for l in laws for r in l["recs"]]
        vc = [r["secs"] for r in recs if r["ok"]]
        fc = [r["secs"] for r in recs if not r["ok"]]
        P(f"census {tag}: laws {len(laws)} (complete {sum(l['complete'] for l in laws)}; held out {sum(l['held_out'] for l in laws)}), "
          f"masks checked {len(recs)}, valid {len(vc)} on {sum(1 for l in laws if any(r['ok'] for r in l['recs']))} laws; "
          f"check_law CPU s: valid masks median {_q(vc, .5)}, 90% {_q(vc, .9)}, max {max(vc) if vc else None}; "
          f"failing masks total {round(sum(fc), 1)}")
        tab = {}
        for r in recs:
            f = dict(zip(FEATURES, r["f"]))
            k = (int(f["x_head"]), int(f["ovl_inactive"] > 0))
            t = tab.setdefault(k, [0, 0, 0.0])
            t[0] += 1
            t[1] += bool(r["ok"])
            t[2] += r["secs"]
        for k in sorted(tab):
            P(f"   x in head inputs={k[0]}, some inactive node admits a free firing={k[1]}: masks {tab[k][0]}, valid {tab[k][1]}, check CPU {round(tab[k][2], 1)}")
        why = {}
        for r in recs:
            if not r["ok"]:
                k = r["why"].split(" on ")[0].split(":")[0][:40]
                t = why.setdefault(k, [0, 0.0])
                t[0] += 1
                t[1] += r["secs"]
        P("   failing masks by check_law reason [n, CPU s]: " + "; ".join(f"{k} {v[0]} {round(v[1], 1)}" for k, v in sorted(why.items(), key=lambda kv: -kv[1][1])))
    wp = Path(a.weights) if a.weights else OUT / "order_weights_v1.json"
    if wp.exists():
        w = json.loads(wp.read_text())
        P(f"order fit ({wp.name}, written {w.get('written')}): fit on {w['fit_on']}; settings {w.get('settings')}; "
          f"cost_weight {w.get('cost_weight')}; p_min {w.get('p_min')}; sha256 {K.sha_file(wp)[:16]}")
        P("   validity weights: " + ", ".join(f"{k} {round(v, 2)}" for k, v in w["valid"].items()))
        P(f"   rejector on the census: {w.get('rejector_check')}")
        for part in ("sim_train", "sim_heldout"):
            P(f"   census replay at {w.get('sim_budget')} CPU s per law, {part}:")
            for arm, v in w[part].items():
                P(f"      {arm}: {v}")
    for p in sorted(OUT.glob("selftest_*.json")):
        s = json.loads(p.read_text())
        P(f"selftest {p.name} ({s['written']}): {s['totals']}")
    for p in sorted(OUT.glob("evalbench_*.json")):
        s = json.loads(p.read_text())
        P(f"evaluator speed {p.name} ({s['written']}): " + ", ".join(f"{k} {v}" for k, v in s.items() if k != "written"))
    for p in sorted(OUT.glob("rejcheck_*.json")):
        s = json.loads(p.read_text())
        P(f"rejector check {p.name} ({s['written']}): " + ", ".join(f"{k} {v}" for k, v in s.items() if k not in ("written",)))
    for p in sorted(OUT.glob("bench_*.jsonl")):
        rows = [json.loads(x) for x in p.read_text().splitlines()]
        arms = sorted({r["arm"] for r in rows})
        laws = sorted({r["law"] for r in rows})
        comp = [l for l in laws if all(any(r["law"] == l and r["arm"] == m for r in rows) for m in arms)]
        rows = [r for r in rows if r["law"] in comp]
        P(f"bench {p.name}: {len(comp)} held-out development laws with every arm ({sorted({r['stratum'] for r in rows})})")
        for m, v in sorted(summarize_runs(rows).items()):
            P(f"   {m}: {v}")
        for s in sorted({r["stratum"] for r in rows}):
            sub = [r for r in rows if r["stratum"] == s]
            P(f"   stratum {s}: " + "; ".join(f"{m} acc {v['accepted']}/{v['laws']} cpu {v['cpu']}" for m, v in sorted(summarize_runs(sub).items())))
        for m in arms:
            sub = [r for r in rows if r["arm"] == m]
            cap = float(m.split(":")[1])
            curve = []
            for b in (2, 5, 10, 15, 20, 30):
                if b > cap:
                    continue
                acc = sum(replay_cap(r, b) for r in sub)
                cpu_b = sum(min(r.get("cpu", 0.0), b if not m.startswith("base") else 1.5 * b) if not replay_cap(r, b)
                            else r.get("cpu_accept", r["cpu"]) for r in sub)
                curve.append(f"cap {b}: acc {acc} cpu {round(cpu_b, 1)}")
            P(f"   replay {m}: " + "; ".join(curve))
    for p in sorted(OUT.glob("targets_*.jsonl")):
        rows = [json.loads(x) for x in p.read_text().splitlines()]
        P(f"targets {p.name}: {len(rows)} laws run, accepted {sum(bool(r.get('accepted')) for r in rows)}, CPU {round(sum(r['cpu'] for r in rows), 1)}")
        for sname in ("budget_probe", "box_slice"):
            sub = [r for r in rows if sname in r["sets"]]
            acc = [r for r in sub if r.get("accepted")]
            P(f"   {sname}: laws {len(sub)}, accepted {len(acc)}, CPU {round(sum(r['cpu'] for r in sub), 1)}, "
              f"CPU per acceptance {round(sum(r['cpu'] for r in sub) / len(acc), 2) if acc else None}")
            for r in acc:
                P(f"      {r['id']} {r.get('mask')} cpu_accept {r.get('cpu_accept')} {r.get('program')}")
    # combined target view: pass 1 (t1) and, for the laws pass 2 re-ran, t2
    tr = {}
    for tag in ("t1", "t2"):
        p = OUT / f"targets_{tag}.jsonl"
        if p.exists():
            for x in p.read_text().splitlines():
                r = json.loads(x)
                tr.setdefault(r["id"], {})[tag] = r
    used = 0.0
    for tag in ("t1", "t1a", "t2"):
        p = OUT / f"targets_{tag}.jsonl"
        if p.exists():
            used += sum(json.loads(x)["cpu"] for x in p.read_text().splitlines())
    for p in sorted(OUT.glob("rulecheck_*.json")):
        used += json.loads(p.read_text())["totals"]["cpu"]
    P(f"target CPU used (t1 + t1a + t2 records + rulecheck totals): {round(used, 1)} of 1500 CPU s")
    for sname in ("budget_probe", "box_slice"):
        ids = [i for i, d in tr.items() if "t1" in d and sname in d["t1"]["sets"]]
        if not ids:
            continue
        acc = [i for i in ids if any(r.get("accepted") for r in tr[i].values())]
        cpu_all = sum(r["cpu"] for i in ids for r in tr[i].values())
        t2n = sum("t2" in tr[i] for i in ids)
        pend = [i for i in ids if "t2" not in tr[i] and not tr[i]["t1"].get("accepted") and tr[i]["t1"].get("sym_timeout")]
        P(f"targets t1+t2 {sname}: laws {len(ids)}, accepted {len(acc)}, CPU {round(cpu_all, 1)} (pass 2 re-ran {t2n} laws, "
          f"accepted {sum(1 for i in ids if tr[i].get('t2', {}).get('accepted'))}); pass 2 NOT run (budget spent): {pend}")
        curve = []
        for b in (0.5, 1, 2, 5, 10):
            a_ = sum(1 for i in ids if replay_cap(tr[i]["t1"], b))
            c_ = sum(tr[i]["t1"]["cpu_accept"] if replay_cap(tr[i]["t1"], b) else min(tr[i]["t1"]["cpu"], b) for i in ids)
            curve.append(f"cap {b}: acc {a_} cpu {round(c_, 1)}")
        P("   replay of pass 1 at smaller per-law caps: " + "; ".join(curve))
        ends = {}
        for i in ids:
            r = tr[i]["t1"]
            k = "accepted" if r.get("accepted") else ("time cap" if r.get("sym_timeout") else "all masks decided")
            ends[k] = ends.get(k, 0) + 1
        P(f"   how pass-1 runs ended: {ends}; pruned masks per law (rule) median "
          f"{_q([tr[i]['t1'].get('pruned', 0) for i in ids], .5)}")
    for p in sorted(OUT.glob("rulecheck_*.json")):
        s = json.loads(p.read_text())
        P(f"rule/order check on stored accepted target masks {p.name} ({s['written']}): {s['totals']}")
    pa = OUT / "targets_t1a.jsonl"
    if pa.exists():
        anc = {json.loads(x)["id"]: json.loads(x) for x in pa.read_text().splitlines()}
        sto = {"hunt:" + json.loads(x)["id"]: json.loads(x) for x in
               (K.LAB / "runs8" / "sweep" / "budget_probe.jsonl").read_text().splitlines()}
        t1r = tr
        same = sum(1 for i, r in anc.items() if r.get("program") and r.get("program") == sto.get(i, {}).get("program"))
        same_fast = sum(1 for i, r in anc.items() if r.get("program") and r.get("program") == t1r.get(i, {}).get("t1", {}).get("program"))
        P(f"anchor t1a: {len(anc)} laws, accepted {sum(bool(r.get('accepted')) for r in anc.values())}, program equal to the "
          f"stored run's {same}, equal to the fast arm's (t1) {same_fast}; CPU to acceptance current arm "
          f"{round(sum(r.get('cpu_accept', r['cpu']) for r in anc.values()), 2)} vs fast arm (t1) "
          f"{round(sum(t1r[i]['t1'].get('cpu_accept', 0) for i in anc if i in t1r), 2)}; stored wall s of these laws "
          f"{round(sum(sto[i]['secs'] for i in anc if i in sto), 1)}, anchor total CPU {round(sum(r['cpu'] for r in anc.values()), 1)}")
    rc = [json.loads(p.read_text()) for p in sorted(OUT.glob("rejcheck_*.json"))]
    if rc:
        P("rejector checks summed: " + ", ".join(f"{k} {round(sum(s[k] for s in rc), 2)}" for k in (
            "laws", "accepted_masks", "accepted_rejected", "failing_masks", "failing_rejected", "failing_check_cpu",
            "failing_rejected_check_cpu", "rejector_cpu")))
    stt = [json.loads(p.read_text())["totals"] for p in sorted(OUT.glob("selftest_*.json"))]
    if stt:
        P("selftests summed: " + ", ".join(f"{k} {sum(s.get(k, 0) for s in stt)}" for k in stt[0]))
    box = K.LAB / "runs8" / "clause" / "r10_s0_box_result.txt"
    if box.exists():
        import re
        tx = box.read_text(encoding="utf-8", errors="replace")
        g = {k: re.search(r'"%s": ([\d.]+)' % k, tx) for k in ("laws", "accepted", "check_secs", "killed")}
        P(f"stored box run r10 slice 0 ({box.name}): " + ", ".join(f"{k} {m.group(1) if m else None}" for k, m in g.items())
          + (f", check s per acceptance {round(float(g['check_secs'].group(1)) / float(g['accepted'].group(1)), 1)}"
             if g["check_secs"] and g["accepted"] else ""))
    allb = []
    for p in sorted(OUT.glob("bench_*.jsonl")):
        allb += [json.loads(x) for x in p.read_text().splitlines()]
    if allb:
        arms = sorted({r["arm"] for r in allb})
        laws = sorted({r["law"] for r in allb})
        comp = [l for l in laws if all(any(r["law"] == l and r["arm"] == m for r in allb) for m in arms)]
        rows_c = [r for r in allb if r["law"] in comp]
        P(f"benches combined ({', '.join(sorted(p.stem for p in OUT.glob('bench_*.jsonl')))}): {len(comp)} held-out development laws with every arm")
        for m, v in sorted(summarize_runs(rows_c).items()):
            byk = {}
            for r in rows_c:
                if r["arm"] == m and r.get("accepted"):
                    byk[r.get("by")] = byk.get(r.get("by"), 0) + 1
            P(f"   {m}: {v}; accepted by {byk}")
        by = {}
        for r in rows_c:
            by.setdefault(r["law"], {})[r["arm"]] = r
        for m in arms:
            for m2 in arms:
                if m < m2:
                    o1 = [l for l in comp if by[l][m].get("accepted") and not by[l][m2].get("accepted")]
                    o2 = [l for l in comp if by[l][m2].get("accepted") and not by[l][m].get("accepted")]
                    P(f"   {m} only: {len(o1)} {o1}   {m2} only: {len(o2)} {o2}")
                    both = [l for l in comp if by[l][m].get("accepted") and by[l][m2].get("accepted")]
                    ca = lambda r: r.get("cpu_accept", r["cpu"])
                    big = [l for l in both if max(ca(by[l][m]), ca(by[l][m2])) >= 0.5]  # process_time ticks 15.6 ms
                    P(f"      accepted by both: {len(both)}; CPU to acceptance {m} {round(sum(ca(by[l][m]) for l in both), 2)}"
                      f" vs {m2} {round(sum(ca(by[l][m2]) for l in both), 2)}; laws where either needs >= 0.5 s: {len(big)}, "
                      f"{m} faster on {sum(ca(by[l][m]) < ca(by[l][m2]) for l in big)}: "
                      + ", ".join(f"({ca(by[l][m])}, {ca(by[l][m2])})" for l in big))
        for m in arms:
            sub = [r for r in rows_c if r["arm"] == m]
            cap = float(m.split(":")[1])
            curve = []
            for b in (2, 5, 10, 15, 20, 30):
                if b > cap:
                    continue
                acc = sum(replay_cap(r, b) for r in sub)
                cpu_b = sum(min(r.get("cpu", 0.0), b if not m.startswith("base") else 1.5 * b) if not replay_cap(r, b)
                            else r.get("cpu_accept", r["cpu"]) for r in sub)
                curve.append(f"cap {b}: acc {acc} cpu {round(cpu_b, 1)} per acc {round(cpu_b / acc, 2) if acc else None}")
            P(f"   replay {m}: " + "; ".join(curve))
    bp = K.LAB / "runs8" / "sweep" / "budget_probe.jsonl"
    rows = [json.loads(x) for x in bp.read_text().splitlines()]
    P(f"stored current-arm run {bp.name} (2026-11-20 00:39, laptop, 400 calls / 40 s wall per law): laws {len(rows)}, "
      f"accepted {sum(bool(r.get('accepted')) for r in rows)}, wall s {round(sum(r['secs'] for r in rows), 1)}, "
      f"per acceptance {round(sum(r['secs'] for r in rows) / max(1, sum(bool(r.get('accepted')) for r in rows)), 1)}; "
      f"accepted laws' wall s: {[(r['id'], r['secs']) for r in rows if r.get('accepted')]}")
    text = "\n".join(lines)
    (OUT / "report_tables.txt").write_text(text + "\n")
    print(text)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--n", type=int, default=40)
    ap.add_argument("--cap", type=float, default=120.0)
    ap.add_argument("--tag", default="c1")
    ap.add_argument("--strata", default="AB")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--rej", action="store_true")
    ap.add_argument("--ops", type=int, default=0)
    ap.add_argument("--mask-slice", dest="mask_slice", type=float, default=0.0)
    ap.add_argument("--laws", default="A8,B8,F8x8")
    ap.add_argument("--arms", default="base:30,fast:30")
    ap.add_argument("--shard", default="")
    ap.add_argument("--weights", default="")
    ap.add_argument("--total", type=float, default=1500.0)
    ap.add_argument("--low", action="store_true")
    ap.add_argument("--rule", action="store_true")
    ap.add_argument("--after", default="")
    ap.add_argument("--budget-tags", dest="budget_tags", default="")
    ap.add_argument("--anchor", action="store_true")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--k", type=int, default=6)
    ap.add_argument("--m", type=int, default=30)
    ap.add_argument("--maxpairs", type=int, default=120)
    ap.add_argument("--pair-slice", dest="pair_slice", type=float, default=0.3)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--lam", type=float, default=1.0)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--rank", action="store_true")
    ap.add_argument("--id", default="")
    ap.add_argument("--law", default="")
    ap.add_argument("--progs", default="[]")
    ap.add_argument("--sym-budget", dest="sym_budget", type=int, default=400)   # accepted for CLI compatibility
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
