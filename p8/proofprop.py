"""E3 (swarm 2026-11-20): a LoRA proof proposer for FINITE COLLAPSE of magma laws.

THE CALCULUS FC (all rules are sound in every FINITE magma satisfying the law L):
  facts      universally quantified equations; the law is fact 0.
  EQ         equational logic.  Run as ground congruence closure over instances of facts at ground terms built
             from arbitrary constants (a derivation over arbitrary constants proves the universal statement).
  SURJ       if a fact reads  v = P[s,...,s]  with v a variable that does not occur in the parameters of P (the
             non-hole part), then for every value of the parameters the unary map u -> P[u,...,u] is onto
             (send v to the target, u := s).  A map of a FINITE set onto itself is one-to-one, so
             P[u1] = P[u2]  implies  u1 = u2  (the CANCEL rule for P).
  LAYER      if P has one hole and its path from the root is the chain of one-level translations
             T1 o T2 o ... o Tn (Ti = left or right multiplication by the off-path sibling qi), then every Ti is
             one-to-one for every value of the parameters: T1 is onto (P = T1 o rest onto), hence one-to-one; then
             rest = T1^-1 o P is onto, and so on down the chain.
  LEMMA      any equation derived over arbitrary constants is generalised to a universal fact (the constants become
             variables); a lemma whose shape is  v = P[s]  is a new SURJ witness.
A derivation of  c1 = c2  for two distinct arbitrary constants proves  forall x y, x = y  in every finite model.
Nothing here uses finiteness except SURJ/LAYER, and every SURJ/LAYER pattern is checked syntactically.

THE ENGINE: an e-graph with proof forest (explanations), congruence closure, e-matching rewrites (the law in the
shrinking direction T -> x, lemmas in every direction their variables allow), expansion instances of the law at a
pool of small ground terms, cancellation by the injective patterns, lemma harvest by generalisation, and goal
lemmas proposed from outside (the LoRA).  Every merge carries its reason; a success is turned into a CERTIFICATE
(instances and cancellations in order, lemmas with their own proofs) that an INDEPENDENT checker (a naive ground
congruence closure written separately in this file, class Ground) re-verifies, and that the Lean emitter turns into
a Lean 4 + Mathlib proof of
    theorem no_nontrivial_finite (M : Type) [Mul M] [Finite M] (h : forall x y z w : M, x = ...) : forall a b : M, a = b

Human-written machinery (credit, INVARIANTS A1): this calculus, the engine, its heuristics and the certificate
format were written by the E3 agent; the LoRA only proposes lemma statements (key steps) to the engine.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import class_key, parse_law, show, show_law, canon, mirror

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "E3"

CONG = ("cong",)


def is_var(t) -> bool:
    return isinstance(t, int)


def held_out(law_text: str) -> bool:
    """the swarm's HELD-OUT RULE (shared convention)"""
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def tvars(t, acc=None) -> set:
    acc = set() if acc is None else acc
    if is_var(t):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def tsize(t) -> int:
    return 1 if is_var(t) else tsize(t[0]) + tsize(t[1])


# ===================================================================== injective patterns (SURJ and LAYER)
HOLE = -1
INNER = [0]          # the INNER rule switch (a setting; recorded with every run through DEFAULTS["inner"])


def subst_hole(p, u):
    if is_var(p):
        return u if p == HOLE else p
    return (subst_hole(p[0], u), subst_hole(p[1], u))


def pat_key(p) -> str:
    """a key of a pattern up to renaming of its parameter variables"""
    names = {}

    def go(t):
        if is_var(t):
            if t == HOLE:
                return "_"
            if t not in names:
                names[t] = "v%d" % len(names)
            return names[t]
        return "(" + go(t[0]) + "*" + go(t[1]) + ")"
    return go(p)


def positions_of(t, s, p=()):
    """positions (paths) of the subterm s in t"""
    if t == s:
        yield p
        return
    if not is_var(t):
        yield from positions_of(t[0], s, p + (0,))
        yield from positions_of(t[1], s, p + (1,))


def replace_at(t, paths, u):
    if () in paths:
        return u
    if is_var(t):
        return t
    l = [p[1:] for p in paths if p[0] == 0]
    r = [p[1:] for p in paths if p[0] == 1]
    return (replace_at(t[0], l, u) if l else t[0], replace_at(t[1], r, u) if r else t[1])


def subterms(t, acc=None):
    acc = [] if acc is None else acc
    acc.append(t)
    if not is_var(t):
        subterms(t[0], acc)
        subterms(t[1], acc)
    return acc


def witness_patterns(v: int, rhs, max_layers: int = 12):
    """the injective patterns given by a fact  v = rhs  (v a variable).
    Returns a list of dicts {kind, pattern, ...}:
      surj  : pattern P with all occurrences of a subterm s replaced by the hole, v not in vars(P without holes)
      layer : one-level translation  (q * _) or (_ * q)  of the single-hole chain (LAYER rule)
    """
    out, seen = [], set()
    if v not in tvars(rhs):
        return out          # v = t(other vars): the law collapses by plain congruence; no pattern needed
    # SURJ: every subterm s of rhs that contains v and whose removal leaves a v-free remainder
    for s in {x for x in subterms(rhs) if v in tvars(x)}:
        paths = list(positions_of(rhs, s))
        P = replace_at(rhs, paths, HOLE)
        if v in tvars(P):
            continue
        if P == HOLE:
            continue        # identity map: nothing to cancel
        k = pat_key(P)
        if k not in seen:
            seen.add(k)
            out.append({"kind": "surj", "pattern": P, "s": s})
    # INNER (when enabled): for v = P[s] with s != v, the map v -> s has the left inverse P, so it is one-to-one
    # (no finiteness needed); if v occurs once in s, s is a chain of translations, and by finiteness every one of
    # them is bijective (the LAYER argument applied to the bijection s).
    if INNER[0]:
        for w in list(out):
            s = w["s"]
            if s == v:
                continue
            Q = replace_at(s, list(positions_of(s, v)), HOLE)
            k = pat_key(Q)
            if k not in seen:
                seen.add(k)
                out.append({"kind": "inner", "pattern": Q, "s": s})
            if sum(1 for _ in positions_of(s, v)) == 1:
                t, depth = s, 0
                while not is_var(t):
                    a, b = t
                    if v in tvars(b):
                        P2, t = (a, HOLE), b
                    else:
                        P2, t = (HOLE, b), a
                    depth += 1
                    k = pat_key(P2)
                    if k not in seen:
                        seen.add(k)
                        out.append({"kind": "ilayer", "pattern": P2, "s": s, "depth": depth})
    # LAYER: walk down the single-hole chain while the off-path sibling is v-free
    t, depth = rhs, 0
    while not is_var(t) and depth < max_layers:
        a, b = t
        va, vb = v in tvars(a), v in tvars(b)
        if va and vb:
            break
        if not va and vb:
            P = (a, HOLE)
            t = b
        elif va and not vb:
            P = (HOLE, b)
            t = a
        else:
            break
        depth += 1
        k = pat_key(P)
        if k not in seen:
            seen.add(k)
            out.append({"kind": "layer", "pattern": P, "depth": depth})
    return out


def fact_witnesses(lhs, rhs):
    """injective patterns from a fact lhs = rhs (either side a variable)"""
    out = []
    if is_var(lhs) and not is_var(rhs):
        out += witness_patterns(lhs, rhs)
    if is_var(rhs) and not is_var(lhs):
        out += witness_patterns(rhs, lhs)
    return out


# ===================================================================== the e-graph with explanations
class EGraph:
    """concrete ids: every id denotes one concrete ground term (node = ('k', name) or ('*', id_left, id_right) with
    concrete child ids).  Congruent but different concrete nodes get different ids joined by a CONG edge in the
    proof forest.  Union-find classes over ids."""

    def __init__(self):
        self.uf = []
        self.node = []
        self.size = []
        self.cmemo = {}          # concrete node -> id
        self.memo = {}           # canonical node -> id
        self.members = {}        # root -> [ids]
        self.parents = {}        # root -> [ids whose node has a child in the class]
        self.best = {}           # root -> id of a smallest concrete term in the class
        self.pf = []             # proof forest edge: (other id, reason) or None
        self.pending = []
        self.n_unions = 0
        self.leaves = []         # leaf reasons, in creation order: dicts
        self.consts = {}
        self.work = 0            # deterministic work counter: ids created + matching steps (the budget unit)
        self.match_stop = float("inf")   # e-matching stops (yields nothing more) once work passes this mark

    # ---------------------------------------------------------------- basics
    def find(self, i):
        uf = self.uf
        r = i
        while uf[r] != r:
            r = uf[r]
        while uf[i] != r:
            uf[i], i = r, uf[i]
        return r

    def canon(self, nd):
        if nd[0] == "*":
            return ("*", self.find(nd[1]), self.find(nd[2]))
        return nd

    def _new(self, nd):
        i = len(self.uf)
        self.work += 10
        self.uf.append(i)
        self.node.append(nd)
        self.pf.append(None)
        self.size.append(1 if nd[0] == "k" else self.size[nd[1]] + self.size[nd[2]])
        self.cmemo[nd] = i
        self.members[i] = [i]
        self.parents[i] = []
        self.best[i] = i
        if nd[0] == "*":
            self.parents[self.find(nd[1])].append(i)
            if self.find(nd[2]) != self.find(nd[1]):
                self.parents[self.find(nd[2])].append(i)
        return i

    def add(self, nd):
        i = self.cmemo.get(nd)
        if i is not None:
            return i
        cn = self.canon(nd)
        j = self.memo.get(cn)
        i = self._new(nd)
        if j is None:
            self.memo[cn] = i
        else:
            self._union(i, j, CONG)
        return i

    def const(self, name):
        if name not in self.consts:
            self.consts[name] = self.add(("k", name))
        return self.consts[name]

    def mul(self, a, b):
        return self.add(("*", a, b))

    def add_term(self, t, env):
        """t: a law-style term (ints are variables looked up in env: var -> id)"""
        if is_var(t):
            return env[t]
        return self.mul(self.add_term(t[0], env), self.add_term(t[1], env))

    def term(self, i, names=None):
        nd = self.node[i]
        if nd[0] == "k":
            return nd[1]
        return (self.term(nd[1]), self.term(nd[2]))

    # ---------------------------------------------------------------- union and proof forest
    def _reroot(self, i):
        path = []
        cur = i
        while cur is not None:
            p = self.pf[cur]
            path.append((cur, p))
            cur = p[0] if p else None
        self.pf[i] = None
        for u, p in path:
            if p is None:
                break
            v, r = p
            self.pf[v] = (u, r)

    def _union(self, i, j, reason):
        ri, rj = self.find(i), self.find(j)
        if ri == rj:
            return False
        self._reroot(i)
        self.pf[i] = (j, reason)
        if len(self.members[ri]) > len(self.members[rj]):
            ri, rj = rj, ri
        self.uf[ri] = rj
        self.members[rj].extend(self.members.pop(ri))
        self.parents[rj].extend(self.parents.pop(ri))
        bi, bj = self.best.pop(ri), self.best[rj]
        if self.size[bi] < self.size[bj]:
            self.best[rj] = bi
        self.pending.append(rj)
        self.n_unions += 1
        return True

    def union_leaf(self, i, j, leaf: dict):
        """merge two ids for a leaf reason (instance or cancellation); returns True if the classes were different"""
        if self.find(i) == self.find(j):
            return False
        leaf["seq"] = len(self.leaves)
        self.leaves.append(leaf)
        return self._union(i, j, ("leaf", leaf["seq"]))

    def rebuild(self):
        while self.pending:
            todo = {self.find(x) for x in self.pending}
            self.pending = []
            for r in todo:
                r = self.find(r)
                if r not in self.parents:
                    continue
                ps = list(dict.fromkeys(self.parents[r]))
                self.parents[r] = ps            # deduplicated; unions below extend the surviving root's list
                self.work += len(ps)
                for p in list(ps):
                    cn = self.canon(self.node[p])
                    q = self.memo.get(cn)
                    if q is None:
                        self.memo[cn] = p
                    elif self.find(q) != self.find(p):
                        self._union(p, q, CONG)

    # ---------------------------------------------------------------- explanations
    def _root_path(self, i):
        out = [i]
        while self.pf[i] is not None:
            i = self.pf[i][0]
            out.append(i)
        return out

    def explain(self, i, j, acc: set, seen: set):
        """adds to acc the sequence numbers of the leaf reasons that justify id i == id j"""
        stack = [(i, j)]
        while stack:
            i, j = stack.pop()
            if i == j:
                continue
            key = (i, j) if i < j else (j, i)
            if key in seen:
                continue
            seen.add(key)
            pi = self._root_path(i)
            pj = self._root_path(j)
            pos = {x: k for k, x in enumerate(pj)}
            ki = kj = None
            for k, x in enumerate(pi):
                if x in pos:
                    ki, kj = k, pos[x]
                    break
            if ki is None:
                raise ValueError("explain: ids are not equal")
            self.work += len(pi) + len(pj)
            for path, n in ((pi, ki), (pj, kj)):
                for t in range(n):
                    u = path[t]
                    v, r = self.pf[u]
                    if r is CONG:
                        nu, nv = self.node[u], self.node[v]
                        stack.append((nu[1], nv[1]))
                        stack.append((nu[2], nv[2]))
                    else:
                        acc.add(r[1])

    def closure(self, seqs: set) -> list:
        """all leaves needed (premises of cancellations included), in creation order"""
        out, todo = set(), list(seqs)
        while todo:
            s = todo.pop()
            if s in out:
                continue
            out.add(s)
            todo.extend(self.leaves[s].get("premise", ()))
        return sorted(out)

    # ---------------------------------------------------------------- e-matching
    def class_products(self, r, cache):
        r = self.find(r)
        v = cache.get(r)
        if v is None:
            v = set()
            find = self.find
            node = self.node
            for i in self.members[r]:
                nd = node[i]
                if nd[0] == "*":
                    v.add((find(nd[1]), find(nd[2])))
            v = list(v)
            cache[r] = v
        return v

    def canmatch(self, pat, r, cache):
        """structural pre-test (variables ignored): can pat match class r?  memoised per cache (keyed by the
        pattern object's id: patterns are long-lived tuples)"""
        if type(pat) is int:
            return True
        key = (id(pat), r)
        v = cache.get(key)
        if v is None:
            if self.work > self.match_stop:
                return False
            v = False
            p0, p1 = pat
            for a, b in self.class_products(r, cache):
                self.work += 1
                if self.canmatch(p0, a, cache) and self.canmatch(p1, b, cache):
                    v = True
                    break
            cache[key] = v
        return v

    def ematch(self, pat, r, theta, cache):
        """yields substitutions var -> class root extending theta with pat matching class r (a cache that went stale
        through unions only loses matches: classes only grow)"""
        r = self.find(r)
        self.work += 1
        if self.work > self.match_stop:
            return
        if type(pat) is int:
            if pat in theta:
                if self.find(theta[pat]) == r:
                    yield theta
            else:
                t2 = dict(theta)
                t2[pat] = r
                yield t2
            return
        if not self.canmatch(pat, r, cache):
            return
        p0, p1 = pat
        for a, b in list(self.class_products(r, cache)):
            if not (self.canmatch(p0, a, cache) and self.canmatch(p1, b, cache)):
                continue
            for t1 in self.ematch(p0, a, theta, cache):
                yield from self.ematch(p1, b, t1, cache)

    def roots(self):
        return [r for r in self.members]


# ===================================================================== the prover
class Fact:
    def __init__(self, fid, lhs, rhs, origin, proof=None, consts=None):
        self.id, self.lhs, self.rhs, self.origin = fid, lhs, rhs, origin
        self.proof = proof            # for lemmas: dict (certificate fragment)
        self.consts = consts          # for lemmas: constant names in variable order
        self.vars = sorted(tvars(lhs) | tvars(rhs))

    def text(self):
        return show(self.lhs) + " = " + show(self.rhs)


class Inj:
    def __init__(self, iid, pattern, kind, fact, info):
        self.id, self.pattern, self.kind, self.fact, self.info = iid, pattern, kind, fact, info
        self.params = sorted(tvars(pattern) - {HOLE})
        self.single = sum(1 for _ in positions_of(pattern, HOLE)) == 1
        # one-level translations get the fast cancellation path
        self.side = None
        if not is_var(pattern) and pattern[1] == HOLE and HOLE not in tvars(pattern[0]):
            self.side = ("L", pattern[0])
        elif not is_var(pattern) and pattern[0] == HOLE and HOLE not in tvars(pattern[1]):
            self.side = ("R", pattern[1])


CONST_NAMES = "abcdefghijklmnop"


def gen_term(t, consts_of: dict):
    """a ground term (nested tuples of constant names) -> law-style term with variables; consts_of: name -> var"""
    if isinstance(t, str):
        if t not in consts_of:
            consts_of[t] = len(consts_of)
        return consts_of[t]
    return (gen_term(t[0], consts_of), gen_term(t[1], consts_of))


def gshow(t) -> str:
    if isinstance(t, str):
        return t
    a = gshow(t[0])
    b = gshow(t[1])
    if not isinstance(t[0], str):
        a = "(" + a + ")"
    if not isinstance(t[1], str):
        b = "(" + b + ")"
    return a + "*" + b


def gparse(s: str):
    """parse a ground term over constant names (single letters, or letters+digits)"""
    toks = []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch in "()*":
            toks.append(ch)
            i += 1
        elif ch.isalpha():
            j = i + 1
            while j < len(s) and s[j].isdigit():
                j += 1
            toks.append(s[i:j])
            i = j
        else:
            raise ValueError("bad char %r" % ch)
    pos = [0]

    def atom():
        tk = toks[pos[0]]
        if tk == "(":
            pos[0] += 1
            t = expr()
            assert toks[pos[0]] == ")"
            pos[0] += 1
            return t
        pos[0] += 1
        return tk

    def expr():
        t = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())
        return t
    t = expr()
    assert pos[0] == len(toks)
    return t


class Prover:
    """budgeted search for a finite-collapse derivation of one law.

    settings (all fixed in DEFAULTS; a run records them):
      node_budget   stop when the e-graph has this many ids (the matched-budget unit)
      consts        number of arbitrary constants in the main e-graph
      pool_depth    expansion instances of the law use all assignments of its variables from the pool:
                    constants, and products of constants when pool_depth >= 1
      rounds        saturation rounds
      harvest       lemmas harvested per round (smallest first)
    """

    def __init__(self, law_text, settings=None, hints=None, log=None):
        self.S = dict(DEFAULTS)
        self.S.update(settings or {})
        INNER[0] = int(self.S["inner"])
        self.law_text = law_text
        L = parse_law(law_text)
        self.L = L
        self.eg = EGraph()
        self.facts = []
        self.injs = []
        self.inj_keys = set()
        self.fact_keys = set()
        self.log = log or (lambda *a: None)
        self.t0 = time.perf_counter()
        self.add_fact(L[0], L[1], "law")
        self.cnames = [CONST_NAMES[i] for i in range(self.S["consts"])]
        self.cids = [self.eg.const(c) for c in self.cnames]
        self.hints = []          # goal lemmas from outside: dicts {text, lhs_id, rhs_id, consts, proved}
        for h in (hints or []):
            self.add_hint(h)
        self.result = None
        self.stats = {"rounds": 0, "lemmas": 0, "cancels": 0, "inst": 0, "hints_proved": 0}

    # ------------------------------------------------------------ facts and patterns
    def add_fact(self, lhs, rhs, origin, proof=None, consts=None, force=False):
        lhs, rhs = canon(lhs, rhs)
        k = show_law(min(canon(lhs, rhs), canon(rhs, lhs), key=show_law))
        if k in self.fact_keys and not force:
            return None
        self.fact_keys.add(k)
        f = Fact(len(self.facts), lhs, rhs, origin, proof, consts)
        self.facts.append(f)
        for w in fact_witnesses(lhs, rhs):
            pk = pat_key(w["pattern"])
            if pk in self.inj_keys:
                continue
            self.inj_keys.add(pk)
            info = {k2: v for k2, v in w.items() if k2 not in ("pattern", "kind")}
            self.injs.append(Inj(len(self.injs), w["pattern"], w["kind"], f.id, info))
        return f

    def add_hint(self, text):
        """a proposed lemma (equation over variables x y z w ...): becomes a goal; proved -> a fact"""
        try:
            lhs, rhs = parse_law(text)
        except Exception:
            return False
        vs = sorted(tvars(lhs) | tvars(rhs))
        if len(vs) > 6 or tsize(lhs) + tsize(rhs) > 24:
            return False
        names = ["h%d" % (len(self.hints) * 8 + i) for i in range(len(vs))]
        env = {v: self.eg.const(n) for v, n in zip(vs, names)}
        li = self.eg.add_term(lhs, env)
        ri = self.eg.add_term(rhs, env)
        self.hints.append({"text": text, "lhs": lhs, "rhs": rhs, "li": li, "ri": ri, "names": names, "proved": False})
        return True

    # ------------------------------------------------------------ instances
    def instance(self, f: Fact, env_ids: dict):
        """add the instance of fact f under var -> id, merge its sides"""
        eg = self.eg
        li = eg.add_term(f.lhs, env_ids)
        ri = eg.add_term(f.rhs, env_ids)
        if eg.find(li) == eg.find(ri):
            return False
        theta = {v: env_ids[v] for v in f.vars}
        self.stats["inst"] += 1
        return eg.union_leaf(li, ri, {"kind": "inst", "fact": f.id, "theta": theta, "li": li, "ri": ri})

    def rewrite_matches(self, f: Fact, cache, limit):
        """instances of f found by e-matching one side (a non-variable side); variables of the other side that the
        matched side does not bind are set to the first constant (any value gives a valid instance)."""
        eg = self.eg
        out = []
        if f.id == 0 and not self.S["law_rewrite"]:
            return out
        sides = [s for s in (f.rhs, f.lhs) if not is_var(s)]
        c0 = self.cids[0]
        w0 = eg.work
        cap = self.S["match_work"]
        eg.match_stop = w0 + cap
        try:
            for side in sides:
                for r in list(eg.members):
                    if eg.work - w0 > cap:
                        return out
                    for th in eg.ematch(side, r, {}, cache):
                        env = {v: eg.best[th[v]] for v in th}
                        for v in f.vars:
                            if v not in env:
                                env[v] = c0
                        out.append(env)
                        if len(out) >= limit or eg.work - w0 > cap:
                            return out
            return out
        finally:
            eg.match_stop = float("inf")

    # ------------------------------------------------------------ cancellation
    def cancel_pass(self, cache):
        """apply every injective pattern once over the e-graph; returns the number of merges"""
        eg = self.eg
        n = 0
        trans_L = [j for j in self.injs if j.side and j.side[0] == "L"]
        trans_R = [j for j in self.injs if j.side and j.side[0] == "R"]
        # single-hole patterns are compositions of LAYER translations (cancelled one level at a time)
        multi = [j for j in self.injs if not j.side and not j.single]
        if trans_L or trans_R:
            for r in list(eg.members):
                if r not in eg.members:
                    continue
                if self.over_budget():
                    return n
                prods = {}
                for i in eg.members[r]:
                    nd = eg.node[i]
                    if nd[0] == "*":
                        prods.setdefault((eg.find(nd[1]), eg.find(nd[2])), i)
                if len(prods) < 2:
                    continue
                for side, pats in (("L", trans_L), ("R", trans_R)):
                    if not pats:
                        continue
                    groups = {}
                    for (a, b), i in prods.items():
                        k, other = (a, b) if side == "L" else (b, a)
                        groups.setdefault(k, {}).setdefault(other, i)
                    for k, others in groups.items():
                        if len(others) < 2:
                            continue
                        if self.over_budget():
                            return n
                        jpat = None
                        for j in pats:
                            q = j.side[1]
                            eg.match_stop = eg.work + 2000
                            th = next(eg.ematch(q, k, {}, cache), None)
                            eg.match_stop = float("inf")
                            if th is not None:
                                jpat = (j, th)
                                break
                        if jpat is None:
                            continue
                        j, th = jpat
                        ids = list(others.values())
                        first = ids[0]
                        for i2 in ids[1:]:
                            if self._cancel(j, th, first, i2, side):
                                n += 1
        for j in multi:
            if self.over_budget():
                return n
            cache = {}
            P = j.pattern
            hv = max([v for v in tvars(P) if v != HOLE] + [0]) + 1      # the hole as a fresh pattern variable
            Pv = subst_hole(P, hv)
            groups = {}
            w0 = eg.work
            eg.match_stop = w0 + self.S["match_work"]
            for r in list(eg.members):
                if r not in eg.members:
                    continue
                if eg.work - w0 > self.S["match_work"]:
                    break
                for th in eg.ematch(Pv, r, {}, cache):
                    key = (eg.find(r),) + tuple(eg.find(th[v]) for v in j.params)
                    groups.setdefault(key, {}).setdefault(eg.find(th[hv]), th)
                    if len(groups) > 20000 or eg.work - w0 > self.S["match_work"]:
                        break
            eg.match_stop = float("inf")
            for key, by_u in groups.items():
                if len(by_u) < 2:
                    continue
                if self.over_budget():
                    return n
                ths = list(by_u.values())
                for th2 in ths[1:]:
                    if self._cancel_multi(j, ths[0], th2, hv):
                        n += 1
        if n:
            self.stats["cancels"] += n
        return n

    def _cancel(self, j, th, i1, i2, side):
        """i1, i2: product ids in one class with the same left (L) or right (R) child class matching j's parameter"""
        eg = self.eg
        n1, n2 = eg.node[i1], eg.node[i2]
        if side == "L":
            k1, u1, k2, u2 = n1[1], n1[2], n2[1], n2[2]
        else:
            k1, u1, k2, u2 = n1[2], n1[1], n2[2], n2[1]
        if eg.find(u1) == eg.find(u2):
            return False
        # concrete parameter term: the pattern q instantiated at the best ids of the matched classes
        q = j.side[1]
        env = {v: eg.best[eg.find(th[v])] for v in th}
        qi = eg.add_term(q, env)
        t1 = eg.mul(qi, u1) if side == "L" else eg.mul(u1, qi)
        t2 = eg.mul(qi, u2) if side == "L" else eg.mul(u2, qi)
        eg.rebuild()
        if eg.find(t1) != eg.find(t2) or eg.find(u1) == eg.find(u2):
            return False
        acc, seen = set(), set()
        eg.explain(t1, t2, acc, seen)
        theta = {v: env[v] for v in j.params}
        return eg.union_leaf(u1, u2, {"kind": "cancel", "inj": j.id, "theta": theta, "u1": u1, "u2": u2,
                                      "premise": sorted(acc)})

    def _cancel_multi(self, j, th1, th2, hv):
        eg = self.eg
        u1, u2 = eg.best[eg.find(th1[hv])], eg.best[eg.find(th2[hv])]
        if eg.find(u1) == eg.find(u2):
            return False
        env = {v: eg.best[eg.find(th1[v])] for v in j.params}
        P = j.pattern
        e1 = dict(env)
        e1[HOLE] = u1
        e2 = dict(env)
        e2[HOLE] = u2
        t1 = eg.add_term(P, e1)
        t2 = eg.add_term(P, e2)
        eg.rebuild()
        if eg.find(t1) != eg.find(t2):
            return False
        acc, seen = set(), set()
        eg.explain(t1, t2, acc, seen)
        return eg.union_leaf(u1, u2, {"kind": "cancel", "inj": j.id, "theta": env, "u1": u1, "u2": u2,
                                      "premise": sorted(acc)})

    # ------------------------------------------------------------ goals
    def check_goal(self):
        eg = self.eg
        cl = {}
        for c, i in zip(self.cnames, self.cids):
            r = eg.find(i)
            if r in cl:
                return (cl[r], c)
            cl[r] = c
        return None

    def check_hints(self):
        eg = self.eg
        for h in self.hints:
            if not h["proved"] and eg.find(h["li"]) == eg.find(h["ri"]):
                acc, seen = set(), set()
                eg.explain(h["li"], h["ri"], acc, seen)
                h["proved"] = True
                h["leaves"] = sorted(acc)
                self.stats["hints_proved"] += 1
                f = self.add_fact(h["lhs"], h["rhs"], "hint", proof={"pair": (h["li"], h["ri"]), "leaves": sorted(acc)})
                if f is not None:
                    f.pair = (h["li"], h["ri"])
                    f.names = h["names"]

    def collapse_check(self):
        """a class holding a constant c and a term without c: c = t(others) for all c -> the law is trivial.  Returns
        (c id, id of a c-free term in the same class) or None.  Fixpoint over classes: a class is c-free if it holds
        another constant or a product of two c-free classes; the witness term is built from the c-free children."""
        eg = self.eg
        # reverse index once: child class -> products (parent class, left class, right class)
        rev = {}
        for r, mem in eg.members.items():
            seen_nd = set()
            for m in mem:
                nd = eg.node[m]
                if nd[0] != "*":
                    continue
                a, b = eg.find(nd[1]), eg.find(nd[2])
                if (a, b) in seen_nd:
                    continue
                seen_nd.add((a, b))
                rev.setdefault(a, []).append((r, a, b))
                if b != a:
                    rev.setdefault(b, []).append((r, a, b))
        for c, i in zip(self.cnames, self.cids):
            if self.over_budget():
                return None
            free = {}
            work = []
            for d, j in self.eg.consts.items():
                if d != c:
                    x = eg.find(j)
                    if x not in free:
                        free[x] = j
                        work.append(x)
            target = eg.find(i)
            while work and target not in free:
                x = work.pop()
                for r, a, b in rev.get(x, ()):
                    if r in free:
                        continue
                    fa, fb = free.get(a), free.get(b)
                    if fa is not None and fb is not None:
                        free[r] = ("pair", fa, fb)
                        work.append(r)
            w = free.get(target)
            if w is None:
                continue
            count = [0]

            def build(x):
                if isinstance(x, int):
                    return x
                count[0] += 1
                if count[0] > 300:
                    raise RecursionError("witness too large")
                return eg.mul(build(x[1]), build(x[2]))
            try:
                t = build(w)
            except RecursionError:
                continue
            eg.rebuild()
            if eg.find(t) == eg.find(i):
                return (i, t)
        return None

    # ------------------------------------------------------------ lemma harvest
    def harvest(self, k):
        """generalise small equalities over the constants into lemmas (a few per round)."""
        eg = self.eg
        cands = []
        for r, mem in list(eg.members.items()):
            if len(mem) < 2:
                continue
            small = [m for m in mem if eg.size[m] <= self.S["lemma_size"]]
            if len(small) < 2:
                continue
            small.sort(key=lambda m: (eg.size[m], m))
            base = small[0]
            for m in small[1:4]:
                cands.append((eg.size[base] + eg.size[m], base, m))
        cands.sort()
        added = 0
        for _, i, j in cands:
            if added >= k or self.over_budget():
                break
            ti, tj = eg.term(i), eg.term(j)
            if any(n.startswith("h") for n in flat_consts(ti) | flat_consts(tj)):
                continue
            names = {}
            gi, gj = gen_term(ti, names), gen_term(tj, names)
            acc, seen = set(), set()
            eg.explain(i, j, acc, seen)
            f = self.add_fact(gi, gj, "lemma", proof={"pair": (i, j), "leaves": sorted(acc)})
            if f is None:
                continue
            f.pair = (i, j)
            f.names = list(names)
            added += 1
            self.stats["lemmas"] += 1
        return added

    # ------------------------------------------------------------ the search
    def pool(self):
        eg = self.eg
        P = list(self.cids)
        if self.S["pool_depth"] >= 1:
            for a in self.cids[: self.S["pool_pairs"]]:
                for b in self.cids[: self.S["pool_pairs"]]:
                    P.append(eg.mul(a, b))
        return P

    def over_budget(self):
        return (len(self.eg.uf) > self.S["node_budget"] or self.eg.work > self.S["work_budget"] or
                time.perf_counter() - self.t0 > self.S["time_limit"])

    def grow_pool(self, pool, k):
        """add up to k new pool terms: best terms of small classes not yet represented in the pool"""
        eg = self.eg
        have = {eg.find(i) for i in pool}
        cands = []
        for r in eg.members:
            if r in have:
                continue
            b = eg.best[r]
            t = eg.term(b)
            if any(n.startswith("h") for n in flat_consts(t)):
                continue
            cands.append((eg.size[b], b))
        cands.sort()
        new = [b for _, b in cands[:k]]
        return pool + new, new

    def expand(self, pool, new, cap):
        """instances of the law at assignments from the pool that use at least one new pool term"""
        law = self.facts[0]
        nv = len(law.vars)
        newset = set(new)
        n = 0
        order = sorted(pool, key=lambda i: self.eg.size[i])
        for combo in itertools.product(order, repeat=nv):
            if newset and not (newset & set(combo)):
                continue
            self.instance(law, dict(zip(law.vars, combo)))
            n += 1
            if n >= cap or self.over_budget():
                break
        return n

    def expand_hints(self, cap):
        """goal-directed instances: for every open hint, the law at assignments from the hint's own pool (its
        constants and its subterms); this is how a proposed lemma gets proved"""
        eg = self.eg
        law = self.facts[0]
        nv = len(law.vars)
        for h in self.hints:
            if h["proved"] or h.get("expanded"):
                continue
            h["expanded"] = True
            env = {}
            ids = []
            for t in (h["lhs"], h["rhs"]):
                for s in subterms(t):
                    pass
            pool = []
            seen = set()

            def collect(t, envv):
                i = eg.add_term(t, envv)
                if eg.find(i) not in seen:
                    seen.add(eg.find(i))
                    pool.append(i)
                if not is_var(t):
                    collect(t[0], envv)
                    collect(t[1], envv)
            vs = sorted(tvars(h["lhs"]) | tvars(h["rhs"]))
            envv = {v: eg.const(n) for v, n in zip(vs, h["names"])}
            collect(h["lhs"], envv)
            collect(h["rhs"], envv)
            pool.sort(key=lambda i: eg.size[i])
            pool = pool[: self.S["hint_pool"]]
            n = 0
            for combo in itertools.product(pool, repeat=nv):
                self.instance(law, dict(zip(law.vars, combo)))
                n += 1
                if n >= cap or self.over_budget():
                    break

    def expand_layers(self, cap):
        """the LAYER witnesses made concrete: for the chain T1 o ... o Tn of the law, the law at x := T1(..T_{d-1}(m))
        for constants m and constant parameters; cancelling T1..T_{d-1} then gives  m = T_d(...)  (a SURJ witness
        of layer d as a ground equation that the harvest can generalise)"""
        eg = self.eg
        law = self.facts[0]
        if not is_var(law.lhs):
            return
        v = law.lhs
        t = law.rhs
        chain = []
        while not is_var(t):
            a, b = t
            va, vb = v in tvars(a), v in tvars(b)
            if va == vb:
                break
            chain.append((a, "L") if vb else (b, "R"))
            t = b if vb else a
        if len(chain) < 2:
            return
        others = [u for u in law.vars if u != v]
        n = 0
        for d in range(1, len(chain)):
            for combo in itertools.product(self.cids, repeat=len(others)):
                env = dict(zip(others, combo))
                for m in self.cids:
                    cur = m
                    for q, side in reversed(chain[:d]):
                        qi = eg.add_term(q, env)
                        cur = eg.mul(qi, cur) if side == "L" else eg.mul(cur, qi)
                    e2 = dict(env)
                    e2[v] = cur
                    self.instance(law, e2)
                    n += 1
                    if n >= cap or self.over_budget():
                        return

    def run(self):
        eg = self.eg
        S = self.S
        pool, new = list(self.cids), list(self.cids)
        for rnd in range(S["rounds"]):
            self.stats["rounds"] = rnd + 1
            # 1. expansion instances of the law over the pool (lemmas are used through e-matching only)
            if new:
                self.expand(pool, new if rnd > 0 else [], S["inst_cap"])
            if rnd == 0 and S["layer_inst"]:
                self.expand_layers(S["inst_cap"])
            self.expand_hints(S["hint_cap"])
            eg.rebuild()
            # 2. saturation: rewrites by e-matching, cancellation, congruence
            for it in range(S["sat_iters"]):
                cache = {}
                changed = 0
                # newest facts first: the lemmas just harvested or proved are the ones not yet saturated
                for f in sorted(self.facts, key=lambda f: -f.id):
                    if self.over_budget():
                        break
                    for env in self.rewrite_matches(f, cache, S["match_limit"]):
                        if self.instance(f, env):
                            changed += 1
                        if self.over_budget():
                            break
                    if self.over_budget():
                        break
                eg.rebuild()
                cache = {}
                changed += self.cancel_pass(cache)
                eg.rebuild()
                self.check_hints()
                g = self.check_goal()
                if g:
                    return self.finish(g)
                if not changed or self.over_budget():
                    break
            c = self.collapse_check()
            if c:
                return self.finish_collapse(c)
            if self.over_budget():
                break
            # 3. harvest lemmas, grow the pool
            self.harvest(S["harvest"])
            self.check_hints()
            pool, new = self.grow_pool(pool, S["pool_grow"])
        self.result = {"ok": False, "why": "budget" if self.over_budget() else "rounds"}
        return self.result

    # ------------------------------------------------------------ certificates
    def finish(self, g):
        eg = self.eg
        self.stats.setdefault("work_at_goal", eg.work)   # certificate extraction below is not search work
        a, b = self.cids[self.cnames.index(g[0])], self.cids[self.cnames.index(g[1])]
        acc, seen = set(), set()
        eg.explain(a, b, acc, seen)
        cert = self.certificate(a, b, acc)
        self.result = {"ok": True, "goal": g, "cert": cert}
        return self.result

    def finish_collapse(self, c):
        """c = t with c not in t: generalise to the lemma  v = t(others)  and add its instance with v at another
        constant d (the others unchanged): then c = t = d."""
        eg = self.eg
        self.stats["work_at_goal"] = eg.work
        ci, ti = c
        acc, seen = set(), set()
        eg.explain(ci, ti, acc, seen)
        tc = eg.term(ci)
        tt = eg.term(ti)
        names = {}
        gl, gr = gen_term(tc, names), gen_term(tt, names)       # gl is variable 0 (the constant tc)
        f = self.add_fact(gl, gr, "lemma", proof={"pair": (ci, ti), "leaves": sorted(acc)}, force=True)
        f.pair = (ci, ti)
        f.names = list(names)
        assert f.lhs == 0 and canon(gl, gr) == (gl, gr)
        env = {var: eg.const(name) for name, var in names.items()}
        env[0] = next(i for i in self.cids if eg.find(i) != eg.find(ci))
        self.instance(f, env)
        eg.rebuild()
        g = self.check_goal()
        if not g:
            self.result = {"ok": False, "why": "collapse finisher failed"}
            return self.result
        return self.finish(g)

    def certificate(self, a, b, acc):
        """the derivation as data: facts used (lemmas with their own proofs), injective patterns used, steps"""
        eg = self.eg
        need = eg.closure(acc)
        used_facts, used_inj = set(), set()
        lemma_order = []

        def visit_steps(seqs):
            for s in seqs:
                lf = eg.leaves[s]
                if lf["kind"] == "inst":
                    visit_fact(lf["fact"])
                else:
                    j = self.injs[lf["inj"]]
                    used_inj.add(j.id)
                    visit_fact(j.fact)

        def visit_fact(fid):
            if fid in used_facts:
                return
            used_facts.add(fid)
            f = self.facts[fid]
            if f.origin in ("lemma", "hint"):
                visit_steps(eg.closure(set(f.proof["leaves"])))
                lemma_order.append(fid)

        visit_steps(need)

        def steps_of(seqs):
            out = []
            for s in seqs:
                lf = eg.leaves[s]
                if lf["kind"] == "inst":
                    out.append({"inst": lf["fact"], "theta": {show(v): gshow(eg.term(i)) for v, i in lf["theta"].items()}})
                else:
                    out.append({"cancel": lf["inj"], "theta": {show(v): gshow(eg.term(i)) for v, i in lf["theta"].items()},
                                "u1": gshow(eg.term(lf["u1"])), "u2": gshow(eg.term(lf["u2"]))})
            return out

        facts = []
        for fid in sorted(used_facts):
            f = self.facts[fid]
            d = {"id": fid, "origin": f.origin, "eq": f.text()}
            if f.origin in ("lemma", "hint"):
                i, j = f.pair
                d["ground"] = [gshow(eg.term(i)), gshow(eg.term(j))]
                d["names"] = f.names
                d["steps"] = steps_of(eg.closure(set(f.proof["leaves"])))
            facts.append(d)
        injs = []
        for jid in sorted(used_inj):
            j = self.injs[jid]
            injs.append({"id": jid, "kind": j.kind, "fact": j.fact, "pattern": pshow(j.pattern), "info":
                         {k: (show(v) if k == "s" else v) for k, v in j.info.items()}})
        return {"law": self.law_text, "facts": facts, "injs": injs, "lemma_order": lemma_order, "inner": INNER[0],
                "main": {"goal": [gshow(eg.term(a)), gshow(eg.term(b))], "steps": steps_of(need)}}


def flat_consts(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, str):
        acc.add(t)
    else:
        flat_consts(t[0], acc)
        flat_consts(t[1], acc)
    return acc


def pshow(p) -> str:
    """show a pattern; the hole is '_'"""
    if is_var(p):
        return "_" if p == HOLE else show(p)
    a, b = pshow(p[0]), pshow(p[1])
    if not is_var(p[0]):
        a = "(" + a + ")"
    if not is_var(p[1]):
        b = "(" + b + ")"
    return a + "*" + b


DEFAULTS = {
    "node_budget": 20000,
    "work_budget": 2_000_000,
    "time_limit": 60.0,
    "consts": 4,
    "pool_depth": 0,
    "pool_pairs": 2,
    "rounds": 30,
    "sat_iters": 3,
    "match_limit": 4000,
    "harvest": 6,
    "lemma_size": 5,
    "full_pool_vars": 3,
    "inst_cap": 400,
    "pool_grow": 3,
    "law_rewrite": 0,
    "match_work": 30_000,
    "layer_inst": 1,
    "hint_cap": 300,
    "hint_pool": 8,
    "inner": 0,
    "nice": 0,
}


def prove(law_text, settings=None, hints=None):
    p = Prover(law_text, settings, hints)
    t0 = time.perf_counter()
    r = p.run()
    r = dict(r)
    r["secs"] = round(time.perf_counter() - t0, 3)
    r["nodes"] = len(p.eg.uf)
    r["work"] = p.eg.work
    r["stats"] = p.stats
    r["hints"] = [{"text": h["text"], "proved": h["proved"]} for h in p.hints]
    return r


# ===================================================================== independent certificate checker
class Ground:
    """a naive ground congruence closure, written separately from EGraph: terms are nested tuples of constant
    names; every subterm gets a node; merging uses a union-find and a full congruence fixpoint."""

    def __init__(self):
        self.id = {}
        self.terms = []
        self.uf = []

    def node(self, t):
        if t in self.id:
            return self.id[t]
        if not isinstance(t, str):
            self.node(t[0])
            self.node(t[1])
        i = len(self.terms)
        self.id[t] = i
        self.terms.append(t)
        self.uf.append(i)
        return i

    def find(self, i):
        while self.uf[i] != i:
            self.uf[i] = self.uf[self.uf[i]]
            i = self.uf[i]
        return i

    def merge(self, s, t):
        a, b = self.find(self.node(s)), self.find(self.node(t))
        if a != b:
            self.uf[a] = b
        self.close()

    def close(self):
        changed = True
        while changed:
            changed = False
            sig = {}
            for i, t in enumerate(self.terms):
                if isinstance(t, str):
                    continue
                k = (self.find(self.id[t[0]]), self.find(self.id[t[1]]))
                j = sig.get(k)
                if j is None:
                    sig[k] = i
                elif self.find(j) != self.find(i):
                    self.uf[self.find(i)] = self.find(j)
                    changed = True

    def equal(self, s, t):
        a, b = self.node(s), self.node(t)
        self.close()
        return self.find(a) == self.find(b)


def law_term_to_ground(t, theta: dict):
    """law-style term with variable ints -> ground term using theta: var name -> ground term"""
    if is_var(t):
        return theta[show(t)]
    return (law_term_to_ground(t[0], theta), law_term_to_ground(t[1], theta))


def parse_pattern(s: str):
    """pattern text with '_' as the hole and letters as parameter variables -> term with HOLE"""
    s2 = s.replace("_", "HOLEVAR")
    toks = []
    i = 0
    while i < len(s2):
        if s2.startswith("HOLEVAR", i):
            toks.append("_")
            i += 7
        elif s2[i] in "()*":
            toks.append(s2[i])
            i += 1
        elif s2[i].isspace():
            i += 1
        else:
            toks.append(s2[i])
            i += 1
    names = "xyzwuvabcdefghijklmnopqrst"
    pos = [0]

    def atom():
        tk = toks[pos[0]]
        pos[0] += 1
        if tk == "(":
            t = expr()
            assert toks[pos[0]] == ")"
            pos[0] += 1
            return t
        if tk == "_":
            return HOLE
        return names.index(tk)

    def expr():
        t = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())
        return t
    t = expr()
    assert pos[0] == len(toks)
    return t


def check_certificate(cert: dict) -> dict:
    old = INNER[0]
    INNER[0] = int(cert.get("inner", 0))
    try:
        return _check_certificate(cert)
    finally:
        INNER[0] = old


def _check_certificate(cert: dict) -> dict:
    """INDEPENDENT re-verification of a certificate.  Checks:
      every injective pattern: re-derived from its fact by witness_patterns (SURJ / LAYER conditions);
      every lemma: its steps (instances of earlier facts, cancellations by checked patterns with their premise
                   re-proved by ground congruence closure) prove its ground statement; the statement equals the
                   generalisation of the ground pair (constants -> variables);
      main: the steps prove goal[0] = goal[1] for two distinct constants."""
    L = parse_law(cert["law"])
    facts = {0: (L[0], L[1])}
    fact_text = {0: show_law(L)}
    injs = {}
    by_id = {f["id"]: f for f in cert["facts"]}
    # patterns: verify against the fact they cite (the fact must be verified first: lemmas are checked in order)
    pending_inj = {j["id"]: j for j in cert["injs"]}

    def verify_inj(j):
        f = facts.get(j["fact"])
        if f is None:
            return False
        P = parse_pattern(j["pattern"])
        ws = fact_witnesses(f[0], f[1])
        return any(pat_key(w["pattern"]) == pat_key(P) and w["kind"] == j["kind"] for w in ws)

    def run_steps(steps):
        G = Ground()
        for st in steps:
            if "inst" in st:
                fid = st["inst"]
                if fid not in facts:
                    return None, "instance of an unverified fact %s" % fid
                lhs, rhs = facts[fid]
                th = {k: gparse(v) for k, v in st["theta"].items()}
                vs = tvars(lhs) | tvars(rhs)
                if any(show(v) not in th for v in vs):
                    return None, "incomplete substitution"
                G.merge(law_term_to_ground(lhs, th), law_term_to_ground(rhs, th))
            else:
                jid = st["cancel"]
                if jid not in injs:
                    j = pending_inj.get(jid)
                    if j is None or not verify_inj(j):
                        return None, "pattern %s not verified" % jid
                    injs[jid] = parse_pattern(j["pattern"])
                P = injs[jid]
                th = {k: gparse(v) for k, v in st["theta"].items()}
                if any(show(v) not in th for v in tvars(P) - {HOLE}):
                    return None, "incomplete pattern substitution"
                u1, u2 = gparse(st["u1"]), gparse(st["u2"])

                def inst(p, u):
                    if is_var(p):
                        return u if p == HOLE else th[show(p)]
                    return (inst(p[0], u), inst(p[1], u))
                if not G.equal(inst(P, u1), inst(P, u2)):
                    return None, "cancellation premise not derivable"
                G.merge(u1, u2)
        return G, ""

    for fid in cert["lemma_order"]:
        f = by_id[fid]
        G, why = run_steps(f["steps"])
        if G is None:
            return {"ok": False, "why": "lemma %s: %s" % (fid, why)}
        s, t = gparse(f["ground"][0]), gparse(f["ground"][1])
        if not G.equal(s, t):
            return {"ok": False, "why": "lemma %s: statement not derived" % fid}
        names = {}
        gl, gr = gen_term(s, names), gen_term(t, names)
        want = canon(*parse_law(f["eq"]))
        if canon(gl, gr) != want:
            return {"ok": False, "why": "lemma %s: statement is not the generalisation" % fid}
        facts[fid] = want
        fact_text[fid] = f["eq"]
    G, why = run_steps(cert["main"]["steps"])
    if G is None:
        return {"ok": False, "why": "main: " + why}
    a, b = gparse(cert["main"]["goal"][0]), gparse(cert["main"]["goal"][1])
    if not (isinstance(a, str) and isinstance(b, str) and a != b):
        return {"ok": False, "why": "goal is not two distinct constants"}
    if not G.equal(a, b):
        return {"ok": False, "why": "goal not derived"}
    return {"ok": True, "why": ""}


# ===================================================================== Lean 4 + Mathlib emission
LEAN_VAR = "xyzwuvst"


def lean_law_term(t, names):
    """law-style term -> Lean text, fully parenthesised; names: var int -> Lean identifier"""
    if is_var(t):
        return names[t]
    return "(" + lean_law_term(t[0], names) + " * " + lean_law_term(t[1], names) + ")"


def lean_ground(t, cmap):
    if isinstance(t, str):
        return cmap[t]
    return "(" + lean_ground(t[0], cmap) + " * " + lean_ground(t[1], cmap) + ")"


def chain_of(v, rhs):
    """the LAYER chain of a fact v = rhs: [(q, side)] from the root down"""
    out = []
    t = rhs
    while not is_var(t):
        a, b = t
        va, vb = v in tvars(a), v in tvars(b)
        if va == vb:
            break
        out.append((a, "L") if vb else (b, "R"))
        t = b if vb else a
    return out, t


def emit_lean(cert: dict, theorem="no_nontrivial_finite") -> str:
    """Lean 4 + Mathlib text for a certificate (checked first by check_certificate)."""
    L = parse_law(cert["law"])
    law_vars = sorted(tvars(L[0]) | tvars(L[1]))
    facts = {0: L}
    fact_name = {0: "h"}
    for f in cert["facts"]:
        if f["id"] != 0:
            facts[f["id"]] = canon(*parse_law(f["eq"]))
            fact_name[f["id"]] = "lem%d" % f["id"]
    lines = []
    W = lines.append
    vnames = {v: LEAN_VAR[v] if v < len(LEAN_VAR) else "v%d" % v for v in range(16)}
    binders = " ".join(vnames[v] for v in law_vars)
    W("import Mathlib")
    W("")
    W("set_option maxHeartbeats 4000000")
    W("set_option maxRecDepth 10000")
    W("")
    W("/-- generated by p8/proofprop.py (E3, swarm 2026-11-20) from a certificate re-verified by its independent")
    W("    checker; law: %s -/" % cert["law"])
    W("theorem %s (M : Type) [Mul M] [Finite M]" % theorem)
    W("    (h : ∀ %s : M, %s = %s) : ∀ a b : M, a = b := by" % (binders, lean_law_term(L[0], vnames),
                                                              lean_law_term(L[1], vnames)))
    W("  intro a b")
    done_layers = set()
    inj_name = {}

    def fact_args(fid, env):
        """argument list for fact fid: env maps the fact's var ints to Lean texts"""
        lhs, rhs = facts[fid]
        vs = sorted(tvars(lhs) | tvars(rhs))
        return " ".join("(" + env[v] + ")" for v in vs)

    def var_side(fid):
        lhs, rhs = facts[fid]
        if is_var(lhs) and not is_var(rhs) and lhs in tvars(rhs):
            return lhs, rhs, True
        if is_var(rhs) and not is_var(lhs) and rhs in tvars(lhs):
            return rhs, lhs, False
        return None

    def emit_layer(fid, d):
        """lay<fid>_<d> : forall params u1 u2, T_d[u1] = T_d[u2] -> u1 = u2 (needs layers < d)"""
        key = (fid, d)
        if key in done_layers:
            return "lay%d_%d" % key
        for e in range(1, d):
            emit_layer(fid, e)
        v, rhs, lhs_is_var = var_side(fid)
        chain, _ = chain_of(v, rhs)
        q, side = chain[d - 1]
        lhs, r2 = facts[fid]
        allv = sorted(tvars(lhs) | tvars(r2))
        qv = sorted(tvars(q))
        pn = {u: "p" + vnames[u] for u in allv}
        W("  have lay%d_%d : ∀ %s u1 u2 : M, %s = %s → u1 = u2 := by" % (
            fid, d, " ".join(pn[u] for u in qv),
            ("(" + lean_law_term(q, pn) + " * u1)") if side == "L" else ("(u1 * " + lean_law_term(q, pn) + ")"),
            ("(" + lean_law_term(q, pn) + " * u2)") if side == "L" else ("(u2 * " + lean_law_term(q, pn) + ")")))
        if qv:
            W("    intro %s" % " ".join(pn[u] for u in qv))
        Tm = ("(" + lean_law_term(q, pn) + " * u)") if side == "L" else ("(u * " + lean_law_term(q, pn) + ")")
        W("    have hs : Function.Surjective (fun u : M => %s) := by" % Tm)
        W("      intro m")
        # environment: v := C_{<d}[m]; params of q_d: their binders; other variables: m
        env = {}
        for u in allv:
            env[u] = pn[u] if u in qv else "m"
        cur = "m"
        for qq, sd in reversed(chain[: d - 1]):
            qt = lean_law_term(qq, {u: env[u] for u in tvars(qq)} | {})
            cur = "(" + qt + " * " + cur + ")" if sd == "L" else "(" + cur + " * " + qt + ")"
        env_v = dict(env)
        env_v[v] = cur
        # W = the subterm of the instance at layer d's hole
        sub = rhs
        for _, sd in chain[:d]:
            sub = sub[1] if sd == "L" else sub[0]
        Wt = lean_law_term(sub, env_v)
        W("      refine ⟨%s, ?_⟩" % Wt)
        W("      show %s = m" % (("(" + lean_law_term(q, env) + " * " + Wt + ")") if side == "L"
                                  else ("(" + Wt + " * " + lean_law_term(q, env) + ")")))
        for e in range(d - 1, 0, -1):
            qe = chain[e - 1][0]
            W("      apply lay%d_%d %s" % (fid, e, " ".join("(" + env[u] + ")" for u in sorted(tvars(qe)))))
        inst = "%s %s" % (fact_name[fid], fact_args(fid, env_v))
        W("      exact (%s)%s" % (inst, ".symm" if lhs_is_var else ""))
        W("    have hi := Finite.injective_iff_surjective.mpr hs")
        W("    intro u1 u2 e")
        W("    exact hi e")
        done_layers.add(key)
        return "lay%d_%d" % key

    def emit_surj(j):
        fid = j["fact"]
        P = parse_pattern(j["pattern"])
        v, rhs, lhs_is_var = var_side(fid)
        # find the hole term s: the subterm of rhs at the hole positions
        hp = list(positions_of(P, HOLE))
        s = rhs
        for k in hp[0]:
            s = s[k]
        # the pattern's variables are named as in the certificate (x, y, ...); map them onto the fact's variables
        # by matching P against rhs
        theta = {}

        def match(p, t):
            if is_var(p):
                if p == HOLE:
                    return True
                if p in theta:
                    return theta[p] == t
                theta[p] = t
                return True
            if is_var(t):
                return False
            return match(p[0], t[0]) and match(p[1], t[1])
        assert match(P, rhs)
        lhs, r2 = facts[fid]
        allv = sorted(tvars(lhs) | tvars(r2))
        pn = {u: "p" + vnames[u] for u in allv}
        Pf = replace_at(rhs, hp, HOLE)               # the pattern in the fact's own variables
        pv = sorted(tvars(Pf) - {HOLE})
        name = "inj%d" % j["id"]

        def P_at(u):
            return lean_law_term(subst_hole(Pf, -2), {**pn, -2: u})
        W("  have %s : ∀ %s u1 u2 : M, %s = %s → u1 = u2 := by" % (name, " ".join(pn[u] for u in pv),
                                                                  P_at("u1"), P_at("u2")))
        if pv:
            W("    intro %s" % " ".join(pn[u] for u in pv))
        W("    have hs : Function.Surjective (fun u : M => %s) := by" % P_at("u"))
        W("      intro m")
        env = {u: (pn[u] if u in pv else "m") for u in allv}
        env[v] = "m"
        W("      exact ⟨%s, (%s %s)%s⟩" % (lean_law_term(s, env), fact_name[fid], fact_args(fid, env),
                                           ".symm" if lhs_is_var else ""))
        W("    have hi := Finite.injective_iff_surjective.mpr hs")
        W("    intro u1 u2 e")
        W("    exact hi e")
        # the pattern's own parameter order (certificate names) -> the fact's variables
        order = [theta[p] for p in sorted(tvars(P) - {HOLE})]
        return name, P, theta, pv

    pat_info = {}
    inner_done = {}

    def emit_inner(fid, s):
        """inn : forall params u1 u2, s[v:=u1] = s[v:=u2] -> u1 = u2 (left inverse P: no finiteness)"""
        key = (fid, str(s))
        if key in inner_done:
            return inner_done[key]
        v, rhs, lhs_is_var = var_side(fid)
        Q = replace_at(s, list(positions_of(s, v)), HOLE)
        lhs, r2 = facts[fid]
        allv = sorted(tvars(lhs) | tvars(r2))
        pn = {u: "p" + vnames[u] for u in allv}
        qv = sorted(tvars(Q) - {HOLE})
        name = "inn%d_%d" % (fid, len(inner_done))

        def Q_at(u):
            return lean_law_term(subst_hole(Q, -2), {**pn, -2: u})
        W("  have %s : ∀ %s u1 u2 : M, %s = %s → u1 = u2 := by" % (name, " ".join(pn[u] for u in qv),
                                                                  Q_at("u1"), Q_at("u2")))
        W("    intro %s u1 u2 e" % " ".join(pn[u] for u in qv))
        env1 = {u: (pn[u] if u in qv else "u1") for u in allv}
        env1[v] = "u1"
        env2 = dict(env1)
        env2[v] = "u2"
        W("    have e1 := %s %s" % (fact_name[fid], fact_args(fid, env1)))
        W("    have e2 := %s %s" % (fact_name[fid], fact_args(fid, env2)))
        W("    grind")
        inner_done[key] = (name, Q, qv)
        return inner_done[key]

    ilayer_done = {}

    def emit_ilayer(fid, s, d):
        key = (fid, str(s), d)
        if key in ilayer_done:
            return ilayer_done[key]
        for e in range(1, d):
            emit_ilayer(fid, s, e)
        iname, Q, qv_s = emit_inner(fid, s)
        v, rhs, lhs_is_var = var_side(fid)
        chain, _ = chain_of(v, s)
        q, side = chain[d - 1]
        lhs, r2 = facts[fid]
        allv = sorted(tvars(lhs) | tvars(r2))
        pn = {u: "p" + vnames[u] for u in allv}
        qv = sorted(tvars(q))
        name = iname.replace("inn", "ilay") + "_%d" % d
        ilayer_done[key] = name

        def T(qq, sd, inner, envq):
            qt = lean_law_term(qq, envq)
            return "(" + qt + " * " + inner + ")" if sd == "L" else "(" + inner + " * " + qt + ")"
        W("  have %s : ∀ %s u1 u2 : M, %s = %s → u1 = u2 := by" % (name, " ".join(pn[u] for u in qv),
                                                                  T(q, side, "u1", pn), T(q, side, "u2", pn)))
        if qv:
            W("    intro %s" % " ".join(pn[u] for u in qv))
        W("    have hs : Function.Surjective (fun u : M => %s) := by" % T(q, side, "u", pn))
        W("      intro m")
        env = {u: (pn[u] if u in qv else "m") for u in allv}
        W("      have hC : Function.Injective (fun u : M => %s) := fun u1 u2 e => %s %s u1 u2 e" % (
            lean_law_term(subst_hole(Q, -2), {**env, -2: "u"}), iname, " ".join("(" + env[u] + ")" for u in qv_s)))
        cout = "m"
        for qq, sd in reversed(chain[: d - 1]):
            cout = T(qq, sd, cout, env)
        W("      obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hC) %s" % cout)
        cin = "w"
        for qq, sd in reversed(chain[d:]):
            cin = T(qq, sd, cin, env)
        W("      refine ⟨%s, ?_⟩" % cin)
        W("      show %s = m" % T(q, side, cin, env))
        for e in range(d - 1, 0, -1):
            qe = chain[e - 1][0]
            W("      apply %s %s" % (ilayer_done[(fid, str(s), e)], " ".join("(" + env[u] + ")" for u in sorted(tvars(qe)))))
        W("      exact hw")
        W("    have hi := Finite.injective_iff_surjective.mpr hs")
        W("    intro u1 u2 e")
        W("    exact hi e")
        return name

    def emit_patterns_of(fid):
        """all patterns of the certificate whose fact is fid, at top level, right after the fact"""
        for j in cert["injs"]:
            if j["fact"] != fid:
                continue
            if j["kind"] == "surj":
                pat_info[j["id"]] = ("surj",) + emit_surj(j)
            elif j["kind"] == "layer":
                emit_layer(fid, j["info"]["depth"])
            elif j["kind"] == "inner":
                s = facts_s(j)
                pat_info[j["id"]] = ("inner",) + emit_inner(fid, s)
            elif j["kind"] == "ilayer":
                s = facts_s(j)
                pat_info[j["id"]] = ("ilayer", emit_ilayer(fid, s, j["info"]["depth"]), s, j["info"]["depth"])

    def facts_s(j):
        """the subterm s of an inner/ilayer pattern, re-derived from its fact (info['s'] is display text)"""
        fid = j["fact"]
        v, rhs, _ = var_side(fid)
        INNER_OLD = INNER[0]
        INNER[0] = 1
        try:
            for w in witness_patterns(v, rhs):
                if w["kind"] == j["kind"] and pat_key(w["pattern"]) == pat_key(parse_pattern(j["pattern"])) and \
                        (j["kind"] != "ilayer" or w["depth"] == j["info"]["depth"]):
                    return w["s"]
        finally:
            INNER[0] = INNER_OLD
        raise ValueError("pattern not re-derived from its fact")

    emit_patterns_of(0)

    def inj_call(jid, theta_g, cmap):
        """Lean text of the cancellation lemma applied to the pattern parameters (ground terms)"""
        j = next(x for x in cert["injs"] if x["id"] == jid)
        P = parse_pattern(j["pattern"])
        if j["kind"] == "layer":
            d = j["info"]["depth"]
            name = emit_layer(j["fact"], d)
            # layer params in the fact's variables: map certificate names through matching q
            v, rhs, _ = var_side(j["fact"])
            chain, _ = chain_of(v, rhs)
            q, side = chain[d - 1]
            # P is (q' * _) or (_ * q') with q' a renaming of q; theta_g is keyed by q' variable names
            qp = P[0] if side == "L" else P[1]
            ren = {}

            def m2(a, b):
                if is_var(a):
                    ren[a] = b
                    return True
                return m2(a[0], b[0]) and m2(a[1], b[1])
            m2(qp, q)
            inv = {ren[a]: a for a in ren}
            args = [lean_ground(gparse(theta_g[show(inv[u])]), cmap) for u in sorted(tvars(q))]
            return name + " " + " ".join("(" + x + ")" for x in args)
        if j["kind"] == "inner":
            _, name, Q, qv = pat_info[jid]
            args = [lean_ground(gparse(theta_g[show(u)]), cmap) for u in qv]
            return name + " " + " ".join("(" + x + ")" for x in args)
        if j["kind"] == "ilayer":
            _, name, s, d = pat_info[jid]
            v, _, _ = var_side(j["fact"])
            chain, _ = chain_of(v, s)
            q = chain[d - 1][0]
            args = [lean_ground(gparse(theta_g[show(u)]), cmap) for u in sorted(tvars(q))]
            return name + " " + " ".join("(" + x + ")" for x in args)
        kind, name, P2, theta, pv = pat_info[jid]
        inv = {}
        for pvar, factterm in theta.items():
            inv[factterm] = pvar           # fact variable (as a term) -> pattern variable
        args = [lean_ground(gparse(theta_g[show(inv[u])]), cmap) for u in pv]
        return name + " " + " ".join("(" + x + ")" for x in args)

    def emit_steps(steps, cmap, indent):
        k = 0
        for st in steps:
            if "inst" in st:
                fid = st["inst"]
                lhs, rhs = facts[fid]
                vs = sorted(tvars(lhs) | tvars(rhs))
                args = " ".join("(" + lean_ground(gparse(st["theta"][show(v)]), cmap) + ")" for v in vs)
                W(indent + "have i%d := %s %s" % (k, fact_name[fid], args))
            else:
                call = inj_call(st["cancel"], st["theta"], cmap)
                u1 = lean_ground(gparse(st["u1"]), cmap)
                u2 = lean_ground(gparse(st["u2"]), cmap)
                W(indent + "have i%d : %s = %s := %s %s %s (by grind)" % (k, u1, u2, call, u1, u2))
            k += 1

    for fid in cert["lemma_order"]:
        f = next(x for x in cert["facts"] if x["id"] == fid)
        lhs, rhs = facts[fid]
        vs = sorted(tvars(lhs) | tvars(rhs))
        bn = {v: "c%d" % v for v in vs}
        W("  have lem%d : ∀ %s : M, %s = %s := by" % (fid, " ".join(bn[v] for v in vs), lean_law_term(lhs, bn),
                                                      lean_law_term(rhs, bn)))
        W("    intro %s" % " ".join(bn[v] for v in vs))
        cmap = {}
        names = f["names"]
        for i, nm in enumerate(names):
            cmap[nm] = "c%d" % i
        consts = set()
        for st in f["steps"]:
            for t in list(st["theta"].values()) + [st.get("u1", "a"), st.get("u2", "a")]:
                consts |= flat_consts(gparse(t))
        for c in consts | {"a", "b", "c", "d"}:
            cmap.setdefault(c, "c0")
        emit_steps(f["steps"], cmap, "    ")
        W("    grind")
        emit_patterns_of(fid)
    # main
    g1, g2 = cert["main"]["goal"]
    cmap = {g1: "a", g2: "b"}
    consts = set()
    for st in cert["main"]["steps"]:
        for t in list(st["theta"].values()) + [st.get("u1", "a"), st.get("u2", "a")]:
            consts |= flat_consts(gparse(t))
    for c in consts:
        cmap.setdefault(c, "a")
    emit_steps(cert["main"]["steps"], cmap, "  ")
    W("  grind")
    W("")
    W("#print axioms %s" % theorem)
    return "\n".join(lines) + "\n"


def lean_compile(path: Path, timeout=1800) -> dict:
    """compile a Mathlib-importing file with lake env lean from the MDProofs project; record sha256 and axioms"""
    import subprocess
    t0 = time.time()
    path = Path(path).resolve()
    try:
        p = subprocess.run(["lake", "env", "lean", str(path)], cwd=r"C:\Users\dimen\mdtools\lean\MDProofs",
                           capture_output=True, text=True, timeout=timeout)
        out = (p.stdout or "") + (p.stderr or "")
        rc = p.returncode
    except subprocess.TimeoutExpired:
        out, rc = "timeout", -1
    txt = path.read_text(encoding="utf-8")
    bad = [w for w in ("sorry", "admit", "native_decide") if w in txt]
    ax_line = [l for l in out.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
    axioms_ok = bool(ax_line) and all(a in ("propext", "Classical.choice", "Quot.sound")
                                      for a in _axioms(ax_line[0]))
    return {"rc": rc, "secs": round(time.time() - t0, 1), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "forbidden_words": bad, "axioms": ax_line[0] if ax_line else None, "axioms_ok": axioms_ok,
            "errors": [l for l in out.splitlines() if "error" in l.lower()][:20],
            "verified": rc == 0 and not bad and axioms_ok and not [l for l in out.splitlines() if "error" in l.lower()]}


def _axioms(line):
    if "does not depend" in line:
        return []
    s = line.split("[", 1)[1].rsplit("]", 1)[0]
    return [x.strip() for x in s.split(",") if x.strip()]


# ===================================================================== law sets, sweeps
SETS_DOC ="""SETS (non-target only; INVARIANTS A1/A4; the swarm's HELD-OUT RULE applied as a flag):
  triv   ALPS TRIVIAL laws, one per duality class                      known answer: collapse (in every model)
  nfm    ALPS NO_FINITE_MODEL laws outside the frozen open list (the R ids of runs8/sets/known.json; resolution not
         read)                                                         known answer: collapse in finite models
  aus10  the ten public Austin laws (record5.KNOWN_AUSTIN_10)          known answer: collapse in finite models
  hfm    ALPS HAS_FINITE_MODEL laws                                     NEGATIVE CONTROL: a proof would be a bug
  dev    phase-5 development pools (p8.common.dev_laws, train split, status HARD)   answer unknown
Excluded everywhere: firewall classes (p8.common.firewall_keys: frozen open list, listed order-five laws except
the ten public Austin laws, ladder units), ALPS OPEN classes (runs8/sets/open_all.json), hard-tier classes
(runs8/sets/hard_all.json), ALPS AUSTIN_PROVEN classes."""


def _ck(text):
    return str(class_key(parse_law(text)))


def build_sets():
    from protected.phase5 import record5
    from p8 import common as K
    rows = json.loads((LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    bad = set(K.firewall_keys())
    for f in ("open_all.json", "hard_all.json"):
        bad |= {_ck(t) for t in json.loads((LAB / "runs8" / "sets" / f).read_text())["laws"].values()}
    bad |= {_ck(r["law"]) for r in rows if r["status"] == "AUSTIN_PROVEN"}
    known = json.loads((LAB / "runs8" / "sets" / "known.json").read_text())["laws"]
    out = {"written": K.now(), "note": SETS_DOC, "sets": {}}
    seen = set()

    def take(name, items, exempt=frozenset()):
        lst = []
        for i, t in items:
            k = _ck(t)
            if (k in bad and k not in exempt) or k in seen:
                continue
            seen.add(k)
            lst.append({"id": i, "law": t.replace("◇", "*"), "held_out": held_out(t)})
        out["sets"][name] = lst

    # the ten public Austin laws (ETP Table 20.1, public since 2025) are explicitly allowed development material;
    # ALPS also lists them as AUSTIN_PROVEN, so they are exempt from that one exclusion (not from the firewall)
    fw = set(K.firewall_keys())
    a10 = [(f"A{k}", t) for k, t in record5.KNOWN_AUSTIN_10.items()]
    take("aus10", a10, exempt=frozenset(_ck(t) for _, t in a10 if _ck(t) not in fw))
    take("nfm", [(i, t) for i, t in known.items() if i.startswith("R")])
    take("triv", [(f"T{n:04d}", r["law"]) for n, r in enumerate(r for r in rows if r["status"] == "TRIVIAL")])
    take("hfm", [(f"F{n:04d}", r["law"]) for n, r in enumerate(r for r in rows if r["status"] == "HAS_FINITE_MODEL")])
    take("dev", [(f"D{n:04d}", t) for n, (_, t) in enumerate(K.dev_laws("train", ("HARD",)))])
    OUT.mkdir(parents=True, exist_ok=True)
    p = OUT / "sets.json"
    p.write_text(json.dumps(out, indent=0))
    for k, v in out["sets"].items():
        print(k, len(v), "laws,", sum(x["held_out"] for x in v), "held out")
    print("sha256", K.sha_file(p))


def build_targets():
    """runs8/swarm/E3/targets.json: the ALPS-OPEN laws with checker-accepted clause models, read from the stored
    files (accepted rows of runs8/clause/open_probe.jsonl, and the O ids of runs8/clause/r10_s0_vet.jsonl that are
    not already listed).  No target text is typed by hand (A1)."""
    from p8 import common as K
    items, seen = [], set()
    for line in (LAB / "runs8" / "clause" / "open_probe.jsonl").read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("accepted") and r.get("law"):
            i = r["id"].split(":")[-1]
            if i not in seen:
                seen.add(i)
                items.append({"id": i, "law": r["law"], "source": "open_probe.jsonl"})
    for line in (LAB / "runs8" / "clause" / "r10_s0_vet.jsonl").read_text().splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        i = r["id"].split(":")[-1]
        if i.startswith("O") and i not in seen:
            seen.add(i)
            items.append({"id": i, "law": r["law"], "source": "r10_s0_vet.jsonl"})
    p = OUT / "targets.json"
    p.write_text(json.dumps(items, indent=0))
    print(len(items), "targets ->", p, "sha256", K.sha_file(p))


def load_set(name):
    """name: a set name, or a comma list of names with an optional ':N' (the first N laws of that set), optionally
    followed by '@held' or '@train' (the HELD-OUT RULE filter)"""
    allsets = json.loads((OUT / "sets.json").read_text())["sets"]
    flt = None
    if "@" in name:
        name, flt = name.split("@")
    out = []
    for part in name.split(","):
        nm, _, cap = part.partition(":")
        lst = [dict(x, set=nm) for x in allsets[nm]]
        if flt == "held":
            lst = [x for x in lst if x["held_out"]]
        elif flt == "train":
            lst = [x for x in lst if not x["held_out"]]
        if cap:
            lst = lst[: int(cap)]
        out += lst
    return out


def sweep(name, setname, shard, settings, hints_file=None, ids=None, limit=None):
    """run the engine over a set (shard k of n); one jsonl row per law; resumable; settings recorded first"""
    from p8 import common as K
    k, n = (int(x) for x in shard.split("/"))
    laws = load_set(setname) if not setname.endswith(".json") else json.loads(Path(setname).read_text())
    if ids:
        laws = [x for x in laws if x["id"] in ids]
    if limit:
        laws = laws[:limit]
    laws = [x for i, x in enumerate(laws) if i % n == k]
    hints = {}
    if hints_file:
        for line in Path(hints_file).read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                hints[r["id"]] = r["hints"]
    out = OUT / f"sweep_{name}_{k}of{n}.jsonl"
    done = set()
    if out.exists():
        for line in out.read_text().splitlines():
            if line.strip():
                done.add(json.loads(line)["id"])
    meta = OUT / f"sweep_{name}.meta.json"
    if not meta.exists():
        S = dict(DEFAULTS)
        S.update(settings)
        meta.write_text(json.dumps({"written": K.now(), "set": setname, "settings": S, "hints_file": hints_file,
                                    "hints_sha256": K.sha_file(hints_file) if hints_file else None,
                                    "limit": limit, "code_sha256": K.sha_file(Path(__file__))}, indent=1))
    # 2026-11-20 13:55: at BELOW_NORMAL priority the shared machine starved these sweeps (T0000: 1.4 s alone, 98 s
    # in the sweep, stopped by the time limit at 66k work); sweeps now run at normal priority (fair share, at most two
    # processes) and the time limit is only a safety net: the deterministic work budget binds.
    if settings.get("nice"):
        K.low_priority()
    with out.open("a") as fh:
        for x in laws:
            if x["id"] in done:
                continue
            if not K.on_ac():
                K.log("on battery: stopping")
                return 2
            hs = hints.get(x["id"], [])
            try:
                r = prove(x["law"], settings, hs)
            except Exception as e:                      # a crash is a recorded failure, never a success
                r = {"ok": False, "why": "crash: %s: %s" % (type(e).__name__, str(e)[:200])}
            row = {"id": x["id"], "law": x["law"], "held_out": x.get("held_out"), "set": x.get("set", setname)}
            row.update({k2: r.get(k2) for k2 in ("ok", "why", "secs", "work", "nodes", "stats", "hints")})
            if r.get("ok"):
                c = check_certificate(r["cert"])
                row["indep"] = c["ok"]
                row["cert"] = r["cert"]
            fh.write(json.dumps(row) + "\n")
            fh.flush()
    return 0


def sweep_rows(name):
    rows = []
    for p in sorted(OUT.glob(f"sweep_{name}_*of*.jsonl")):
        rows += [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
    return rows


def table(name):
    rows = sweep_rows(name)
    by = {}
    for r in rows:
        key = (r["set"], "held" if r.get("held_out") else "train")
        d = by.setdefault(key, {"n": 0, "ok": 0, "indep": 0, "secs": 0.0, "work": 0})
        d["n"] += 1
        d["ok"] += bool(r.get("ok"))
        d["indep"] += bool(r.get("indep"))
        d["secs"] += r.get("secs") or 0.0
        d["work"] += r.get("work") or 0
    print(f"sweep {name}: {len(rows)} rows")
    for k in sorted(by):
        d = by[k]
        print(f"  {k[0]:6s} {k[1]:5s} n={d['n']:5d} proved={d['ok']:5d} indep_ok={d['indep']:5d} "
              f"cpu_s={d['secs']:.0f} work={d['work']}")
    return rows


# ===================================================================== duality of certificates
def gmirror(t):
    return t if isinstance(t, str) else (gmirror(t[1]), gmirror(t[0]))


def pmirror(p):
    return p if is_var(p) else (pmirror(p[1]), pmirror(p[0]))


def mirror_cert(cert: dict) -> dict:
    """the dual certificate (every product reversed).  It is only used after check_certificate accepts it."""
    from protected.phase5.terms5 import dual
    L = parse_law(cert["law"])
    Ld = dual(L)
    out = {"law": show_law(Ld), "lemma_order": list(cert["lemma_order"]), "injs": [], "facts": []}

    def mt(s):
        return gshow(gmirror(gparse(s)))

    for f in cert["facts"]:
        if f["id"] == 0:
            out["facts"].append({"id": 0, "origin": "law", "eq": show_law(Ld)})
            continue
        g0, g1 = gmirror(gparse(f["ground"][0])), gmirror(gparse(f["ground"][1]))
        names = {}
        gl, gr = gen_term(g0, names), gen_term(g1, names)
        out["facts"].append({"id": f["id"], "origin": f["origin"], "eq": show_law(canon(gl, gr)),
                             "ground": [gshow(g0), gshow(g1)], "names": list(names),
                             "steps": []})
    # variables of mirrored facts are renamed by canon; map each fact's old variable names to new ones
    ren = {}
    for f, fm in zip(cert["facts"], out["facts"]):
        if f["id"] == 0:
            a, b = parse_law(cert["law"])
            ma, mb = mirror(a), mirror(b)
            order = []
            for t in (ma, mb):
                for v in _var_order(t):
                    if v not in order:
                        order.append(v)
            ren[0] = {show(v): show(i) for i, v in enumerate(order)}
        else:
            a, b = canon(*parse_law(f["eq"]))
            ma, mb = mirror(a), mirror(b)
            order = []
            for t in (ma, mb):
                for v in _var_order(t):
                    if v not in order:
                        order.append(v)
            ren[f["id"]] = {show(v): show(i) for i, v in enumerate(order)}

    def msteps(steps):
        o = []
        for st in steps:
            if "inst" in st:
                o.append({"inst": st["inst"], "theta": {ren[st["inst"]][k]: mt(v) for k, v in st["theta"].items()}})
            else:
                j = next(x for x in cert["injs"] if x["id"] == st["cancel"])
                rj = ren[j["fact"]]
                o.append({"cancel": st["cancel"], "theta": {rj[k]: mt(v) for k, v in st["theta"].items()},
                          "u1": mt(st["u1"]), "u2": mt(st["u2"])})
        return o
    for f, fm in zip(cert["facts"], out["facts"]):
        if f["id"] != 0:
            fm["steps"] = msteps(f["steps"])
    for j in cert["injs"]:
        rj = ren[j["fact"]]
        P = parse_pattern(j["pattern"])

        def rn(p):
            if is_var(p):
                return p if p == HOLE else "xyzwuvabcdefghijklmnopqrst".index(rj[show(p)])
            return (rn(p[0]), rn(p[1]))
        out["injs"].append({"id": j["id"], "kind": j["kind"], "fact": j["fact"], "pattern": pshow(pmirror(rn(P))),
                            "info": dict(j["info"])})
    out["main"] = {"goal": list(cert["main"]["goal"]), "steps": msteps(cert["main"]["steps"])}
    return out


def _var_order(t, acc=None):
    acc = [] if acc is None else acc
    if is_var(t):
        if t not in acc:
            acc.append(t)
    else:
        _var_order(t[0], acc)
        _var_order(t[1], acc)
    return acc


# ===================================================================== the LoRA proposer: rows, training, sampling
PROMPT_ID = "e3prop-v1"
MAX_LEMMAS = 6


def prompt_of(law_text: str) -> str:
    """frozen prompt e3prop-v1: the law, and the bijective translations machinery derives from it"""
    L = parse_law(law_text)
    pats = [pshow(w["pattern"]) for w in fact_witnesses(L[0], L[1])]
    return ("Finite-collapse proof plan (every finite magma satisfying the law is trivial).\n"
            "Law: %s\nBijective maps: %s\nKey lemmas:" % (show_law(L), " ; ".join(pats) if pats else "none"))


def target_of(cert: dict) -> str:
    """the key steps of a certificate: its lemma statements in dependency order (at most MAX_LEMMAS)"""
    byid = {f["id"]: f for f in cert["facts"]}
    lem = [byid[i]["eq"] for i in cert["lemma_order"]][:MAX_LEMMAS]
    return " ; ".join(lem)


def build_rows(names, out_name):
    """training rows from certified certificates of NON-held-out, non-target laws (sets.json only), each with its
    dual (the mirrored certificate must pass check_certificate too).  Held-out laws never enter."""
    from p8 import common as K
    fw = set(K.firewall_keys())
    rows, seen, stats = [], set(), {"cert": 0, "held_out_skipped": 0, "no_lemma": 0, "dual_ok": 0, "dual_bad": 0,
                                    "firewall": 0}
    for name in names:
        for r in sweep_rows(name):
            if not r.get("ok") or not r.get("indep"):
                continue
            if held_out(r["law"]):
                stats["held_out_skipped"] += 1
                continue
            if _ck(r["law"]) in fw:
                stats["firewall"] += 1
                continue
            stats["cert"] += 1
            cert = r["cert"]
            for c in (cert, None):
                if c is None:
                    try:
                        c = mirror_cert(cert)
                        ok = check_certificate(c)["ok"]
                    except Exception:
                        ok = False
                    stats["dual_ok" if ok else "dual_bad"] += 1
                    if not ok:
                        continue
                if not c["lemma_order"]:
                    stats["no_lemma"] += 1
                    continue
                key = show_law(parse_law(c["law"]))
                if key in seen:
                    continue
                seen.add(key)
                rows.append({"id": r["id"], "law": c["law"], "prompt": prompt_of(c["law"]), "target": target_of(c)})
    p = OUT / f"rows_{out_name}.json"
    p.write_text(json.dumps(rows, indent=0))
    print(json.dumps(stats), "rows", len(rows), "->", p, "sha256", K.sha_file(p))
    return rows


GPU_LOCK = LAB / "runs8" / "swarm" / "GPU.lock"


def gpu_acquire(role="E3", wait_max=1800):
    """create the lock exclusively; wait while it exists (at most wait_max seconds); returns True if held"""
    import os
    t0 = time.time()
    while True:
        try:
            fd = os.open(str(GPU_LOCK), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, ("%s %s\n" % (role, time.strftime("%Y-%m-%d %H:%M:%S"))).encode())
            os.close(fd)
            return True
        except FileExistsError:
            if time.time() - t0 > wait_max:
                return False
            time.sleep(15)


def gpu_preflight() -> bool:
    """python -m tools.gpu_preflight (run while holding the lock); True when it passes"""
    import subprocess
    p = subprocess.run([sys.executable, "-m", "tools.gpu_preflight"], cwd=str(LAB), capture_output=True, text=True,
                       timeout=300)
    (OUT / "gpu_preflight_last.txt").write_text((p.stdout or "") + (p.stderr or "") + "\nexit %d\n" % p.returncode)
    return p.returncode == 0


def gpu_release(role="E3"):
    try:
        if GPU_LOCK.read_text().split()[0] == role:
            GPU_LOCK.unlink()
    except FileNotFoundError:
        pass


def train_adapter(rows_name, out_dir, model="Qwen3-1.7B", steps=300, r=16, lr=2e-4, batch=16, micro=8, seed=0):
    """LoRA SFT with the lab's audited loop (p8.lora8b.fit, src.qwen5.Qwen3); caller holds the GPU lock"""
    import torch
    from argparse import Namespace
    from p8 import common as K
    from p8 import lora8b
    from src.qwen5 import Qwen3
    out = LAB / out_dir
    out.mkdir(parents=True, exist_ok=True)
    rows_p = OUT / f"rows_{rows_name}.json"
    rows = json.loads(rows_p.read_text())
    torch.manual_seed(seed)
    m = Qwen3(model, torch.bfloat16)
    m.add_lora(r, 2 * r, 0.05)
    m.train()
    enc = lora8b.encode_rows(m, rows)
    a = Namespace(steps=steps, batch=batch, micro=micro, lr=lr, seed=seed, ckpt=100, r=r, model=model)
    cfg = {"model": model, "r": r, "steps": steps, "batch": batch, "micro": micro, "lr": lr, "seed": seed,
           "rows": str(rows_p), "rows_sha256": K.sha_file(rows_p), "n_rows": len(rows), "prompt_id": PROMPT_ID,
           "code_sha256": K.sha_file(Path(__file__))}
    (out / "train_cfg.json").write_text(json.dumps(dict(cfg, started=K.now()), indent=1))
    code, info = lora8b.fit(m, enc, [], a, out, cfg)
    del m
    torch.cuda.empty_cache()
    return code, info


def parse_lemmas(text: str) -> list:
    out = []
    for part in text.split("\n")[0].split(";"):
        s = part.strip()
        if not s or "=" not in s:
            continue
        try:
            L = parse_law(s)
        except Exception:
            continue
        if tsize(L[0]) + tsize(L[1]) > 24:
            continue
        out.append(show_law(L))
    return out


def sample_hints(law_items, adapter, out_name, model="Qwen3-1.7B", n=16, T=0.8, top_p=0.95, max_new=120, seed=0,
                 max_hints=8):
    """proposals for each law (raw samples written first: A5 provenance), then the hint list = distinct parsed
    lemmas ordered by frequency (at most max_hints).  adapter None = the untrained base model (control)."""
    import torch
    from p8 import common as K
    from src import qwen5
    m = qwen5.load(model, str(LAB / adapter) if adapter else None)
    prompts = [prompt_of(x["law"]) for x in law_items]
    alphabet = set("xyzwuv*()= ;\n")
    t0 = time.time()
    res = qwen5.generate(m, prompts, n, T=T, top_p=top_p, max_new=max_new, seed=seed, alphabet=alphabet)
    secs = time.time() - t0
    raw = OUT / f"proposals_{out_name}.jsonl"
    hints_p = OUT / f"hints_{out_name}.jsonl"
    meta = {"written": K.now(), "model": model, "adapter": adapter,
            "adapter_sha256": K.sha_file(LAB / adapter / "lora.pt") if adapter else None, "n": n, "T": T,
            "top_p": top_p, "max_new": max_new, "seed": seed, "prompt_id": PROMPT_ID,
            "prompt_code_sha256": K.sha_file(Path(__file__)), "gpu_secs": round(secs, 1), "laws": len(law_items)}
    with raw.open("w") as fh:
        fh.write(json.dumps({"meta": meta}) + "\n")
        for x, outs in zip(law_items, res):
            fh.write(json.dumps({"id": x["id"], "law": x["law"], "samples": outs}) + "\n")
    with hints_p.open("w") as fh:
        for x, outs in zip(law_items, res):
            cnt = {}
            for o in outs:
                for lem in parse_lemmas(o):
                    cnt[lem] = cnt.get(lem, 0) + 1
            hs = [k for k, _ in sorted(cnt.items(), key=lambda kv: -kv[1])][:max_hints]
            fh.write(json.dumps({"id": x["id"], "hints": hs, "distinct": len(cnt)}) + "\n")
    (OUT / f"proposals_{out_name}.meta.json").write_text(json.dumps(meta, indent=1))
    print(json.dumps(meta))
    return meta


def frequency_hints(law_items, rows_name, out_name, max_hints=8):
    """CONTROL: the same list for every law: the max_hints most frequent lemma statements of the training rows"""
    rows = json.loads((OUT / f"rows_{rows_name}.json").read_text())
    cnt = {}
    for r in rows:
        for lem in parse_lemmas(r["target"]):
            cnt[lem] = cnt.get(lem, 0) + 1
    top = [k for k, _ in sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))][:max_hints]
    with (OUT / f"hints_{out_name}.jsonl").open("w") as fh:
        for x in law_items:
            fh.write(json.dumps({"id": x["id"], "hints": top}) + "\n")
    print("frequency hints:", top)


def random_hints(law_items, out_name, max_hints=8, seed=0):
    """CONTROL: random equations over x, y, z with 2 to 3 leaves per side (the sizes of the frequent training
    lemmas), drawn per law with a fixed seed; they carry no knowledge of the law, only extra goal-directed terms"""
    import random
    rng = random.Random(seed)

    def rterm(n):
        if n == 1:
            return rng.randrange(3)
        k = rng.randrange(1, n)
        return (rterm(k), rterm(n - k))
    with (OUT / f"hints_{out_name}.jsonl").open("w") as fh:
        for x in law_items:
            hs = []
            while len(hs) < max_hints:
                a, b = rterm(rng.choice((2, 3))), rterm(rng.choice((2, 3)))
                if a == b:
                    continue
                try:
                    s = show_law(parse_law(show(a) + " = " + show(b)))
                except Exception:
                    continue
                if s not in hs:
                    hs.append(s)
            fh.write(json.dumps({"id": x["id"], "hints": hs}) + "\n")


def retrieval_hints(law_items, rows_name, out_name, max_hints=8):
    """CONTROL (A7): the lemmas of the most similar training row (similarity: shared bijective-map patterns, then
    the length of the common prefix of the law texts); no model involved"""
    rows = json.loads((OUT / f"rows_{rows_name}.json").read_text())
    feats = []
    for r in rows:
        L = parse_law(r["law"])
        feats.append(({pat_key(w["pattern"]) for w in fact_witnesses(L[0], L[1])}, show_law(L), r["target"]))
    with (OUT / f"hints_{out_name}.jsonl").open("w") as fh:
        for x in law_items:
            L = parse_law(x["law"])
            ps = {pat_key(w["pattern"]) for w in fact_witnesses(L[0], L[1])}
            s = show_law(L)

            def score(f):
                common = 0
                for a, b in zip(f[1], s):
                    if a != b:
                        break
                    common += 1
                return (len(ps & f[0]), common)
            best = max(feats, key=score)
            hs = parse_lemmas(best[2])[:max_hints]
            fh.write(json.dumps({"id": x["id"], "hints": hs, "from": best[1]}) + "\n")


def compare(names):
    """paired comparison of arms on the same laws (joined by id): proved counts, discordant pairs, exact one-sided
    sign-test p-value, and a paired-bootstrap 95 % lower confidence bound of the difference (arm k - arm 0)"""
    import random
    arms, budgets = [], []
    for n in names:
        arms.append({r["id"]: r for r in sweep_rows(n)})
        meta = json.loads((OUT / f"sweep_{n}.meta.json").read_text())
        budgets.append(meta["settings"]["work_budget"])

    def succ(r, B):
        """matched-budget success: proved, certificate re-verified, goal reached within the arm's work budget"""
        return bool(r.get("ok") and r.get("indep") and (r.get("stats") or {}).get("work_at_goal", r.get("work") or 0)
                    <= B)
    common = sorted(set.intersection(*[set(a) for a in arms]))
    print("laws in all arms:", len(common))
    base = arms[0]
    out = {"laws": len(common), "arms": {}}
    for n, a, B in zip(names, arms, budgets):
        k = sum(succ(a[i], B) for i in common)
        w = sum(a[i].get("work") or 0 for i in common)
        out["arms"][n] = {"proved": k, "work": w, "work_budget": B}
        print(f"  {n:24s} budget {B:>10d}  proved {k:4d} of {len(common)}   total work {w}")
    rng = random.Random(0)
    for n, a, B in zip(names[1:], arms[1:], budgets[1:]):
        x = [int(succ(a[i], B)) - int(succ(base[i], budgets[0])) for i in common]
        plus, minus = sum(v > 0 for v in x), sum(v < 0 for v in x)
        from math import comb
        nd = plus + minus
        p = sum(comb(nd, j) for j in range(plus, nd + 1)) / 2 ** nd if nd else 1.0
        boots = []
        for _ in range(2000):
            s = [x[rng.randrange(len(x))] for _ in x]
            boots.append(sum(s) / len(s))
        boots.sort()
        lcb = boots[int(0.05 * len(boots))] if x else 0.0
        out["arms"][n].update({"gains": plus, "losses": minus, "sign_p": p, "diff": sum(x) / max(1, len(x)),
                               "lcb95": lcb, "gained_ids": [i for i, v in zip(common, x) if v > 0],
                               "lost_ids": [i for i, v in zip(common, x) if v < 0]})
        print(f"  {n} vs {names[0]}: +{plus} -{minus}  diff {sum(x) / max(1, len(x)):+.3f}  sign-test p {p:.4f}  "
              f"bootstrap LCB95 {lcb:+.3f}")
    return out


# ===================================================================== command line
def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    cmd = argv[0] if argv else "selftest"
    if cmd == "sets":
        return build_sets()
    if cmd == "targets":
        return build_targets()
    if cmd == "sweep":
        name, setname, shard = argv[1], argv[2], argv[3]
        settings, hints_file, ids, limit = {}, None, None, None
        for a in argv[4:]:
            k, v = a.split("=", 1)
            if k == "hints":
                hints_file = v
            elif k == "ids":
                ids = set(v.split(","))
            elif k == "limit":
                limit = int(v)
            else:
                settings[k] = type(DEFAULTS[k])(v)
        return sweep(name, setname, shard, settings, hints_file, ids, limit)
    if cmd == "table":
        table(argv[1])
        return 0
    if cmd == "compare":
        res = compare(argv[1:])
        (OUT / ("compare_" + "_vs_".join(argv[1:]) + ".json")).write_text(json.dumps(res, indent=1))
        return 0
    if cmd == "rows":
        # rows OUTNAME SWEEP1 [SWEEP2 ...]
        build_rows(argv[2:], argv[1])
        return 0
    if cmd == "train":
        # train ROWS OUTDIR [model=Qwen3-1.7B] [steps=300]: holds runs8/swarm/GPU.lock while training
        kw = dict(a.split("=", 1) for a in argv[3:])
        from p8 import common as K
        if not K.on_ac():
            print("on battery: not training")
            return 2
        if not gpu_acquire("E3", wait_max=int(kw.get("wait", 1800))):
            print("GPU lock busy: not training")
            return 3
        try:
            if not gpu_preflight():
                print("gpu_preflight failed (GPU capped?): not training; see runs8/swarm/E3/gpu_preflight_last.txt")
                return 4
            code, info = train_adapter(argv[1], argv[2], model=kw.get("model", "Qwen3-1.7B"),
                                       steps=int(kw.get("steps", 300)), r=int(kw.get("r", 16)),
                                       batch=int(kw.get("batch", 16)), micro=int(kw.get("micro", 8)))
        finally:
            gpu_release("E3")
        print("train exit", code)
        return code
    if cmd == "sample":
        # sample SET OUTNAME ADAPTER|none [model=..] [n=16]: holds the GPU lock while sampling
        kw = dict(a.split("=", 1) for a in argv[4:])
        items = load_set(argv[1]) if not argv[1].endswith(".json") else json.loads(Path(argv[1]).read_text())
        adapter = None if argv[3] == "none" else argv[3]
        from p8 import common as K
        if not K.on_ac():
            print("on battery: not sampling")
            return 2
        if not gpu_acquire("E3", wait_max=int(kw.get("wait", 1800))):
            print("GPU lock busy: not sampling")
            return 3
        try:
            if kw.get("preflight", "1") == "1" and not gpu_preflight():
                print("gpu_preflight failed: not sampling")
                return 4
            sample_hints(items, adapter, argv[2], model=kw.get("model", "Qwen3-1.7B"), n=int(kw.get("n", 16)),
                         T=float(kw.get("T", 0.8)), seed=int(kw.get("seed", 0)))
        finally:
            gpu_release("E3")
        return 0
    if cmd == "gpujob":
        # gpujob ROWS ADAPTER_DIR EVALSET [model=Qwen3-1.7B] [steps=..]: one lock hold (<= 20 min): preflight, train,
        # LoRA proposals for the held-out eval set and for the frozen targets, base-model proposals (control)
        kw = dict(a.split("=", 1) for a in argv[4:])
        from p8 import common as K
        model = kw.get("model", "Qwen3-1.7B")
        if not K.on_ac():
            print("on battery: not starting")
            return 2
        if not gpu_acquire("E3", wait_max=int(kw.get("wait", 3600))):
            print("GPU lock busy: giving up")
            return 3
        t0 = time.time()
        log = OUT / "gpujob.log"

        def L(msg):
            with log.open("a") as fh:
                fh.write("%s %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg))
        try:
            L("lock acquired")
            if not gpu_preflight():
                L("preflight FAILED")
                return 4
            L("preflight ok")
            code, info = train_adapter(argv[1], argv[2], model=model, steps=int(kw.get("steps", 200)),
                                       r=int(kw.get("r", 16)), batch=int(kw.get("batch", 16)),
                                       micro=int(kw.get("micro", 8)))
            L("train exit %s %s" % (code, json.dumps({k: info.get(k) for k in ("loss_first25", "loss_last25",
                                                                                 "seconds_total", "lora_sha256")})))
            if code != 0:
                return code
            ev = load_set(argv[3])
            sample_hints(ev, argv[2], "lora_eval", model=model, n=int(kw.get("n", 16)))
            L("lora eval proposals written")
            tg = json.loads((OUT / "targets.json").read_text())
            sample_hints(tg, argv[2], "lora_targets", model=model, n=int(kw.get("n", 16)))
            L("lora target proposals written")
            if time.time() - t0 < 14 * 60:
                sample_hints(ev, None, "base_eval", model=model, n=int(kw.get("n", 16)))
                L("base eval proposals written")
            else:
                L("base eval proposals skipped (lock time)")
        finally:
            gpu_release("E3")
            L("lock released after %.0f s" % (time.time() - t0))
        return 0
    if cmd == "retrieve":
        # retrieve SET ROWS OUTNAME
        items = load_set(argv[1]) if not argv[1].endswith(".json") else json.loads(Path(argv[1]).read_text())
        retrieval_hints(items, argv[2], argv[3])
        return 0
    if cmd == "randhints":
        # randhints SET OUTNAME
        items = load_set(argv[1]) if not argv[1].endswith(".json") else json.loads(Path(argv[1]).read_text())
        random_hints(items, argv[2])
        return 0
    if cmd == "freqhints":
        # freqhints SET ROWS OUTNAME
        items = load_set(argv[1]) if not argv[1].endswith(".json") else json.loads(Path(argv[1]).read_text())
        frequency_hints(items, argv[2], argv[3])
        return 0
    if cmd == "lean":
        # lean LAW OUTFILE [compile]: prove (default settings), check independently, emit Lean, optionally compile
        law, outp = argv[1], Path(argv[2])
        r = prove(law)
        if not r["ok"]:
            print("not proved:", r.get("why"))
            return 1
        c = check_certificate(r["cert"])
        print("independent check:", c)
        if not c["ok"]:
            return 1
        outp.parent.mkdir(parents=True, exist_ok=True)
        outp.write_text(emit_lean(r["cert"]), encoding="utf-8")
        outp.with_suffix(".cert.json").write_text(json.dumps(r["cert"], indent=1))
        print("wrote", outp)
        if "compile" in argv[3:]:
            res = lean_compile(outp)
            print(json.dumps(res, indent=1))
            outp.with_suffix(".compile.json").write_text(json.dumps(res, indent=1))
        return 0
    sets = {}
    for a in argv[1:]:
        if "=" in a and not a.startswith("x ="):
            k, v = a.split("=", 1)
            if k in DEFAULTS:
                sets[k] = type(DEFAULTS[k])(v)
    if cmd == "prove":
        law = argv[1]
        hints = [a[5:] for a in argv[2:] if a.startswith("hint:")]
        r = prove(law, sets, hints)
        cert = r.pop("cert", None)
        print(json.dumps(r, default=str))
        if cert:
            print(json.dumps(cert, indent=1))
            print("independent check:", check_certificate(cert))
        return 0
    if cmd == "austin10":
        from protected.phase5 import record5
        for k, law in record5.KNOWN_AUSTIN_10.items():
            r = prove(law, sets)
            c = check_certificate(r["cert"])["ok"] if r["ok"] else None
            print(k, law, r["ok"], r.get("why"), r["secs"], r["nodes"], r["stats"], "indep:", c, flush=True)
        return 0
    if cmd == "selftest":
        return selftest()
    print("unknown command", cmd)
    return 2


def selftest():
    from protected.phase5 import record5
    ok = True
    # a trivial law: x = y*z
    r = prove("x = y*z")
    print("x = y*z:", r["ok"], r.get("why"))
    ok &= r["ok"] and check_certificate(r["cert"])["ok"]
    for k, law in record5.KNOWN_AUSTIN_10.items():
        r = prove(law)
        c = check_certificate(r["cert"])["ok"] if r["ok"] else None
        print(k, law, r["ok"], r.get("why"), r["secs"], r["nodes"], r["stats"], "indep:", c)
    print("selftest", "PASSED" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
