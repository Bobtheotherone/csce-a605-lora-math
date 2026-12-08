"""Phase 8, swarm role B3 (2026-11-20): Lean term models written by a program, version 10.

Input: a completed rewrite system R (p8.kb9: terminating by size, confluent by critical pairs) and a law  x = T  whose
right side has the normal form x under R (the exact check of p8.openled9 / p8.repair9).  Output: a core Lean 4 file
(no imports) that the kernel checks, ending in

    theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j, e i = e j → i = j) ∧ ∀ v0 .. : M, v0 = T[f]

an infinite magma (it contains a copy of Nat) in which the law holds.  Nothing in the file is assumed.

Why a version 10 (diagnosis of the version-9 failures of 2026-11-19, runs8/repair/open_lean*.json):
  (F1) `grind` refutations.  v9 refuted "the pair (A, B) is not an instance of rule i" by the sizes of the two whole
       equations, then grind.  A failed unification is an occurs-check cycle that sizes of the WHOLE equations do not
       show (they become visible only after injection); grind then fails or times out.
  (F2) `isDefEq` / `whnf` timeouts and huge files.  v9 restated the whole goal after every step (`show`), with the
       destructor form of the product; elaboration then unfolded `op` and the derived decidable equality on large
       open terms.
  (F3) "a branch ends in ... not in v0".  v9's carrier is ALL binary trees, but the law holds only on normal forms
       (the model of the completed system is the algebra of normal forms).  On a tree that contains a redex the law
       can fail, so no proof exists for that carrier.
What version 10 does instead:
  (1) every unification step is explicit:  `have e := Tr.node.inj e'`  (injection),  `have e := pf; subst e`
      (elimination; the variable to eliminate is always put on the right, which is the side Lean's `subst` removes),
      and an occurs-check cycle is closed by  `absurd (congrArg sz e) (by simp only [sz]; omega)`.  No grind, no simp
      on a goal, no `show`.
  (2) one lemma per rule in pattern form,  op (P X) (Q X) = rhs X,  and  op_free;  `op` and the rule conditions are
      made irreducible before the main proof, so no elaboration step can unfold them.  Refutations are separate
      lemmas over their own free variables, deduplicated up to renaming.
  (3) mode "nf": the carrier is the subtype of normal forms  {t // NF t}; the main theorem has the hypotheses NF v_i,
      which close the branches v9 could not; the closure lemma  NF a → NF b → NF (op a b)  is proved rule by rule.
      Mode "all" keeps v9's carrier (all trees) with the new proof steps.
  (4) before Lean runs, an independent numeric check evaluates the law on random (normal-form) trees with the same
      product: a counterexample stops the attempt.
The program writes no rule: rules come from the completion of a system written by a proposer or control and stored on
disk.  This is the replay of an exact certificate, not a construction for a target (A1).  Development and tuning use
non-target systems only (`dev`); target runs use settings fixed in advance (`run`).
  python -m p8.leanmodel10 one "x = ((y*((x*x)*z))*y)*y" --system "x = ((y*((x*x)*z))*y)*y"
  python -m p8.leanmodel10 dev --n 24              non-target development systems (runs8/repair/land_*train*.jsonl)
  python -m p8.leanmodel10 targets                 the exact-only term-model entries (no compile)
  python -m p8.leanmodel10 run                     compile them (resumable; CPU cap)
  python -m p8.leanmodel10 regress                 a fixed sample of entries that compiled with v9
  python -m p8.leanmodel10 table
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import subprocess
import sys
import threading
import time
from collections import deque

from protected.phase5.terms5 import parse_law, show_law, class_key, dual
from p8 import common as K
from p8 import kb9

PROOFS = K.LAB / "proofs" / "phase8" / "tm10"
OUT = K.LAB / "runs8" / "swarm" / "B3"
REPAIR = K.LAB / "runs8" / "repair"
LEAN = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0", "-j1"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORDERS = ("given", "small", "big", "rev")
FRESH0 = 1000


class Unsupported(Exception):
    pass


# ------------------------------------------------------------------ terms
# variable: int; node (tree constructor): (a, b); unevaluated product: ("op", a, b)
def is_var(t) -> bool:
    return isinstance(t, int)


def is_op(t) -> bool:
    return isinstance(t, tuple) and len(t) == 3


def is_node(t) -> bool:
    return isinstance(t, tuple) and len(t) == 2


def sub(t, s: dict):
    if is_var(t):
        return s.get(t, t)
    if is_op(t):
        return ("op", sub(t[1], s), sub(t[2], s))
    return (sub(t[0], s), sub(t[1], s))


def fvs(t, acc=None) -> list:
    acc = [] if acc is None else acc
    if is_var(t):
        if t not in acc:
            acc.append(t)
    elif is_op(t):
        fvs(t[1], acc)
        fvs(t[2], acc)
    else:
        fvs(t[0], acc)
        fvs(t[1], acc)
    return acc


def occurs(v: int, t) -> bool:
    if is_var(t):
        return t == v
    if is_op(t):
        return occurs(v, t[1]) or occurs(v, t[2])
    return occurs(v, t[0]) or occurs(v, t[1])


def to_op(t):
    return t if is_var(t) else ("op", to_op(t[0]), to_op(t[1]))


def mirror(t):
    return t if is_var(t) else (mirror(t[1]), mirror(t[0]))


def innermost(t):
    """the leftmost product whose two arguments are values (no product inside), or None"""
    if is_var(t):
        return None
    for c in (t[1:] if is_op(t) else t):
        r = innermost(c)
        if r is not None:
            return r
    return t if is_op(t) else None


def replace_all(t, target, value):
    if t == target:
        return value
    if is_var(t):
        return t
    if is_op(t):
        return ("op", replace_all(t[1], target, value), replace_all(t[2], target, value))
    return (replace_all(t[0], target, value), replace_all(t[1], target, value))


def node_positions(t, path=()):
    """(path, (a, b)) for every node position of a value term, pre-order"""
    if is_node(t):
        yield path, t
        yield from node_positions(t[0], path + (0,))
        yield from node_positions(t[1], path + (1,))


def find_var_path(t, v, path=()):
    if is_var(t):
        return path if t == v else None
    for k in (0, 1):
        p = find_var_path(t[k], v, path + (k,))
        if p is not None:
            return p
    return None


def vname(v: int) -> str:
    return f"v{v}" if v < FRESH0 else f"p{v}"


def show(t) -> str:
    if is_var(t):
        return vname(t)
    if is_op(t):
        return f"(op {show(t[1])} {show(t[2])})"
    return f"(node {show(t[0])} {show(t[1])})"


def show_f(t, f: str) -> str:
    """a law term with the product written as the function f"""
    if is_var(t):
        return vname(t)
    return f"({f} {show_f(t[0], f)} {show_f(t[1], f)})"


def psub_term(path) -> str:
    """a proof of  Psub x t  for the variable x at `path` (non-empty) of t; the terms are left to unification"""
    if not path:
        raise Unsupported("internal: an empty occurs path")
    e = f"(Psub.{'l' if path[-1] == 0 else 'r'} _ _)"
    for k in reversed(path[:-1]):
        e = f"(Psub.{'tl' if k == 0 else 'tr'} {e})"
    return e


def proj(path, h: str) -> str:
    """a proof of NF of the subterm at `path`, from h : NF t"""
    e = h
    for k in path:
        e = f"(nf_{'l' if k == 0 else 'r'} {e})"
    return e


def canon_vars(terms) -> dict:
    """old variable -> 0, 1, ... in order of first occurrence over the list of terms"""
    order = []
    for t in terms:
        fvs(t, order)
    return {v: i for i, v in enumerate(order)}


# ------------------------------------------------------------------ rules
def prep_rules(rules) -> list:
    out = []
    for i, (lhs, rhs) in enumerate(rules, 1):
        if kb9.is_var(lhs):
            raise Unsupported("a rule whose left side is a variable")
        P, Q = lhs
        if kb9.is_var(P) and kb9.is_var(Q):
            raise Unsupported("a rule x*y -> t")
        order, paths = [], {}

        def walk(t, base, path):
            if kb9.is_var(t):
                if t not in paths:
                    paths[t] = (base, path)
                    order.append(t)
            else:
                walk(t[0], base, path + (0,))
                walk(t[1], base, path + (1,))
        walk(P, "a", ())
        walk(Q, "b", ())
        if any(v not in paths for v in kb9.occ(rhs)):
            raise Unsupported("a variable of the right side does not occur on the left")
        out.append({"i": i, "P": P, "Q": Q, "v": rhs, "order": order, "paths": paths})
    return out


def dexpr(base: str, path) -> str:
    e = base
    for step in path:
        e = f"({'l' if step == 0 else 'r'} {e})"
    return e


def pat(t, f) -> str:
    return f(t) if kb9.is_var(t) else f"(node {pat(t[0], f)} {pat(t[1], f)})"


def header(R: list, ns: str, title: str, nf: bool) -> str:
    k = len(R)
    L = [f"/-!\n# {title}\n\nWritten by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: "
         + ("the binary trees in normal form (no subterm is an instance of a left side)" if nf else "all binary trees")
         + ";\nproduct: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.\n-/\n",
         "set_option linter.unusedVariables false\n",
         f"namespace {ns}\n",
         "inductive Tr where\n  | leaf : Nat → Tr\n  | node : Tr → Tr → Tr\n  deriving DecidableEq\n\nopen Tr\n",
         "def sz : Tr → Nat\n  | leaf _ => 1\n  | node a b => sz a + sz b + 1\n",
         "/-- x is a proper subterm of t (the certificate of an occurs-check cycle is a path) -/\n"
         "inductive Psub : Tr → Tr → Prop\n  | l (a b : Tr) : Psub a (node a b)\n  | r (a b : Tr) : Psub b (node a b)\n"
         "  | tl {x a b : Tr} : Psub x a → Psub x (node a b)\n  | tr {x a b : Tr} : Psub x b → Psub x (node a b)\n",
         "theorem Psub.sz_lt {x t : Tr} (h : Psub x t) : sz x < sz t := by\n  induction h with\n"
         "  | l a b => simp only [sz]; omega\n  | r a b => simp only [sz]; omega\n"
         "  | tl _ ih => simp only [sz]; omega\n  | tr _ ih => simp only [sz]; omega\n",
         "def l : Tr → Tr\n  | node a _ => a\n  | t => t\n",
         "def r : Tr → Tr\n  | node _ b => b\n  | t => t\n"]
    for r_ in R:
        i = r_["i"]
        d = lambda v, r_=r_: dexpr(*r_["paths"][v])
        n = lambda v, r_=r_: f"X{r_['order'].index(v)}"
        ca = None if kb9.is_var(r_["P"]) else f"a = {pat(r_['P'], d)}"
        cb = None if (kb9.is_var(r_["Q"]) and r_["paths"][r_["Q"]] == ("b", ())) else f"b = {pat(r_['Q'], d)}"
        conj = [c for c in (ca, cb) if c]
        L.append(f"/-- rule {i}:  {pat(r_['P'], n)} * {pat(r_['Q'], n)}  ->  {pat(r_['v'], n)} -/\n"
                 f"def c{i} (a b : Tr) : Prop := {' ∧ '.join(conj)}\n")
        L.append(f"instance (a b : Tr) : Decidable (c{i} a b) := by unfold c{i}; exact inferInstance\n")
        xs = " ".join(n(v) for v in r_["order"])
        wit = ", ".join(d(v) for v in r_["order"])
        if ca and cb:
            pa, pb = "h.1", "h.2"
        elif cb:
            pa, pb = "rfl", "h"
        elif ca:
            pa, pb = "h", "rfl"
        else:
            raise Unsupported("a rule without a condition")
        L.append(f"theorem c{i}_elim {{a b : Tr}} (h : c{i} a b) : ∃ {xs}, a = {pat(r_['P'], n)} ∧ b = {pat(r_['Q'], n)} :=\n"
                 f"  ⟨{wit}, {pa}, {pb}⟩\n")
        L.append(f"theorem c{i}_intro ({xs} : Tr) : c{i} {pat(r_['P'], n)} {pat(r_['Q'], n)} := by\n  simp [c{i}, l, r]\n")
    val = lambda r_: pat(r_["v"], lambda v: dexpr(*r_["paths"][v]))
    body = "node a b"
    for r_ in reversed(R):
        body = f"if c{r_['i']} a b then {val(r_)} else {body}"
    L.append(f"def op (a b : Tr) : Tr := {body}\n")
    allneg = " ".join(f"(h{r_['i']} : ¬ c{r_['i']} a b)" for r_ in R)
    L.append(f"theorem op_free {{a b : Tr}} {allneg} : op a b = node a b := by\n"
             f"  rw [op, {', '.join('ite_eq_right h' + str(r_['i']) for r_ in R)}]\n")
    for r_ in R:
        i = r_["i"]
        n = lambda v, r_=r_: f"X{r_['order'].index(v)}"
        P, Q = pat(r_["P"], n), pat(r_["Q"], n)
        xs = " ".join(n(v) for v in r_["order"])
        hyps = " ".join(f"(h{j} : ¬ c{j} {P} {Q})" for j in range(1, i))
        rw = ", ".join([f"ite_eq_right h{j}" for j in range(1, i)] + [f"if_pos (c{i}_intro {xs})"])
        L.append(f"theorem op_c{i} ({xs} : Tr) {hyps} : op {P} {Q} = {pat(r_['v'], n)} := by\n"
                 f"  rw [op, {rw}] <;> rfl\n")
    if nf:
        conj = " ∧ ".join(["NF a", "NF b"] + [f"¬ c{j} a b" for j in range(1, k + 1)])
        L.append(f"/-- normal form: no subterm is an instance of a left side -/\n"
                 f"def NF : Tr → Prop\n  | leaf _ => True\n  | node a b => {conj}\n")
        L.append("theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1\n")
        L.append("theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1\n")
        for j in range(1, k + 1):
            pr = "h.2.2" + ".2" * (j - 1) + (".1" if j < k else "")
            L.append(f"theorem nf_c{j} {{a b : Tr}} (h : NF (node a b)) : ¬ c{j} a b := {pr}\n")
        hs = " ".join(f"(h{j} : ¬ c{j} a b)" for j in range(1, k + 1))
        L.append(f"theorem nf_mk {{a b : Tr}} (ha : NF a) (hb : NF b) {hs} : NF (node a b) := by\n"
                 f"  unfold NF; exact ⟨ha, hb, {', '.join('h' + str(j) for j in range(1, k + 1))}⟩\n")
    L.append("attribute [irreducible] op " + " ".join(f"c{r_['i']}" for r_ in R) + "\n")
    return "\n".join(L)


# ------------------------------------------------------------------ the proof generator
class State:
    __slots__ = ("vals", "expr", "negs", "lhsvar")

    def __init__(self, vals, expr, negs, lhsvar):
        self.vals, self.expr, self.negs, self.lhsvar = vals, expr, negs, lhsvar

    def copy(self):
        return State(dict(self.vals), self.expr, list(self.negs), self.lhsvar)

    def apply(self, theta: dict):
        if not theta:
            return
        self.vals = {v: sub(t, theta) for v, t in self.vals.items()}
        self.expr = sub(self.expr, theta)
        self.negs = [(j, sub(A, theta), sub(B, theta), h) for j, A, B, h in self.negs]


class Gen:
    def __init__(self, R: list, nf: bool, max_splits: int = 4000):
        self.R, self.k, self.nf, self.max_splits = R, len(R), nf, max_splits
        self.n = 0
        self.var = FRESH0
        self.splits = 0
        self.steps = 0
        self.lemmas = {}          # key -> name
        self.lemma_text = []
        self.lemma_kinds = {"occ": 0, "neg": 0, "nf": 0}

    def nm(self, p: str) -> str:
        self.n += 1
        return f"{p}{self.n}"

    def fresh(self) -> int:
        self.var += 1
        return self.var

    def renamed(self, r_, fresh=None):
        fresh = fresh or self.fresh
        ren = {v: fresh() for v in r_["order"]}
        return ren, kb9.subst(r_["P"], ren), kb9.subst(r_["Q"], ren)

    # -------------------------------------------------------------- unification with a proof script
    @staticmethod
    def unify_script(eqs, nm, lines):
        """eqs: [(s, t, proof of s = t)].  Mirrors Lean: injection, then elimination with the variable on the right
        (fresh variables before law variables).  Returns (True, theta) or (False, theta) after an occurs-check cycle
        (then the closing line is already written)."""
        theta = {}
        q = deque(eqs)
        while q:
            s, t, pf = q.popleft()
            s, t = sub(s, theta), sub(t, theta)
            if s == t:
                continue
            if is_node(s) and is_node(t):
                e = nm("e")
                lines.append(f"have {e} := Tr.node.inj {pf}")
                q.appendleft((s[1], t[1], f"{e}.2"))
                q.appendleft((s[0], t[0], f"{e}.1"))
                continue
            cands = []
            if is_var(t) and not occurs(t, s):
                cands.append((t, s, pf))                       # pf : s = t, eliminate t
            if is_var(s) and not occurs(s, t):
                cands.append((s, t, f"({pf}).symm"))           # pf.symm : t = s, eliminate s
            if not cands:
                # occurs-check cycle: a variable equals a term that contains it at a path; the path is the certificate
                if is_var(s):
                    eq, path = f"(congrArg sz {pf})", find_var_path(t, s)
                else:
                    eq, path = f"(congrArg sz {pf}).symm", find_var_path(s, t)
                lines.append(f"exact absurd {eq} (Nat.ne_of_lt (Psub.sz_lt {psub_term(path)}))")
                return False, theta
            cands.sort(key=lambda c: (c[0] < FRESH0, -c[0]))    # a fresh variable first, the newest first
            x, u, pfo = cands[0]
            e = nm("e")
            lines.append(f"have {e} := {pfo}")
            lines.append(f"subst {e}")
            theta = {v: sub(w, {x: u}) for v, w in theta.items()}
            theta[x] = u
        return True, theta

    # -------------------------------------------------------------- facts
    def known_neg(self, st: State, j: int, A, B):
        for (jj, Aj, Bj, h) in st.negs:
            if jj == j and Aj == A and Bj == B:
                return h
        if self.nf:
            for v, val in st.vals.items():
                for path, nd in node_positions(val):
                    if nd == (A, B):
                        return f"(nf_c{j + 1} {proj(path, 'hv' + str(v))})"
        return None

    def redex_in(self, t):
        """(path, rule index, X-terms) of the first node of t that is an instance of a left side, or None"""
        for path, nd in node_positions(t):
            for j, r_ in enumerate(self.R):
                m = {}
                if kb9.match((r_["P"], r_["Q"]), nd, m):
                    return path, j, [m[v] for v in r_["order"]]
        return None

    def instance_of(self, j: int, A, B):
        r_ = self.R[j]
        m = {}
        if kb9.match((r_["P"], r_["Q"]), (A, B), m):
            return [m[v] for v in r_["order"]]
        return None

    def classify(self, st: State, i: int, A, B):
        r_ = self.R[i]
        xs = self.instance_of(i, A, B)
        if xs is not None:
            return "yes", xs
        base = max([self.var + 1000] + fvs(A) + fvs(B)) + 1          # above every variable of the state
        ren = {v: base + n for n, v in enumerate(r_["order"])}
        lp = (kb9.subst(r_["P"], ren), kb9.subst(r_["Q"], ren))
        s = kb9.unify(lp, (A, B), {})
        if s is None:
            return "no", self.ref_lemma("occ", i, A, B, None)
        theta = {v: kb9.resolve(v, s) for v in s}
        for (j, Aj, Bj, h) in st.negs:
            if self.instance_of(j, sub(Aj, theta), sub(Bj, theta)) is not None:
                return "no", self.ref_lemma("neg", i, A, B, (j, Aj, Bj, h))
        if self.nf:
            for v, val in st.vals.items():
                if self.redex_in(sub(val, theta)) is not None:
                    return "no", self.ref_lemma("nf", i, A, B, (v, val))
        return "maybe", None

    def ref_lemma(self, kind: str, i: int, A, B, extra) -> str:
        """a separate lemma  ¬ c_i A B  (closed over its free variables), deduplicated up to renaming; returns the
        application text for the current names"""
        terms = [A, B]
        if kind == "neg":
            terms += [extra[1], extra[2]]
        elif kind == "nf":
            terms += [extra[1]]
        cv = canon_vars(terms)
        ct = [sub(t, cv) for t in terms]
        key = (kind, i, extra[0] if kind == "neg" else None, repr(ct))
        args = " ".join(vname(v) for v, _ in sorted(cv.items(), key=lambda kv: kv[1]))
        tail = f" {extra[3]}" if kind == "neg" else (f" hv{extra[0]}" if kind == "nf" else "")
        if key in self.lemmas:
            return f"{self.lemmas[key]} {args}{tail}".replace("  ", " ")
        name = f"ref{len(self.lemmas) + 1}"
        self.lemmas[key] = name
        self.lemma_kinds[kind] += 1
        cA, cB = ct[0], ct[1]
        binders = " ".join(vname(n) for n in range(len(cv)))
        hyp = ""
        if kind == "neg":
            hyp = f" (hn : ¬ c{extra[0] + 1} {show(ct[2])} {show(ct[3])})"
        elif kind == "nf":
            hyp = f" (hv : NF {show(ct[2])})"
        lines = []
        cnt = [0]

        def lnm(p):
            cnt[0] += 1
            return f"{p}{cnt[0]}"
        r_ = self.R[i]
        base = [FRESH0 + 500]

        def lfresh():
            base[0] += 1
            return base[0]
        ren, P, Q = self.renamed(r_, lfresh)
        lines.append(f"obtain ⟨{', '.join(vname(ren[v]) for v in r_['order'])}, ea, eb⟩ := c{i + 1}_elim h")
        ok, theta = self.unify_script([(cA, P, "ea"), (cB, Q, "eb")], lnm, lines)
        if ok:
            if kind == "neg":
                j = extra[0]
                xs = self.instance_of(j, sub(ct[2], theta), sub(ct[3], theta))
                if xs is None:
                    raise Unsupported("internal: the negative fact is not contradicted")
                lines.append(f"exact hn (c{j + 1}_intro {' '.join(show(x) for x in xs)})")
            elif kind == "nf":
                rd = self.redex_in(sub(ct[2], theta))
                if rd is None:
                    raise Unsupported("internal: no redex under the unifier")
                path, j, xs = rd
                lines.append(f"exact nf_c{j + 1} {proj(path, 'hv')} (c{j + 1}_intro {' '.join(show(x) for x in xs)})")
            else:
                raise Unsupported("internal: an occurs refutation unified")
        elif kind != "occ":
            pass                                                # a cycle closes it anyway
        sig = f"({binders} : Tr)" if binders else ""
        self.lemma_text.append(f"theorem {name} {sig}{hyp} : ¬ c{i + 1} {show(cA)} {show(cB)} := by\n  intro h\n"
                               + "\n".join("  " + x for x in lines) + "\n")
        return f"{name} {args}{tail}".replace("  ", " ")

    # -------------------------------------------------------------- symbolic evaluation of the law
    def run(self, st: State, out: list):
        node = innermost(st.expr)
        if node is None:
            if st.expr != st.vals[st.lhsvar]:
                raise Unsupported(f"a branch ends in {show(st.expr)}, not in {show(st.vals[st.lhsvar])}")
            return                                              # the last rw closed the goal by rfl
        self.proc(st, node, 0, [], out)

    def proc(self, st: State, node, ri: int, hyps: list, out: list):
        while True:
            _, A, B = node
            self.steps += 1
            if ri == self.k:
                out.append(f"rw [op_free {' '.join(hyps)}]")
                st.expr = replace_all(st.expr, node, (A, B))
                return self.run(st, out)
            h = self.known_neg(st, ri, A, B)
            if h is not None:
                hyps = hyps + [h]
                ri += 1
                continue
            kind, data = self.classify(st, ri, A, B)
            r_ = self.R[ri]
            if kind == "yes":
                out.append(f"rw [op_c{ri + 1} {' '.join(show(x) for x in data)} {' '.join(hyps)}]".replace(" ]", "]"))
                value = kb9.subst(r_["v"], dict(zip(r_["order"], data)))
                st.expr = replace_all(st.expr, node, value)
                return self.run(st, out)
            if kind == "no":
                hn = self.nm("hn")
                out.append(f"have {hn} := {data}")
                st.negs.append((ri, A, B, hn))
                hyps = hyps + [hn]
                ri += 1
                continue
            # maybe: split on the rule's condition
            self.splits += 1
            if self.splits > self.max_splits:
                raise Unsupported(f"more than {self.max_splits} case splits")
            hm = self.nm("hm")
            out.append(f"by_cases {hm} : c{ri + 1} {show(A)} {show(B)}")
            pos = []
            sp = st.copy()
            ren, P, Q = self.renamed(r_)
            ea, eb = self.nm("ea"), self.nm("eb")
            pos.append(f"obtain ⟨{', '.join(vname(ren[v]) for v in r_['order'])}, {ea}, {eb}⟩ := c{ri + 1}_elim {hm}")
            ok, theta = self.unify_script([(A, P, ea), (B, Q, eb)], self.nm, pos)
            if not ok:
                raise Unsupported("internal: a maybe-pair does not unify")
            sp.apply(theta)
            xs = [sub(ren[v], theta) for v in r_["order"]]
            pos.append(f"rw [op_c{ri + 1} {' '.join(show(x) for x in xs)} {' '.join(hyps)}]".replace(" ]", "]"))
            node2 = sub(node, theta)
            value = kb9.subst(r_["v"], dict(zip(r_["order"], xs)))
            sp.expr = replace_all(sp.expr, node2, value)
            self.run(sp, pos)
            out.append("· " + pos[0])
            out.extend("  " + x for x in pos[1:])
            st.negs.append((ri, A, B, hm))
            hyps = hyps + [hm]
            ri += 1

    # -------------------------------------------------------------- closure of the normal forms under the product
    def nf_term(self, st: State, u) -> str:
        if is_var(u):
            for v, val in st.vals.items():
                p = find_var_path(val, u)
                if p is not None:
                    return proj(p, f"hv{v}")
            raise Unsupported("closure: a variable of the value is not inside the arguments")
        a, b = u
        parts = [self.nf_term(st, a), self.nf_term(st, b)]
        for j in range(self.k):
            h = self.known_neg(st, j, a, b)
            if h is None:
                kind, data = self.classify(st, j, a, b)
                if kind != "no":
                    raise Unsupported(f"closure: rule {j + 1} may apply inside a right side ({kind})")
                h = f"({data})"
            parts.append(h)
        return f"(nf_mk {' '.join(parts)})"

    def closure(self) -> str:
        L = ["theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by"]
        hyps = []
        st0 = State({0: 0, 1: 1}, 0, [], 0)
        for i, r_ in enumerate(self.R):
            hc = f"hc{i + 1}"
            L.append(f"  by_cases {hc} : c{i + 1} v0 v1")
            sp = st0.copy()
            pos = []
            ren, P, Q = self.renamed(r_)
            pos.append(f"obtain ⟨{', '.join(vname(ren[v]) for v in r_['order'])}, ea, eb⟩ := c{i + 1}_elim {hc}")
            ok, theta = self.unify_script([(0, P, "ea"), (1, Q, "eb")], self.nm, pos)
            if not ok:
                raise Unsupported("internal: closure unification")
            sp.apply(theta)
            xs = [sub(ren[v], theta) for v in r_["order"]]
            vac = None
            for v, val in sp.vals.items():                 # the left side itself is not a normal form: vacuous
                rd = self.redex_in(val)
                if rd is not None:
                    vac = (v, rd)
                    break
            if vac is not None:
                v, (path, j, xj) = vac
                pos.append(f"exact (nf_c{j + 1} {proj(path, 'hv' + str(v))} (c{j + 1}_intro {' '.join(show(x) for x in xj)})).elim")
            else:
                pos.append(f"rw [op_c{i + 1} {' '.join(show(x) for x in xs)} {' '.join(hyps)}]".replace(" ]", "]"))
                value = kb9.subst(r_["v"], dict(zip(r_["order"], xs)))
                pos.append(f"exact {self.nf_term(sp, value)}")
            L.append("  · " + pos[0])
            L.extend("    " + x for x in pos[1:])
            st0.negs.append((i, 0, 1, hc))
            hyps.append(hc)
        L.append(f"  rw [op_free {' '.join(hyps)}]")
        L.append(f"  exact nf_mk hv0 hv1 {' '.join(hyps)}")
        return "\n".join(L) + "\n"


# ------------------------------------------------------------------ numeric check (independent of the proof)
def op_num(R, a, b):
    for r_ in R:
        m = {}
        if kb9.match((r_["P"], r_["Q"]), (a, b), m):
            return kb9.subst(r_["v"], m)
    return (a, b)


def is_nf_num(R, t) -> bool:
    if isinstance(t, int):
        return True
    if not (is_nf_num(R, t[0]) and is_nf_num(R, t[1])):
        return False
    return all(not kb9.match((r_["P"], r_["Q"]), t, {}) for r_ in R)


def eval_num(R, t, env):
    if isinstance(t, int):
        return env[t]
    return op_num(R, eval_num(R, t[0], env), eval_num(R, t[1], env))


def rand_tree(rng, leaves: int):
    if leaves <= 1:
        return rng.randrange(3)       # concrete leaves are the ints 0..2 (not variables here)
    k = rng.randrange(1, leaves)
    return (rand_tree(rng, k), rand_tree(rng, leaves - k))


def numeric_check(R, G, nf: bool, trials: int = 300, seed: int = 0):
    """None, or a counterexample (env) on which the law fails in the model; inputs are normal forms in mode nf"""
    rng = random.Random(seed)
    nv = 1 + max([G[0]] + list(kb9.occ(G[1])))
    tested = 0
    for _ in range(trials * 20):
        env = {}
        for v in range(nv):
            t = rand_tree(rng, rng.randrange(1, 9))
            env[v] = t
        if nf and not all(is_nf_num(R, t) for t in env.values()):
            continue
        tested += 1
        try:
            val = eval_num(R, G[1], env)
        except RecursionError:
            return {"why": "recursion"}
        if val != env[G[0]]:
            return {"env": {str(k): repr(v) for k, v in env.items()}, "value": repr(val)}
        if nf and not is_nf_num(R, val):
            return {"why": "closure fails numerically", "env": {str(k): repr(v) for k, v in env.items()}}
        if tested >= trials:
            break
    return None


# ------------------------------------------------------------------ emit and check
def complete_system(eqs_text, law_text=None, max_rules=12):
    """the completed rules of the system: the completion of the given equations (texts), with the law first when it
    belongs to the system (own-target repairs)"""
    eqs = []
    if law_text is not None:
        G = parse_law(law_text)
        eqs.append((G[1], G[0]))
    eqs += [parse_law(e) for e in eqs_text]
    c = kb9.complete(eqs, max_rules=max_rules, max_steps=400, time_limit=60.0)
    if not (c["ok"] and c["rules"]):
        raise Unsupported("the completion does not end: " + c["why"])
    return list(c["rules"])


def order_rules(rules, order: str):
    rules = list(rules)
    if order == "rev":
        rules.reverse()
    elif order == "big":
        rules.sort(key=lambda lr: -kb9.size(lr[0]))
    elif order == "small":
        rules.sort(key=lambda lr: kb9.size(lr[0]))
    return rules


def emit(rules, law_text: str, ns: str, mode: str = "nf", order: str = "given", side: str = "entry",
         max_splits: int = 4000, numeric: bool = True):
    """(lean text, info).  The model is the system's; the theorem is the law (side 'mirror': the law's mirror image
    holds in the system, so the law holds in the opposite magma)."""
    nf = mode == "nf"
    G0 = parse_law(law_text)
    G = (G0[0], mirror(G0[1])) if side == "mirror" else G0
    if kb9.normalise(G[1], rules) != G[0]:
        raise Unsupported("the law does not hold by normal forms in this system")
    R = prep_rules(order_rules(rules, order))
    if numeric:
        bad = numeric_check(R, G, nf)
        if bad is not None:
            raise Unsupported(f"numeric counterexample: {json.dumps(bad)[:200]}")
    g = Gen(R, nf, max_splits)
    clo = g.closure() if nf else ""
    nv = 1 + max([G[0]] + list(kb9.occ(G[1])))
    vals = {v: v for v in range(nv)}
    st = State(vals, to_op(G[1]), [], G[0])
    out = []
    box = {}

    def work():
        try:
            g.run(st, out)
        except BaseException as e:            # noqa: BLE001  (re-raised in the caller's thread)
            box["e"] = e
    threading.stack_size(200 * 1024 * 1024)                    # Windows allows less than 256 MB
    th = threading.Thread(target=work)
    th.start()
    th.join()
    if "e" in box:
        if isinstance(box["e"], RecursionError):
            raise Unsupported("recursion")
        raise box["e"]
    binders = " ".join(f"v{i}" for i in range(nv))
    hyps = (" " + " ".join(f"(hv{i} : NF v{i})" for i in range(nv))) if nf else ""
    title = f"A term model for  {law_text}  ({len(R)} rules; mode {mode}; {'mirror image' if side == 'mirror' else 'the law itself'})"
    text = header(R, ns, title, nf)
    text += "\n" + "\n".join(g.lemma_text)
    if nf:
        text += "\n" + clo
    # heartbeats are counted per declaration: the budget of the main theorem grows with its length (a resource bound
    # only; the kernel checks the same proof).  Measured on development system p8t:12449: the default 200000 ran out
    # after about 26,600 proof lines (about 7,500 per line); here 20,000 per line, and only above 15,000 lines (version
    # 10.1, 2026-11-20 after the target run; the longest target proof, H3339, has 12,831 lines and compiled with the
    # default, so every target file is emitted exactly as by version 10.0).
    hb_line = f"set_option maxHeartbeats {20000 * len(out)} in\n" if len(out) > 15000 else ""
    text += (f"\n{hb_line}theorem law ({binders} : Tr){hyps} : {show(G[0])} = {show(to_op(G[1]))} := by\n"
             + "\n".join("  " + x for x in out) + "\n")
    F = "(fun a b => {} b a)" if side == "mirror" else "{}"
    stmt = f"∀ ({binders} : M), {show(G0[0])} = {show_f(G0[1], 'f')}"
    if nf:
        text += ("\nabbrev M : Type := {t : Tr // NF t}\n"
                 "def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩\n"
                 f"theorem law_M ({binders} : M) : {show(G[0])} = {show_f(G[1], 'mop')} :=\n"
                 f"  Subtype.ext (law {' '.join(f'v{i}.1' for i in range(nv))} {' '.join(f'v{i}.2' for i in range(nv))})\n")
        text += (f"\n/-- the model: an infinite magma (a copy of Nat inside) in which  {law_text}  holds -/\n"
                 f"theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧\n"
                 f"    {stmt} :=\n"
                 f"  ⟨M, {F.format('mop')}, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩\n")
    else:
        text += (f"\n/-- the model: an infinite magma (all binary trees) in which  {law_text}  holds -/\n"
                 f"theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧\n"
                 f"    {stmt.replace('M)', 'M)')} :=\n"
                 f"  ⟨Tr, {F.format('op')}, leaf, fun i j h => Tr.leaf.inj h, law⟩\n")
    text += f"\nend {ns}\n\n#print axioms {ns}.model\n"
    for bad_word in ("sorry", "admit", "native_decide"):
        if re.search(r"\b" + bad_word + r"\b", text):
            raise Unsupported(f"internal: the text contains {bad_word}")
    info = {"rules": len(R), "splits": g.splits, "steps": g.steps, "vars": nv, "lemmas": len(g.lemmas),
            "lemma_kinds": dict(g.lemma_kinds), "bytes": len(text.encode("utf-8"))}
    return text, info


def run_lean(path, timeout: int):
    """(exit code, output, wall seconds, cpu seconds measured by polling the process tree) or raises TimeoutExpired"""
    import psutil
    t0 = time.time()
    p = subprocess.Popen(LEAN + [str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    cpu = {}
    out_chunks = []

    def reader():
        out_chunks.append(p.stdout.read())
    th = threading.Thread(target=reader)
    th.start()
    try:
        pp = psutil.Process(p.pid)
    except Exception:                            # noqa: BLE001
        pp = None
    while p.poll() is None:
        if time.time() - t0 > timeout:
            for c in (pp.children(recursive=True) if pp else []):
                try:
                    c.kill()
                except Exception:                # noqa: BLE001
                    pass
            p.kill()
            th.join()
            raise subprocess.TimeoutExpired(LEAN, timeout)
        try:
            for c in [pp] + pp.children(recursive=True):
                ct = c.cpu_times()
                cpu[c.pid] = ct.user + ct.system
        except Exception:                        # noqa: BLE001
            pass
        time.sleep(0.25)
    th.join()
    out = (out_chunks[0] if out_chunks else b"").decode("utf-8", errors="replace")
    return p.returncode, out, round(time.time() - t0, 1), round(sum(cpu.values()), 1)


def check(rules, law_text: str, tag: str, mode="nf", order="given", side="entry", timeout: int = 300,
          folder=PROOFS, max_splits: int = 4000) -> dict:
    folder.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256((law_text + "|" + repr(rules) + f"|{mode}|{order}|{side}").encode()).hexdigest()[:10]
    ns = f"MDLab.TM10.A{h}"
    rec = {"law": law_text, "ns": ns, "file": f"TM10_{tag}_{h}.lean", "ok": False, "mode": mode, "order": order,
           "side": side, "written": K.now()}
    t0 = time.time()
    try:
        text, info = emit(rules, law_text, ns, mode, order, side, max_splits)
    except Unsupported as e:
        rec["why"] = f"unsupported: {e}"
        rec["emit_secs"] = round(time.time() - t0, 2)
        return rec
    rec["emit_secs"] = round(time.time() - t0, 2)
    rec.update(info)
    f = folder / rec["file"]
    f.write_text(text, encoding="utf-8")
    rec["sha256"] = K.sha_file(f)
    try:
        code, out, wall, cpu = run_lean(f, timeout)
    except subprocess.TimeoutExpired:
        rec["why"] = "lean timeout"
        rec["secs"], rec["cpu"] = timeout, timeout
        return rec
    rec["secs"], rec["cpu"], rec["exit"] = wall, cpu, code
    lines = out.splitlines()
    ax = [x for x in lines if "depends on axioms" in x or "does not depend on any axioms" in x]
    rec["axioms"] = sorted({a.strip() for x in ax if "[" in x for a in x.split("[", 1)[1].rstrip("]").split(",")})
    errs = [x for x in lines if re.search(r":\d+:\d+: error", x) or "declaration uses 'sorry'" in x]
    rec["ok"] = code == 0 and not errs and len(ax) == 1 and set(rec["axioms"]) <= ALLOWED
    if not rec["ok"]:
        rec["why"] = errs[0][:400] if errs else ("no axiom report" if not ax else f"axioms {rec['axioms']}")
    return rec


# ------------------------------------------------------------------ data: the term-model entries on record
def entry_sources():
    """every open entry put to the kernel by p8.repair_lean (run, l3): its systems on record and v9's outcome"""
    from p8 import cone9
    opens = cone9.open_sets()
    ol = json.loads((REPAIR / "open_lean.json").read_text())
    l3f = json.loads((REPAIR / "open_lean_l3.json").read_text())
    l3rows = {f"{r['set']}:{r['open_id']}": r for r in json.loads((REPAIR / "l3.json").read_text())["rows"]}
    ents = {}

    def ent(eid):
        if eid not in ents:
            s, j = eid.split(":")
            B = opens[s][j] if j in opens[s] else opens[s][int(j)]
            ents[eid] = {"id": eid, "set": "H" if s == "hard_all" else "O", "entry": show_law(B), "sources": [],
                         "v9": []}
        return ents[eid]
    for v in ol.values():
        e = ent(v["id"])
        e["sources"].append({"kind": "own", "law": v["law"], "eqs": [v["g"]], "with_law": True})
        e["v9"].append({"via": "run", "ok": v["ok"], "file": v["file"], "sha256": v.get("sha256"), "secs": v.get("secs"),
                        "why": v.get("why")})
    for k, v in l3f.items():
        e = ent(k)
        r = l3rows[k]
        e["sources"].append({"kind": "l3", "law": None, "eqs": r["smallest"], "with_law": False, "made_for": r["made_for"],
                             "by": r["by"]})
        e["v9"].append({"via": "l3", "ok": v["ok"], "file": v["file"], "sha256": v.get("sha256"), "secs": v.get("secs"),
                        "why": v.get("why")})
    for e in ents.values():
        e["v9_ok"] = any(x["ok"] for x in e["v9"])
    return ents


def older_entries(ids) -> dict:
    """term-model entries of the 2026-11-17 ledger that the NOTEBOOK (06:50) lists as not kernel-checked: their
    systems on record are the completed laws of runs8/tm/open_ledger.json (theorem = the entry, by normal forms) and
    the confirmed grammar hits of runs8/obgram/hits_confirmed.json (system = the law plus the hit's equation)"""
    from p8 import cone9
    opens = cone9.open_sets()
    led = json.loads((K.LAB / "runs8" / "tm" / "open_ledger.json").read_text())["rows"]
    hits = json.loads((K.LAB / "runs8" / "obgram" / "hits_confirmed.json").read_text())["rows"]
    out = {}
    for i in ids:
        s = "hard_all" if i.startswith("H") else "open_all"
        eid = f"{s}:{i}"
        B = opens[s][i] if i in opens[s] else opens[s][int(i[1:])]
        e = {"id": eid, "set": i[0], "entry": show_law(B), "sources": [], "v9": [], "v9_ok": False}
        for r in led:
            if r["set"] == s and str(r["open_id"]) == i:
                for h in r["systems"]:
                    e["sources"].append({"kind": "ledger", "law": None, "eqs": [h["G"]], "with_law": False})
        for r in hits:
            if r["id"] == eid and r.get("g"):
                e["sources"].append({"kind": "hit", "law": r["law"], "eqs": [r["g"]], "with_law": True})
        out[eid] = e
    return out


def attempts_for(e) -> list:
    """the fixed attempt list of an entry: systems on record (own target first), the side that holds by normal
    forms, mode nf then all, the four rule priorities"""
    out = []
    for src in e["sources"]:
        try:
            rules = complete_system(src["eqs"], src["law"] if src["with_law"] else None, 10 if src["with_law"] else 12)
        except Unsupported as x:
            out.append({"src": src["kind"], "skip": str(x)})
            continue
        G = parse_law(e["entry"])
        sides = [s for s, T in (("entry", G[1]), ("mirror", mirror(G[1]))) if kb9.normalise(T, rules) == G[0]]
        for side in sides:
            for mode in ("nf", "all"):
                for order in ORDERS:
                    out.append({"src": src["kind"], "rules": rules, "side": side, "mode": mode, "order": order})
    return out


# ------------------------------------------------------------------ commands
def cmd_one(a):
    rules = complete_system([x for x in a.system.split(";") if x.strip()], a.law if a.with_law else None)
    rec = check(rules, a.law, "one", a.mode, a.order, a.side, a.timeout, folder=OUT / "one")
    print(json.dumps(rec, indent=1))
    return 0 if rec["ok"] else 1


def held_out(law_text: str) -> bool:
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def dev_systems():
    """non-target development systems: repairs of development laws on record (control classes), firewall applied"""
    bad = K.firewall_keys()
    out, seen = [], set()
    for name in ("land_train.jsonl", "land_pool8_train.jsonl"):
        for x in (REPAIR / name).read_text().splitlines():
            r = json.loads(x)
            for c, v in sorted(r.get("classes", {}).items()):
                if not v["hit"]:
                    continue
                k = K.key(parse_law(r["law"]))
                if k in bad or k in seen:
                    continue
                seen.add(k)
                out.append({"id": r["id"], "law": r["law"], "g": v["hit"]["g"], "cls": c, "held": held_out(r["law"])})
    return out


def cmd_dev(a):
    """development runs on non-target systems.  --split train: tuning sample; --split held: the fixed evaluation sample
    (held-out laws, never used while tuning).  Compares with version 9 (p8.leanmodel9.emit, compiled here) when --v9."""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    systems = [s for s in dev_systems() if s["held"] == (a.split == "held")]
    systems.sort(key=lambda s: hashlib.sha256(s["id"].encode()).hexdigest())
    systems = systems[a.skip:a.skip + a.n]
    of = OUT / f"dev_{a.split}{'_mirror' if a.mirror else ''}.json"
    res = json.loads(of.read_text()) if of.exists() else {}
    for s in systems:
        key = s["id"] + "|" + s["g"]
        if key in res and not a.retry:
            continue
        row = {"id": s["id"], "law": s["law"], "g": s["g"], "cls": s["cls"]}
        try:
            rules = complete_system([s["g"]], s["law"], 10)
        except Unsupported as x:
            row["skip"] = str(x)
            res[key] = row
            of.write_text(json.dumps(res, indent=1))
            continue
        row["rules"] = len(rules)
        row["nonvar_rules"] = sum(1 for _, rr in rules if not kb9.is_var(rr))
        v10 = []
        # --mirror: the theorem is the DUAL law, proved in the opposite magma of the system (the path of the entries
        # that hold only as mirror images)
        thm, side = (show_law(dual(parse_law(s["law"]))), "mirror") if a.mirror else (s["law"], "entry")
        row["side"] = side
        for mode in ("nf", "all"):
            for order in ORDERS[:a.orders]:
                rec = check(rules, thm, "dev", mode, order, side, a.timeout, folder=OUT / "dev" / a.split)
                v10.append({k: rec.get(k) for k in ("mode", "order", "ok", "why", "secs", "cpu", "splits", "lemmas", "bytes",
                                                    "file", "sha256", "axioms", "emit_secs")})
                if rec["ok"] or ("secs" in rec and not a.all_attempts):
                    break
            if any(x["ok"] for x in v10):
                break
        row["v10"] = v10
        row["v10_ok"] = any(x["ok"] for x in v10)
        if a.v9:
            row["v9"] = v9_check(rules, s, a.timeout, a.orders)
            row["v9_ok"] = any(x["ok"] for x in row["v9"])
        res[key] = row
        of.write_text(json.dumps(res, indent=1))
        K.log(f"{s['id']:<12} rules {len(rules)} (nonvar {row['nonvar_rules']}) v10 {'OK' if row['v10_ok'] else 'no'} "
              + " ".join(f"[{x['mode']}/{x['order']} {x['secs']}s {str(x['why'] or '')[:60]}]" for x in v10)
              + (f" | v9 {'OK' if row['v9_ok'] else 'no'} " + " ".join(f"[{x['order']} {x.get('secs')}s {str(x.get('why') or '')[:50]}]" for x in row['v9']) if a.v9 else ""))
    return cmd_devtable(a)


def v9_check(rules_unused, s, timeout, n_orders):
    """version 9 as p8.repair_lean ran it (law + g, four priorities), compiled into this role's folder"""
    from p8 import leanmodel9 as V9
    out = []
    folder = OUT / "dev_v9"
    folder.mkdir(parents=True, exist_ok=True)
    V9.THEOREM_ONLY["on"] = False
    for order in ORDERS[:n_orders]:
        V9.ORDER["name"] = order
        tag = hashlib.sha256((s["law"] + "|" + s["g"] + "|" + order).encode()).hexdigest()[:10]
        ns = f"MDLab.TermModel9.A{tag}"
        try:
            text, info = V9.emit(s["law"], ns, (s["g"],))
        except V9.Unsupported as e:
            out.append({"order": order, "ok": False, "why": f"unsupported: {e}"})
            continue
        except RecursionError:
            out.append({"order": order, "ok": False, "why": "unsupported: recursion"})
            continue
        f = folder / f"TM9_{tag}.lean"
        f.write_text(text, encoding="utf-8")
        try:
            code, o, wall, cpu = run_lean(f, timeout)
        except subprocess.TimeoutExpired:
            out.append({"order": order, "ok": False, "why": "lean timeout", "secs": timeout})
            continue
        lines = o.splitlines()
        ax = [x for x in lines if "depends on axioms" in x or "does not depend on any axioms" in x]
        axioms = sorted({q.strip() for x in ax if "[" in x for q in x.split("[", 1)[1].rstrip("]").split(",")})
        errs = [x for x in lines if re.search(r":\d+:\d+: error", x)]
        ok = code == 0 and not errs and len(ax) == 1 and set(axioms) <= ALLOWED
        out.append({"order": order, "ok": ok, "why": None if ok else (errs[0][-200:] if errs else "no axiom report"),
                    "secs": wall, "cpu": cpu, "splits": info["splits"], "bytes": len(text.encode())})
        if ok:
            break
    return out


def cmd_devtable(a):
    for split in ("train", "held", "train_mirror", "held_mirror"):
        of = OUT / f"dev_{split}.json"
        if not of.exists():
            continue
        res = [r for r in json.loads(of.read_text()).values() if "v10" in r]
        n = len(res)
        ok10 = sum(1 for r in res if r["v10_ok"])
        with9 = [r for r in res if "v9" in r]
        ok9 = sum(1 for r in with9 if r["v9_ok"])
        print(f"dev {split}: systems {n}; v10 kernel-checked {ok10}/{n}" + (f"; v9 kernel-checked {ok9}/{len(with9)}" if with9 else ""))
        for r in res:
            v = next((x for x in r["v10"] if x["ok"]), r["v10"][-1])
            line = (f"  {r['id']:<12} rules {r['rules']:>2} nonvar {r['nonvar_rules']} v10 {'OK ' if r['v10_ok'] else 'no '}"
                    f"{v['mode']}/{v['order']:<5} {str(v.get('secs')):>6}s cpu {str(v.get('cpu')):>6} splits {v.get('splits')} "
                    f"{'' if r['v10_ok'] else str(v.get('why'))[:70]}")
            if "v9" in r:
                w = next((x for x in r["v9"] if x["ok"]), r["v9"][-1])
                line += f" | v9 {'OK' if r['v9_ok'] else 'no'} {w['order']} {w.get('secs')}s {'' if r['v9_ok'] else str(w.get('why'))[-60:]}"
            print(line)
    return 0


def cmd_targets(a):
    ents = entry_sources()
    rows = []
    for e in sorted(ents.values(), key=lambda e: e["id"]):
        rows.append({"id": e["id"], "set": e["set"], "entry": e["entry"], "v9_ok": e["v9_ok"],
                     "sources": [{k: v for k, v in s.items()} for s in e["sources"]], "v9": e["v9"]})
    (OUT / "entries.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=1))
    ex = [r for r in rows if not r["v9_ok"]]
    print(f"term-model entries put to the kernel by v9: {len(rows)} (H {sum(r['set'] == 'H' for r in rows)}, "
          f"O {sum(r['set'] == 'O' for r in rows)}); kernel-checked by v9: {len(rows) - len(ex)}; exact-only: {len(ex)} "
          f"(H {sum(r['set'] == 'H' for r in ex)}, O {sum(r['set'] == 'O' for r in ex)})")
    for r in ex:
        print(f"  {r['id']:<16} {r['entry']:<48} v9: " + "; ".join(f"{x['via']}: {str(x['why'])[-70:]}" for x in r["v9"]))
    return 0


def v9_class(why: str, file: str):
    """the failure class of a version-9 attempt, from its stored reason and (for grind) the failing line of its file"""
    w = str(why or "")
    if "branch ends in" in w:
        return "F3 law fails on non-normal-form trees (carrier = all trees)"
    if "case splits" in w:
        return "F4 split limit (150)"
    if "grind" in w:
        m = re.search(r"\.lean:(\d+):\d+: error", w)
        kind = "?"
        f = K.LAB / "proofs" / "phase8" / "auto" / (file or "")
        if m and file and f.exists():
            lines = f.read_text(encoding="utf-8").splitlines()
            n = int(m.group(1)) - 1
            ctx = "\n".join(lines[max(0, n - 8):n + 1])
            kind = "refinement equality (have e : t = v := by grind)" if ":= by grind" in lines[n] + lines[n - 1] else \
                   ("refutation (sizes of whole equations, then grind)" if "grind [sz]" in ctx else "?")
        return f"F1 grind failed: {kind}"
    if "timeout" in w:
        t = re.search(r"timeout at `([^`]+)`", w)
        return f"F2 heartbeat timeout at {t.group(1) if t else '?'}"
    if "does not end" in w:
        return "F0 completion did not end"
    return "other: " + w[:60]


def cmd_diagnose(a):
    ents = entry_sources()
    rows = []
    for e in sorted(ents.values(), key=lambda e: e["id"]):
        if e["v9_ok"]:
            continue
        rows.append({"id": e["id"], "set": e["set"], "entry": e["entry"],
                     "v9": [{"via": x["via"], "class": v9_class(x["why"], x["file"]), "why": str(x["why"])[-160:]} for x in e["v9"]]})
    (OUT / "diagnosis.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=1))
    cnt = {}
    for r in rows:
        for x in r["v9"]:
            c = x["class"].split(":")[0] if x["class"].startswith("F1") else x["class"]
            cnt[c] = cnt.get(c, 0) + 1
    print(f"exact-only entries: {len(rows)} (H {sum(r['set'] == 'H' for r in rows)}, O {sum(r['set'] == 'O' for r in rows)}); "
          f"failed v9 attempts by class (one per system on record):")
    for c, n in sorted(cnt.items()):
        print(f"  {n:>3}  {c}")
    sub_ = {}
    for r in rows:
        for x in r["v9"]:
            if x["class"].startswith("F1"):
                sub_[x["class"]] = sub_.get(x["class"], 0) + 1
    for c, n in sorted(sub_.items()):
        print(f"       {n:>3}  {c}")
    for r in rows:
        print(f"  {r['id']:<16}{r['set']:<3}" + " | ".join(f"{x['via']}: {x['class']}" for x in r["v9"]))
    return 0


def cmd_run(a):
    """the exact-only entries (or --regress: a fixed sample of v9-certified entries) with the fixed attempt list;
    resumable; stops when the CPU seconds of this command's Lean runs on targets reach --cap"""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    ents = entry_sources()
    if a.older:
        ents = older_entries(a.older.split(","))
        todo = sorted(ents.values(), key=lambda e: e["id"])
        of = OUT / "run_older.json"
    elif a.regress:
        cands = sorted([e for e in ents.values() if e["v9_ok"]], key=lambda e: hashlib.sha256(e["id"].encode()).hexdigest())
        todo = cands[:a.regress]
        of = OUT / "regress.json"
    else:
        todo = sorted([e for e in ents.values() if not e["v9_ok"]], key=lambda e: e["id"])
        of = OUT / "run_targets.json"
    res = json.loads(of.read_text()) if of.exists() else {"cpu_used": 0.0, "rows": {}}
    for e in todo:
        if e["id"] in res["rows"] and (res["rows"][e["id"]]["ok"] or res["rows"][e["id"]].get("final")):
            continue
        if res["cpu_used"] >= a.cap:
            K.log(f"CPU cap reached ({res['cpu_used']:.0f} s of {a.cap} s): stopping; rerun to resume")
            break
        tries = []
        lean_runs = 0
        ok = None
        for att in attempts_for(e):
            if "skip" in att:
                tries.append({"src": att["src"], "why": att["skip"]})
                continue
            if lean_runs >= a.max_lean:
                break
            rec = check(att["rules"], e["entry"], e["id"].replace(":", "_"), att["mode"], att["order"], att["side"],
                        a.timeout)
            rec["src"] = att["src"]
            tries.append({k: rec.get(k) for k in ("src", "side", "mode", "order", "ok", "why", "secs", "cpu", "splits",
                                                   "lemmas", "bytes", "file", "sha256", "axioms", "rules", "emit_secs")})
            res["cpu_used"] += rec.get("emit_secs") or 0.0              # the Python side is charged too
            if "secs" in rec:
                lean_runs += 1
                res["cpu_used"] += max(rec.get("cpu") or 0, 0) or rec["secs"]
            if rec["ok"]:
                ok = rec
                break
        row = {"id": e["id"], "set": e["set"], "entry": e["entry"], "before": "kernel" if e["v9_ok"] else "exact only",
               "ok": ok is not None, "tries": tries, "final": True, "when": K.now()}
        if ok:
            row.update({"file": "proofs/phase8/tm10/" + ok["file"], "sha256": ok["sha256"], "axioms": ok["axioms"],
                        "secs": ok["secs"], "cpu": ok["cpu"], "mode": ok["mode"], "side": ok["side"], "src": ok["src"],
                        "order": ok["order"]})
        res["rows"][e["id"]] = row
        of.write_text(json.dumps(res, indent=1))
        K.log(f"{e['id']:<16} {'KERNEL OK' if ok else 'no certificate':<15} "
              + (f"{ok['src']}/{ok['side']}/{ok['mode']}/{ok['order']} {ok['secs']} s cpu {ok['cpu']} splits {ok['splits']}" if ok else
                 " ".join(f"[{t.get('src')}/{t.get('mode')}/{t.get('order')} {t.get('secs')} {str(t.get('why'))[:50]}]" for t in tries[-3:]))
              + f"   (target CPU used {res['cpu_used']:.0f} s)")
    return cmd_table(a)


def statement_law(text: str):
    """the law stated by `theorem model` of a v10 file, parsed back into a canonical law (f -> *)"""
    m = re.search(r"∀ \(([v0-9 ]+) : M\), (v\d+) = (.*?) :=\n", text, re.S)
    if not m:
        return None
    rhs = m.group(3).strip()
    tok = re.findall(r"\(|\)|f|v\d+", rhs)

    def parse(i):
        if tok[i] == "(":
            assert tok[i + 1] == "f"
            a, i = parse(i + 2)
            b, i = parse(i)
            assert tok[i] == ")"
            return f"({a}*{b})", i + 1
        return tok[i], i + 1
    t, i = parse(0)
    assert i == len(tok)
    return parse_law(f"{m.group(2)} = {t}")


def cmd_verify(a):
    """for every kernel-checked file of the runs: the file on disk has the recorded sha256, its `model` statement is
    the entry (up to renaming), and it contains no sorry/admit/native_decide (no Lean run)"""
    bad = 0
    n = 0
    for name in ("run_targets.json", "regress.json", "run_older.json"):
        of = OUT / name
        if not of.exists():
            continue
        for r in json.loads(of.read_text())["rows"].values():
            if not r["ok"]:
                continue
            n += 1
            f = K.LAB / r["file"]
            text = f.read_text(encoding="utf-8")
            sha_ok = K.sha_file(f) == r["sha256"]
            law = statement_law(text)
            law_ok = law is not None and law == parse_law(r["entry"])
            clean = not re.search(r"\b(sorry|admit|native_decide)\b", text)
            ok = sha_ok and law_ok and clean
            bad += not ok
            print(f"  {r['id']:<16} sha256 {'ok' if sha_ok else 'MISMATCH'}  statement {'= entry' if law_ok else 'DIFFERS'}  "
                  f"{'clean' if clean else 'FORBIDDEN WORD'}  {r['file']}")
    print(f"verified {n - bad} of {n} kernel-checked files")
    return 0 if bad == 0 else 1


def alps_labels() -> dict:
    """class_key -> sorted ALPS status labels of the laws in that duality class (runs8/alps_status.json: law texts
    and status labels only)"""
    out = {}
    for r in json.loads((K.LAB / "runs8" / "alps_status.json").read_text())["rows"]:
        try:
            k = K.key(parse_law(r["law"]))
        except Exception:                        # noqa: BLE001
            continue
        out.setdefault(k, set()).add(r["status"])
    return {k: sorted(v) for k, v in out.items()}


def cmd_status(a):
    """all term-model entries put to the kernel (v9 and v10): ALPS label of the class and what the kernel certificate
    settles -> runs8/swarm/B3/status.json"""
    ents = entry_sources()
    lab = alps_labels()
    rt = json.loads((OUT / "run_targets.json").read_text())["rows"] if (OUT / "run_targets.json").exists() else {}
    rg = json.loads((OUT / "regress.json").read_text())["rows"] if (OUT / "regress.json").exists() else {}
    if (OUT / "run_older.json").exists():
        ro = json.loads((OUT / "run_older.json").read_text())["rows"]
        ents.update(older_entries([k.split(":")[1] for k in ro]))
        rt = {**rt, **ro}
    rows = []
    for e in sorted(ents.values(), key=lambda e: e["id"]):
        k = K.key(parse_law(e["entry"]))
        labels = lab.get(k, [])
        v9 = next((x for x in e["v9"] if x["ok"]), None)
        v10 = rt.get(e["id"]) if e["id"] in rt else rg.get(e["id"])
        v10_ok = bool(v10 and v10["ok"])
        kernel = v9 is not None or v10_ok
        if not kernel:
            meaning = "exact only (no kernel certificate)"
        elif e["set"] == "H" and "NO_FINITE_MODEL" in labels:
            meaning = "Austin: kernel-checked infinite model + ALPS certificate that every finite model is trivial"
        elif "OPEN" in labels:
            meaning = "not trivial: kernel-checked infinite model (the finite question stays open)"
        else:
            meaning = "kernel-checked infinite model; ALPS labels " + ",".join(labels)
        rows.append({"id": e["id"], "set": e["set"], "entry": e["entry"], "alps": labels, "v9_kernel": v9 is not None,
                     "v10_kernel": v10_ok, "v10_file": v10.get("file") if v10_ok else None,
                     "v10_sha256": v10.get("sha256") if v10_ok else None, "kernel": kernel, "meaning": meaning})
    (OUT / "status.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=1))
    n = len(rows)
    kn = [r for r in rows if r["kernel"]]
    print(f"term-model entries: {n} (H {sum(r['set'] == 'H' for r in rows)}, O {sum(r['set'] == 'O' for r in rows)}); "
          f"kernel-checked by v9 {sum(r['v9_kernel'] for r in rows)}; by v10 only {sum(r['v10_kernel'] and not r['v9_kernel'] for r in rows)}; "
          f"kernel-checked now {len(kn)}; exact only {n - len(kn)}")
    by = {}
    for r in kn:
        by[r["meaning"]] = by.get(r["meaning"], 0) + 1
    for m, c in sorted(by.items()):
        print(f"  {c:>3}  {m}")
    for r in rows:
        print(f"  {r['id']:<16}{r['set']:<3}{','.join(r['alps']):<18}{'v9' if r['v9_kernel'] else '  '} {'v10' if r['v10_kernel'] else '   '}  {r['meaning'][:60]}")
    return 0


def cmd_reemit(a):
    """reproducibility without Lean: re-emit every kernel-checked file of the runs with the current emitter and the
    recorded attempt (system, side, mode, order); the text must have the recorded sha256"""
    ents = entry_sources()
    t0 = time.process_time()
    same = n = 0
    for name in ("run_targets.json", "regress.json", "run_older.json"):
        of = OUT / name
        if not of.exists():
            continue
        if name == "run_older.json":
            ents.update(older_entries([k.split(":")[1] for k in json.loads(of.read_text())["rows"]]))
        for r in sorted(json.loads(of.read_text())["rows"].values(), key=lambda r: r["id"]):
            if not r["ok"]:
                continue
            n += 1
            e = ents[r["id"]]
            src = next(s for s in e["sources"] if s["kind"] == r["src"])
            rules = complete_system(src["eqs"], src["law"] if src["with_law"] else None, 10 if src["with_law"] else 12)
            h = hashlib.sha256((e["entry"] + "|" + repr(rules) + f"|{r['mode']}|{r['order']}|{r['side']}").encode()).hexdigest()[:10]
            text, _ = emit(rules, e["entry"], f"MDLab.TM10.A{h}", r["mode"], r["order"], r["side"])
            # check() writes with Path.write_text, which turns "\n" into os.linesep (CRLF on Windows)
            import os
            sha = hashlib.sha256(text.replace("\n", os.linesep).encode("utf-8")).hexdigest()
            ok = sha == r["sha256"]
            same += ok
            print(f"  {r['id']:<16} {'identical' if ok else 'DIFFERENT'}  {sha[:16]}")
    print(f"re-emitted {n}; byte-identical to the kernel-checked files {same}; Python CPU {time.process_time() - t0:.1f} s")
    return 0 if same == n else 1


def cmd_mdtables(a):
    """markdown tables for the role report, computed from the stored files only"""
    import statistics
    ents = entry_sources()
    st = {r["id"]: r for r in json.loads((OUT / "status.json").read_text())["rows"]} if (OUT / "status.json").exists() else {}
    tt = {}
    for f in ("tt_check_27.txt", "tt_check_v9H.txt", "tt_check_older.txt"):
        p = OUT / f
        if p.exists():
            for x in p.read_text(encoding="utf-8-sig", errors="replace").splitlines():      # PowerShell writes a BOM
                if x.startswith("{"):
                    d = json.loads(x)
                    tt[d["id"]] = d["trace_tree"]
    for name, title in (("run_targets.json", "Exact-only entries (v9 failed): v10 result"),
                        ("regress.json", "Regression sample (v9 certified): v10 result"),
                        ("run_older.json", "Older exact-only term models (2026-11-17 ledger): v10.1 result")):
        of = OUT / name
        if not of.exists():
            continue
        res = json.loads(of.read_text())
        if name == "run_older.json":
            ents.update(older_entries([k.split(":")[1] for k in res["rows"]]))
        rows = sorted(res["rows"].values(), key=lambda r: r["id"])
        print(f"\n**{title}** ({len(rows)} entries; kernel-checked {sum(r['ok'] for r in rows)}; "
              f"CPU charged to the target budget {res['cpu_used']:.0f} s)\n")
        print("| entry | set | ALPS label | status before | status after | system / side / mode | v9 splits | v10 splits | wall s | CPU s | file sha256 (first 16) | axioms | Trace-Tree check |")
        print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
        walls, cpus = [], []
        for r in rows:
            e = ents[r["id"]]
            v9s = "/".join(str(x.get("splits") if x.get("splits") is not None else "-") for x in
                           [next((v for v in json.loads((REPAIR / ("open_lean.json" if x["via"] == "run" else "open_lean_l3.json")).read_text()).values()
                                  if v["id"] == r["id"]), {}) for x in e["v9"]]) or "-"
            ok = r["ok"]
            if ok:
                walls.append(r["secs"])
                cpus.append(r["cpu"])
                t = next(x for x in r["tries"] if x.get("ok"))
            print(f"| {r['id'].split(':')[1]} | {r['set']} | {','.join(st.get(r['id'], {}).get('alps', []))} | {r['before']} | "
                  f"{'kernel' if ok else 'exact only'} | {r.get('src', '-')}/{r.get('side', '-')}/{r.get('mode', '-')} | {v9s} | "
                  f"{t.get('splits') if ok else '-'} | {r.get('secs', '-')} | {r.get('cpu', '-')} | "
                  f"{(r.get('sha256') or '-')[:16]} | {','.join(r.get('axioms') or [])} | {tt.get(r['id'].split(':')[1], 'not checkable (id not on the frozen list)')} |")
        if walls:
            print(f"\nmedian wall {statistics.median(walls):.1f} s, median CPU {statistics.median(cpus):.1f} s, "
                  f"max wall {max(walls):.1f} s, max CPU {max(cpus):.1f} s, total CPU of the kernel-checked compiles {sum(cpus):.0f} s")
    ctl = OUT / "tt_check_control_H.txt"
    if ctl.exists():
        c = [json.loads(x)["trace_tree"] for x in ctl.read_text(encoding="utf-8-sig", errors="replace").splitlines() if x.startswith("{")]
        print(f"\n(Trace-Tree column: the verdict of tools.tt_check; on {len(c)} arbitrary hard-tier control ids it answers "
              f"'settled' {c.count('settled')} times, so for H entries the verdict carries no information.)")
    for split in ("train", "held"):
        of = OUT / f"dev_{split}.json"
        if not of.exists():
            continue
        allr = [r for r in json.loads(of.read_text()).values() if "v10" in r]
        parts = [("", allr)] if split == "train" else [(" (sample 1, with the v9 comparison)", [r for r in allr if "v9" in r]),
                                                      (" (sample 2, fresh, v10.1 only)", [r for r in allr if "v9" not in r])]
        for lab_, res in parts:
            if not res:
                continue
            with9 = [r for r in res if "v9" in r]
            print(f"\ndev {split}{lab_}: {len(res)} systems; v10 kernel-checked {sum(r['v10_ok'] for r in res)}"
                  + (f"; v9 kernel-checked {sum(r['v9_ok'] for r in with9)} of {len(with9)}" if with9 else "")
                  + f"; systems with non-variable right sides {sum(1 for r in res if r['nonvar_rules'])}"
                  + f"; v10 failures: {[r['id'] for r in res if not r['v10_ok']]}")
    return 0


def cmd_table(a):
    for name, title in (("run_targets.json", "exact-only entries (v9 failed)"), ("regress.json", "regression sample (v9 compiled)"),
                        ("run_older.json", "older exact-only term models (2026-11-17 ledger)")):
        of = OUT / name
        if not of.exists():
            continue
        res = json.loads(of.read_text())
        rows = sorted(res["rows"].values(), key=lambda r: r["id"])
        ok = [r for r in rows if r["ok"]]
        print(f"{title}: {len(rows)} run; kernel-checked now {len(ok)} "
              f"(H {sum(1 for r in ok if r['set'] == 'H')}, O {sum(1 for r in ok if r['set'] == 'O')}); "
              f"target CPU used {res['cpu_used']:.0f} s")
        print(f"  {'id':<16}{'set':<4}{'before':<12}{'after':<12}{'via':<22}{'wall s':>8}{'cpu s':>8}  sha256 / why")
        for r in rows:
            if r["ok"]:
                print(f"  {r['id']:<16}{r['set']:<4}{r['before']:<12}{'KERNEL':<12}{r['src'] + '/' + r['side'] + '/' + r['mode'] + '/' + r['order']:<22}"
                      f"{r['secs']:>8}{r['cpu']:>8}  {r['sha256'][:16]} {','.join(r['axioms'])}")
            else:
                t = r["tries"][-1] if r["tries"] else {}
                print(f"  {r['id']:<16}{r['set']:<4}{r['before']:<12}{'exact only':<12}{'':<22}{'':>8}{'':>8}  {str(t.get('why'))[:90]}")
    return 0


def main(argv=None):
    sys.setrecursionlimit(100000)
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["one", "dev", "devtable", "targets", "diagnose", "run", "verify", "status", "mdtables",
                                    "reemit", "table"])
    ap.add_argument("law", nargs="?", default="")
    ap.add_argument("--system", default="")
    ap.add_argument("--with-law", action="store_true")
    ap.add_argument("--mode", default="nf", choices=["nf", "all"])
    ap.add_argument("--order", default="given", choices=list(ORDERS))
    ap.add_argument("--side", default="entry", choices=["entry", "mirror"])
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--split", default="train", choices=["train", "held"])
    ap.add_argument("--n", type=int, default=12)
    ap.add_argument("--skip", type=int, default=0)
    ap.add_argument("--orders", type=int, default=4)
    ap.add_argument("--v9", action="store_true")
    ap.add_argument("--mirror", action="store_true")
    ap.add_argument("--retry", action="store_true")
    ap.add_argument("--all-attempts", action="store_true")
    ap.add_argument("--regress", type=int, default=0)
    ap.add_argument("--older", default="", help="ids of 2026-11-17 ledger entries listed as not kernel-checked")
    ap.add_argument("--cap", type=float, default=1200.0, help="CPU seconds of Lean runs on targets (this file)")
    ap.add_argument("--max-lean", type=int, default=3, help="Lean compiles per entry")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
