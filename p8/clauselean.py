r"""p8/clauselean.py -- certificate-driven Lean 4 kernel replay of clause models (role B1, swarm 2026-11-20).

WHAT IT DOES.  protected/phase6/clause6.check_law is a sound but unverified checker (A2: "checker-accepted").  This
module re-runs the SAME case analysis with full logging (a certificate) and translates the certificate into a core
Lean 4 file (no Mathlib, no imports) that the kernel checks.  The generator is untrusted: a file counts only if
`lean` exits 0, the file contains no sorry/admit/native_decide, and `#print axioms` shows only propext,
Classical.choice, Quot.sound.

THE MODEL (literal semantics of clause6's docstring).  Carrier `Tree` (atoms indexed by Nat, one binary `node`).
For a program with clauses  S(p1,q1,h1) & ... & S(pm,qm,hm) => C(pL,pR,pO)  the least fixed point is the mutual
inductive pair
    S a b o  :=  free : S a b (node a b)        |  exc : C a b o -> S a b o
    C a b o  :=  one constructor per clause, with the clause variables as implicit binders.
`op a b := if h : (exists o, C a b o) then Classical.choose h else node a b`.

THE CERTIFICATE (mirrors check_F, check_law, _fires, _premises, _possible line by line; same clause order, same
fresh-variable discipline, same depth and branch limits).  Recorded per step:
  F      for each clause pair i <= j: whether the head inputs unify (and at which equation the unification fails),
         and the exploration tree of the premises (Raw / each clause; closed by "outputs syntactically equal").
  LAW    per node of the law's right side (post order): FIRE (clause, premise justifications Raw / fact j) or SPLIT
         (free branch; for each clause: unification failure point, or REFUTED obligations (the _possible tree), or
         the continued branch).  ROOT: the firing clause and its justifications.
  REFUTE the _possible recursion that returned False: first atom split into Raw / clause alternatives, each closed
         by unification failure, by the refutation of the clause's premises (depth > 0), or by the refutation of
         the remaining atoms; or a BACK-LINK to an ancestor goal that embeds (cyclic back-link rule).

THE LEAN PROOF (one tactic step per certificate step; all case splits are explicit disjunctions, so the goal
structure is known in advance and never depends on what Lean closes automatically):
  S_inv : S a b o -> o = node a b \/ C a b o
  C_inv : C a b o -> \/_k (exists v.., a = pL_k /\\ b = pR_k /\\ o = pO_k /\\ S-premises_k)
  C_fun : functionality, replaying the F certificate; leaves close by `rfl`
  law_gen x.. w.. (hw_i : op A_i B_i = w_i) : w_root = x  -- every product generalised to a variable w_i
      FIRE   have e := fire hw_i (C.c_k <premise proofs: S.free _ _ | fact s_j>); subst e
      SPLIT  rcases S_inv s_i with e | hc;  free: subst e;  clause k: rcases C_inv hc, `cases` on the head
             equations (Lean's unifier: injection, substitution, constructor clash, acyclicity = occurs check),
             then either the refutation of the joint obligations or the continued branch.
      ROOT   exact fire hw_root (C.c_k ...)
  Tree variables are never named after a case split (Lean may substitute in either direction); only hypotheses
  are named, and every name is globally unique.
  BACK-LINKS (cyclic rule of _possible) need a well-founded induction on derivation size: the refutation of an
  obligation set whose tree uses back-links is replayed with size-indexed copies SN/CN of S/C (Nat index = number
  of derivation nodes) inside a strong induction on the total size; a back-link leaf applies the induction
  hypothesis to the embedded atoms.  (See `REF_IND` below.)

ORIENTATION.  A program certified for dual(law) gives the model op'(a,b) = op(b,a) of the law; `solution` states
ALPS's Problem.AustinGoal for the law as written (statement text: p8.lean_cert.problem_header).

HUMAN/AGENT-WRITTEN MACHINERY (credit, INVARIANTS A1): this generator, its Lean prelude and the proof schema were
written by the lab agent in role B1 on 2026-11-20 and developed on non-target programs only
(runs8/clause/rows_clause.json).  It proposes nothing: it replays certificates of programs that a proposer produced
and that clause6.check_law accepted.  Ideas taken from p8/austin_lean_b.py (mutual S/C, opOf with Classical.choose,
ALPS header) are credited to that file.

CLI (from lab/, PYTHONPATH as usual):
  python -m p8.clauselean one --law "x = ..." --program "S(..) => C(..)" [--orientation law|dual] --out DIR
  python -m p8.clauselean agree --out runs8/swarm/B1/agree.jsonl       (re-implementation vs check_law, archive)
  python -m p8.clauselean dev --out runs8/swarm/B1/dev.jsonl           (non-target archive -> Lean, resumable)
  python -m p8.clauselean batch --out runs8/swarm/B1/targets.jsonl --cap-cpu-min 25   (frozen generator, targets)
  python -m p8.clauselean table --inp FILE.jsonl
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from protected.phase5.rewrite5 import unify, subst, match
from protected.phase5.terms5 import parse_law, show_law, dual, mirror, var_list
from protected.phase6 import clause6 as C6
from protected.phase6.clause6 import Clause, OFF, OFF2, BR, tvars, is_var, internal_nodes
from protected.phase6.clausedsl6 import parse_program, show_program, nvars

sys.setrecursionlimit(50000)

GEN_VERSION = "B1-clauselean-v3"     # v3 (14:35): time budgets in the refutation search (faithful-DAG fallback)
try:
    GEN_SHA = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
except Exception:  # noqa: BLE001
    GEN_SHA = None
LEAN = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class TooManyBranches(Exception):
    pass


class Unsupported(Exception):
    pass


# ====================================================================================== the logged re-implementation
def _ren(t, k):
    return C6._ren(t, k)


def _compose(sigma, mu):
    return C6._compose(sigma, mu)


def _clausevars(t):
    return {v for v in tvars(t) if OFF <= v < OFF2}


def _renamed(c, k):
    return Clause([(_ren(p, k), _ren(q, k), _ren(h, k)) for p, q, h in c.prem], tuple(_ren(u, k) for u in c.head))


def _pairs(ts):
    """Right-nested pairing of a list of terms (for joint unification of several equations)."""
    return ts[0] if len(ts) == 1 else (ts[0], _pairs(ts[1:]))


def _fail_prefix(eqs):
    """eqs: [(lhs, rhs)] in the order Lean's `cases` processes them.  Index of the first equation at which the
    cumulative unification fails, or None if all of them unify jointly."""
    for n in range(1, len(eqs) + 1):
        if unify(_pairs([l for l, _ in eqs[:n]]), _pairs([r for _, r in eqs[:n]])) is None:
            return n - 1
    return None


# ---------------------------------------------------------------- F (functionality), as clause6.check_F
def check_F_cert(clauses, depth: int = 2, stats=None):
    fresh = [BR + 500_000_000]
    clauses = C6._norm(clauses)
    pairs = []
    for i, c1 in enumerate(clauses):
        for j in range(i, len(clauses)):
            c2 = clauses[j]
            k = fresh[0]
            fresh[0] += 1_000
            c2r = _renamed(c2, k)
            mu = unify((c1.head[0], c1.head[1]), (c2r.head[0], c2r.head[1]))
            if mu is None:
                pairs.append({"i": i, "j": j,
                              "fail": _fail_prefix([(c1.head[0], c2r.head[0]), (c1.head[1], c2r.head[1])])})
                continue
            goals = [(g, depth) for g in c1.prem] + [(g, depth) for g in c2r.prem]
            try:
                ok, tree = _F_explore(goals, mu, c1.head[2], c2r.head[2], clauses, fresh, [0], stats)
            except TooManyBranches:
                return False, "functionality: too many branches", None
            if not ok:
                return False, "two clause instances may give different outputs for the same inputs", None
            pairs.append({"i": i, "j": j, "fail": None, "tree": tree})
    return True, "ok", pairs


def _F_explore(goals, sigma, o1, o2, clauses, fresh, count, stats):
    count[0] += 1
    if count[0] > 20000:
        raise TooManyBranches()
    if stats is not None:
        stats["F_nodes"] = stats.get("F_nodes", 0) + 1
    if subst(o1, sigma) == subst(o2, sigma):
        return True, {"t": "eq"}
    if not goals:
        return False, None
    (p, q, h), d = goals[0]
    rest = goals[1:]
    p, q, h = subst(p, sigma), subst(q, sigma), subst(h, sigma)
    node = {"t": "split", "alts": []}
    mu = unify(h, (p, q))                             # Raw
    if mu is not None:
        ok, sub = _F_explore(rest, _compose(sigma, mu), o1, o2, clauses, fresh, count, stats)
        if not ok:
            return False, None
        node["raw"] = {"next": sub}
    else:
        node["raw"] = {"fail": True}
    for ci, c in enumerate(clauses):                  # produced by a clause instance
        k = fresh[0]
        fresh[0] += 1_000
        cr = _renamed(c, k)
        mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
        if mu is None:
            node["alts"].append({"c": ci, "fail": _fail_prefix([(p, cr.head[0]), (q, cr.head[1]),
                                                                  (h, cr.head[2])])})
            continue
        more = [(g, d - 1) for g in cr.prem] if d > 0 else []
        ok, sub = _F_explore(more + rest, _compose(sigma, mu), o1, o2, clauses, fresh, count, stats)
        if not ok:
            return False, None
        node["alts"].append({"c": ci, "more": d > 0, "next": sub})
    return True, node


# ---------------------------------------------------------------- firing, as clause6._fires / _premises
def _fires(A, B, clauses, facts, sigma):
    for ci, c in enumerate(clauses):
        th = match((c.head[0], c.head[1]), (A, B), {})
        if th is None:
            continue
        res = _premises(c.prem, 0, th, facts, sigma, ())
        if res is not None:
            th2, justs = res
            return ci, list(justs), subst(c.head[2], th2)
    return None


def _premises(prem, i, th, facts, sigma, justs):
    if i == len(prem):
        return th, justs
    p, q, h = prem[i]
    pp, qq = subst(p, th), subst(q, th)
    if not _clausevars(pp) and not _clausevars(qq):
        t2 = dict(th)
        if match(h, (pp, qq), t2) is not None:
            r = _premises(prem, i + 1, t2, facts, sigma, justs + (("raw",),))
            if r is not None:
                return r
    for fi, (a, b, v) in enumerate(facts):
        a, b, v = subst(a, sigma), subst(b, sigma), subst(v, sigma)
        t2 = dict(th)
        if match((p, (q, h)), (a, (b, v)), t2) is not None:
            r = _premises(prem, i + 1, t2, facts, sigma, justs + (("fact", fi),))
            if r is not None:
                return r
    return None


# ---------------------------------------------------------------- obligations, as clause6._possible
def _embeds_map(g, goal, th=None, used=()):
    """clause6._embeds with the witness: (rho, positions) such that rho(g[k]) = goal[positions[k]], positions
    distinct; same search order as clause6._embeds (first success)."""
    if not g:
        return (th or {}), list(used)
    for j, a in enumerate(goal):
        if j in used:
            continue
        t2 = match(g[0], a, dict(th or {}))
        if t2 is not None:
            r = _embeds_map(g[1:], goal, t2, used + (j,))
            if r is not None:
                return r
    return None


def _possible(prem, sigma, clauses, depth, fresh, anc=(), stats=None):
    """Returns (satisfiable?, refutation tree if not)."""
    if stats is not None:
        stats["P_nodes"] = stats.get("P_nodes", 0) + 1
    if not prem:
        return True, None
    goal = [subst((p, (q, h)), sigma) for p, q, h in prem]
    for ai, g in enumerate(anc):
        if len(g) <= len(goal):
            m = _embeds_map(g, goal)
            if m is not None:
                if stats is not None:
                    stats["backlinks"] = stats.get("backlinks", 0) + 1
                return False, {"t": "back", "anc": ai, "pos": m[1], "n": len(goal)}
    anc = anc + (goal,)
    p, q, h = prem[0]
    p, q, h = subst(p, sigma), subst(q, sigma), subst(h, sigma)
    node = {"t": "split", "n": len(goal), "alts": [], "goal": goal}
    mu = unify(h, (p, q))
    if mu is not None:
        r, sub = _possible(prem[1:], _compose(sigma, mu), clauses, depth, fresh, anc, stats)
        if r:
            return True, None
        node["raw"] = {"next": sub}
    else:
        node["raw"] = {"fail": True}
    for ci, c in enumerate(clauses):
        k = fresh[0]
        fresh[0] += 1_000
        cr = _renamed(c, k)
        mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
        if mu is None:
            node["alts"].append({"c": ci, "fail": _fail_prefix([(p, cr.head[0]), (q, cr.head[1]),
                                                                  (h, cr.head[2])])})
            continue
        s2 = _compose(sigma, mu)
        if depth > 0:
            r1, sub1 = _possible(cr.prem, s2, clauses, depth - 1, fresh, anc, stats)
            if not r1:
                node["alts"].append({"c": ci, "via": "prem", "next": sub1})
                continue
        r2, sub2 = _possible(prem[1:], s2, clauses, depth, fresh, anc, stats)
        if r2:
            return True, None
        node["alts"].append({"c": ci, "via": "rest", "next": sub2})
    return False, node


# ---------------------------------------------------------------- a smaller refutation of the same obligations
SR_BASE = 2_000_000_000


class _Budget(Exception):
    pass


INF = 10 ** 9


class RefEngine:
    """Search for SMALL refutations of lists of S-atoms, with a lemma table shared by all refutations of one
    program (any refutation is fine for Lean: the kernel checks it).  Calculus (sound; argument in the report):
    at a node with atoms G (all variables existential), pick a non-dead atom a = S(p,q,h):
      Raw child:      (G - a) mu      with mu = mgu(h, <p,q>)
      clause child k: (G - a + prem_k) mu  with mu = mgu((p,q,h), head_k)  (clause renamed apart)
    A child whose unifier does not exist is closed.  Leaves: LEMMA (an earlier refuted goal embeds injectively into
    G), BACK-LINK (an ancestor's goal embeds; needs induction on the total derivation size, which strictly decreases
    along every edge), or an atom with no surviving alternative.  An atom S(p,q,h) whose h is a variable occurring
    nowhere else is DEAD (always satisfiable by Raw) and is never split.
    Every refuted node whose subtree has no back-link above it and at least `lemma_min` nodes becomes a table lemma;
    a lemma without back-links is stated over its CORE (the atoms its proof actually touches).
    Search: iterative deepening on the number of clause inversions on a path; the atom with the fewest surviving
    alternatives (then fewest new atoms) first, then the next `width - 1` atoms."""

    def __init__(self, clauses, max_depth=3, width=2, budget=40000, max_atoms=24, lemma_min=3, time_limit=8.0,
                 prefer_closing=True):
        self.cl = clauses
        self.max_depth, self.width, self.budget, self.max_atoms = max_depth, width, budget, max_atoms
        self.lemma_min = lemma_min
        self.prefer_closing = prefer_closing
        self.time_limit = time_limit          # v3: CPU seconds per refute() call (then: None -> faithful fallback)
        self.deadline = None
        self.fresh = SR_BASE
        self.nodes = 0
        self.table = []
        self.keys = {}
        self.total_nodes = 0

    # ------------------------------------------------------------ public
    def refute(self, goal):
        """Returns (lemma id, positions of goal atoms used) or None (search space or time budget exhausted)."""
        goal = list(goal)
        self.deadline = time.process_time() + self.time_limit if self.time_limit else None
        for d in range(1, self.max_depth + 1):
            self.nodes = 0
            try:
                r = self.search(goal, [], d)
            except _Budget:
                r = None
            self.total_nodes += self.nodes
            if self.deadline is not None and time.process_time() > self.deadline:
                if r is None:
                    return None
            if r is None:
                continue
            tree, used, minref = r
            if tree["t"] == "lemma":
                return tree["id"], tree["pos"]
            e = self.add_lemma(goal, tree, used, minref)
            return e["id"], e["pos"]
        return None

    def refute_faithful(self, tree):
        """Fallback that always exists for an accepted program: the checker's own refutation tree, with every
        standalone subtree (no back-link above it) of at least `lemma_min` nodes turned into a lemma, shared by exact
        canonical goal (the faithful trees repeat the same subgoals many times)."""
        new, mr = self._dag(tree, 0)
        if new["t"] == "lemma":
            return new["id"], new["pos"]
        e = self.add_lemma(tree["goal"], new, set(range(tree["n"])), mr, 0)
        return e["id"], e["pos"]

    def _dag(self, node, depth):
        if node["t"] == "back":
            return node, node["anc"]
        if node["t"] == "lemma":
            return node, INF
        minref = INF
        if not node["raw"].get("fail"):
            node["raw"]["next"], mr = self._dag(node["raw"]["next"], depth + 1)
            minref = min(minref, mr)
        for a in node["alts"]:
            if a.get("fail") is None:
                a["next"], mr = self._dag(a["next"], depth + 1)
                minref = min(minref, mr)
        if minref >= depth and tree_nodes(node) >= self.lemma_min:
            key = canon_goal(node["goal"])
            if key in self.keys:
                return {"t": "lemma", "id": self.keys[key], "pos": list(range(node["n"]))}, INF
            e = self.add_lemma(node["goal"], node, set(range(node["n"])), minref, depth)
            self.keys[key] = e["id"]
            return {"t": "lemma", "id": e["id"], "pos": e["pos"]}, INF
        return node, minref

    # ------------------------------------------------------------ internals
    def dead(self, goal, j):
        p, (q, h) = goal[j]
        if not is_var(h) or h in tvars(p) or h in tvars(q):
            return False
        return all(h not in tvars(a) for i, a in enumerate(goal) if i != j)

    def lookup(self, goal):
        # v3 pre-filter: an atom component that is a node in the lemma can only match a node in the goal
        gcodes = {_shape(a) for a in goal}
        for e in self.table:
            if len(e["goal"]) <= len(goal):
                if not all(any((c & ~d) == 0 for d in gcodes) for c in e["codes"]):
                    continue
                m = _embeds_map(e["goal"], goal)
                if m is not None:
                    return e, m[1]
        return None

    def add_lemma(self, goal, tree, used, minref, base=0):
        plain = minref >= INF
        pos = sorted(used) if plain else list(range(len(goal)))
        if not plain:
            _rebase(tree, base)
        g = [goal[i] for i in pos]
        e = {"id": len(self.table), "goal": g, "pos": pos, "tree": tree, "full_n": len(goal),
             "plain": plain, "nodes": tree_nodes(tree), "codes": {_shape(a) for a in g}}
        self.table.append(e)
        return e

    def search(self, goal, path, depth):
        self.nodes += 1
        if self.nodes > self.budget:
            raise _Budget()
        if self.deadline is not None and (self.nodes & 63) == 0 and time.process_time() > self.deadline:
            raise _Budget()
        hit = self.lookup(goal)
        if hit is not None:
            e, pos = hit
            return {"t": "lemma", "id": e["id"], "pos": pos}, set(pos), INF
        for ai, g in enumerate(path):
            if len(g) <= len(goal):
                m = _embeds_map(g, goal)
                if m is not None:
                    return {"t": "back", "anc": ai, "pos": m[1], "n": len(goal)}, set(m[1]), ai
        cand = []
        for j in range(len(goal)):
            if self.dead(goal, j):
                continue
            al = self.alts(goal, j)
            surv = [a for a in al if a["mu"] is not None]
            if not surv:
                return self._node(goal, j, al, [None] * len(al)), {j}, INF
            raw_ok = 0 if al[0]["mu"] is None else 1
            if self.prefer_closing:
                # v3: atoms whose free pair is impossible (constrained outputs) first; splitting "chain" atoms
                # (free pair possible) only substitutes and makes the terms of every later step larger
                cand.append(((len(surv), raw_ok, sum(len(a["child"]) for a in surv)), j, al))
            else:
                cand.append(((len(surv), sum(len(a["child"]) for a in surv), 0), j, al))
        if not cand or len(goal) > self.max_atoms:
            return None
        cand.sort(key=lambda c: (c[0], c[1]))
        cand = [(None, None, c[1], c[2]) for c in cand]
        me = len(path)
        for _, _, j, al in cand[:self.width]:
            subs, used, minref, only = [], {j}, INF, []
            for a in al:
                if a["mu"] is None:
                    subs.append(None)
                    only.append(False)
                    continue
                r = None
                if a["c"] is not None and a["prem_child"] and depth > 0:
                    # the clause's premises alone (as the checker's _possible tries first): a subset of the child
                    r = self.search(a["prem_child"], path + [goal], depth - 1)
                    if r is not None:
                        t, u, mr = r
                        subs.append(t)
                        only.append(True)
                        minref = min(minref, mr)
                        continue
                # the remaining atoms (Raw child, or the clause child without its premises), same depth
                r = self.search(a["child"], path + [goal], depth)
                if r is None:
                    break
                t, u, mr = r
                subs.append(t)
                only.append(False)
                for i in u:
                    if i < len(goal) - 1:
                        used.add(i if i < j else i + 1)
                minref = min(minref, mr)
            else:
                node = self._node(goal, j, al, subs, only)
                if minref >= me and tree_nodes(node) >= self.lemma_min:
                    e = self.add_lemma(goal, node, used, minref, me)
                    return {"t": "lemma", "id": e["id"], "pos": e["pos"]}, set(e["pos"]), INF
                return node, used, minref
        return None

    def alts(self, goal, j):
        p, (q, h) = goal[j]
        others = goal[:j] + goal[j + 1:]
        out = []
        mu = unify(h, (p, q))
        out.append({"c": None, "mu": mu, "child": None if mu is None else [subst(a, mu) for a in others]})
        for ci, c in enumerate(self.cl):
            k = self.fresh
            self.fresh += 1_000
            cr = _renamed(c, k)
            mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
            if mu is None:
                out.append({"c": ci, "mu": None,
                            "fail": _fail_prefix([(p, cr.head[0]), (q, cr.head[1]), (h, cr.head[2])])})
            else:
                prem = [(pp, (qq, hh)) for pp, qq, hh in cr.prem]
                out.append({"c": ci, "mu": mu, "child": [subst(a, mu) for a in others],
                            "prem_child": [subst(a, mu) for a in prem]})
        return out

    @staticmethod
    def _node(goal, j, al, subs, only=None):
        only = only or [False] * len(al)
        node = {"t": "split2", "j": j, "n": len(goal), "goal": goal, "alts": []}
        raw = al[0]
        node["raw"] = {"fail": True} if raw["mu"] is None else {"next": subs[0]}
        for a, s, o in zip(al[1:], subs[1:], only[1:]):
            if a["mu"] is None:
                node["alts"].append({"c": a["c"], "fail": a["fail"]})
            else:
                node["alts"].append({"c": a["c"], "fail": None, "next": s, "only_prem": bool(o)})
        return node


def tree_nodes(t) -> int:
    if isinstance(t, dict):
        return (1 if t.get("t") in ("split", "split2", "back", "lemma") else 0) + sum(
            tree_nodes(v) for k, v in t.items() if k not in ("goal", "_path"))
    if isinstance(t, list):
        return sum(tree_nodes(v) for v in t)
    return 0


def _shape(atom) -> int:
    """3-bit shape of an atom (p, (q, h)): bit set = that component is a node (not a variable)."""
    p, (q, h) = atom
    return (0 if is_var(p) else 1) | (0 if is_var(q) else 2) | (0 if is_var(h) else 4)


def canon_goal(goal):
    """Key of a list of atoms up to variable renaming (variables numbered by first occurrence, order kept)."""
    m = {}

    def r(t):
        if is_var(t):
            if t not in m:
                m[t] = len(m)
            return m[t]
        return (r(t[0]), r(t[1]))
    return tuple(r(a) for a in goal)


def _rebase(tree, base):
    """Make the back-link ancestor indices of a lemma's tree relative to the lemma's root."""
    if tree["t"] == "back":
        tree["anc"] -= base
        return
    if tree["t"] in ("split", "split2"):
        for ch in ref_children(tree):
            _rebase(ch, base)


def build_refutations(cert, clauses, engine_budget=60.0, **kw) -> dict:
    """Refute every law-branch obligation set with ONE RefEngine (shared lemma table).  The alternative gets
    'ref_lemma' = (lemma id, used positions); if the engine fails (or, v3, once `engine_budget` CPU seconds are
    spent on the engine for this program), the checker's own tree, shared as a DAG, is the fallback."""
    cl = C6._norm(clauses)
    eng = RefEngine(cl, **kw)
    st = {"ref": 0, "engine": 0, "faithful_nodes": 0}
    t_end = time.process_time() + engine_budget if engine_budget else None

    def walk(node):
        if not isinstance(node, dict):
            return
        if node.get("t") == "split" and "free" in node:
            for a in node.get("alts", []):
                if "refute" in a:
                    st["ref"] += 1
                    st["faithful_nodes"] += tree_nodes(a["refute"])
                    over = t_end is not None and time.process_time() > t_end
                    if over:
                        st["engine_budget_hit"] = st.get("engine_budget_hit", 0) + 1
                    r = None if over else eng.refute(a["goal"])
                    if r is not None:
                        a["ref_lemma"] = r
                        st["engine"] += 1
                    else:
                        a["ref_lemma"] = eng.refute_faithful(a["refute"])
                        st["faithful_dag"] = st.get("faithful_dag", 0) + 1
                elif "next" in a:
                    walk(a["next"])
            walk(node.get("free"))
        elif node.get("t") == "fire":
            walk(node.get("next"))
    walk(cert["law"])
    cert["engine"] = eng
    st["lemmas"] = len(eng.table)
    st["engine_nodes_searched"] = eng.total_nodes
    return st


# ---------------------------------------------------------------- the law, as clause6.check_law
def check_law_cert(law, clauses, max_branches: int = 20000, depth: int = 2):
    """Same verdict and message as clause6.check_law; additionally the certificate (or None) and statistics."""
    stats = {}
    x, t = law
    if not is_var(x) or is_var(t):
        return False, "law must have the shape x = T", None, stats
    if any(v >= OFF for v in tvars(t) | {x}):
        return False, "law variables must be small integers", None, stats
    okF, msgF, fcert = check_F_cert(clauses, depth, stats)
    if not okF:
        return False, msgF, None, stats
    nodes = []

    def post(u):
        if is_var(u):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)
    counter = [0]
    fresh = [BR]
    cl = C6._norm(clauses)

    def val(u, vals, sigma):
        return subst(u, sigma) if is_var(u) else subst(vals[id(u)], sigma)

    def explore(i, sigma, facts, vals, obl):
        n = nodes[i]
        A, B = val(n[0], vals, sigma), val(n[1], vals, sigma)
        if i == len(nodes) - 1:                       # root
            counter[0] += 1
            if counter[0] > max_branches:
                raise TooManyBranches()
            fr = _fires(A, B, cl, facts, sigma)
            if fr is None:
                return False, f"root does not provably fire on inputs {A} , {B}", None
            ci, justs, out = fr
            if out != subst(x, sigma):
                return False, f"root fires with {out}, not x", None
            return True, "ok", {"t": "root", "c": ci, "prem": justs}
        fr = _fires(A, B, cl, facts, sigma)
        if fr is not None:
            ci, justs, out = fr
            vals2 = dict(vals)
            vals2[id(n)] = out
            ok, why, sub = explore(i + 1, sigma, facts + [(A, B, out)], vals2, obl)
            if not ok:
                return ok, why, None
            stats["fires"] = stats.get("fires", 0) + 1
            return True, "ok", {"t": "fire", "i": i, "c": ci, "prem": justs, "next": sub}
        vals2 = dict(vals)
        vals2[id(n)] = (A, B)
        ok, why, fsub = explore(i + 1, sigma, facts + [(A, B, (A, B))], vals2, obl)
        if not ok:
            return ok, why, None
        stats["splits"] = stats.get("splits", 0) + 1
        alts = []
        for ci, c in enumerate(cl):
            k = fresh[0]
            fresh[0] += 1_000
            cr = _renamed(c, k)
            mu = unify((A, B), (cr.head[0], cr.head[1]))
            if mu is None:
                alts.append({"c": ci, "fail": _fail_prefix([(A, cr.head[0]), (B, cr.head[1])])})
                continue
            s2 = _compose(sigma, mu)
            obl2 = tuple(obl) + tuple(cr.prem)
            pos, ref = _possible(list(obl2), s2, cl, depth, fresh, (), stats)
            if not pos:
                stats["refuted"] = stats.get("refuted", 0) + 1
                alts.append({"c": ci, "refute": ref, "nobl": len(obl2),
                             "goal": [subst((p, (q, h)), s2) for p, q, h in obl2]})
                continue
            outv = subst(cr.head[2], s2)
            vals3 = dict(vals)
            vals3[id(n)] = outv
            ok, why, sub = explore(i + 1, s2, facts + [(A, B, outv)], vals3, obl2)
            if not ok:
                return ok, why, None
            alts.append({"c": ci, "next": sub})
        return True, "ok", {"t": "split", "i": i, "free": fsub, "alts": alts}

    try:
        ok, why, tree = explore(0, {}, [], {}, ())
    except TooManyBranches:
        return False, "too many branches", None, stats
    except RecursionError:
        return False, "recursion", None, stats
    stats["branches"] = counter[0]
    if not ok:
        return False, why, None, stats
    return True, "ok", {"F": fcert, "law": tree, "nodes": len(nodes)}, stats


def ref_sizes(cert) -> dict:
    """Sizes of the certificate parts: law-tree nodes, F nodes, refutation nodes (False results only)."""
    out = {"law": 0, "F": 0, "ref": 0, "back": 0}

    def walk(t, part):
        if isinstance(t, dict):
            if t.get("t") in ("split", "fire", "root", "eq", "back"):
                out[part] += 1
                if t.get("t") == "back":
                    out["back"] += 1
            for k, v in t.items():
                walk(v, "ref" if k == "refute" else part)
        elif isinstance(t, list):
            for v in t:
                walk(v, part)
    walk(cert.get("law"), "law")
    walk(cert.get("F"), "F")
    return out


def tree_has_backlink(t) -> bool:
    if isinstance(t, dict):
        if t.get("t") == "back":
            return True
        return any(tree_has_backlink(v) for v in t.values())
    if isinstance(t, list):
        return any(tree_has_backlink(v) for v in t)
    return False


# ====================================================================================== the Lean emitter
PRELUDE = r"""namespace B1M

set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Finite binary trees over countably many atoms. -/
inductive Tree : Type where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree

open Tree

theorem atom_ne : atom 0 ≠ atom 1 := by
  intro h
  injection h with h'
  exact absurd h' (by decide)
"""

S_INV = r"""
theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc h => exact Or.inr h
"""

GENERIC = r"""
/-- The magma operation of the clause model (Classical.choice: the C-output where some clause fires). -/
noncomputable def op (a b : Tree) : Tree :=
  open Classical in if h : ∃ o, C a b o then Classical.choose h else node a b

theorem op_S (a b : Tree) : S a b (op a b) := by
  by_cases h : ∃ o, C a b o
  · have e : op a b = Classical.choose h := by unfold op; rw [dif_pos h]
    rw [e]; exact S.exc (Classical.choose_spec h)
  · have e : op a b = node a b := by unfold op; rw [dif_neg h]
    rw [e]; exact S.free a b

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := by
  have hex : ∃ o, C a b o := ⟨o, h⟩
  have e : op a b = Classical.choose hex := by unfold op; rw [dif_pos hex]
  rw [e]; exact C_fun (Classical.choose_spec hex) h

theorem fire {a b w o : Tree} (hw : op a b = w) (h : C a b o) : w = o := hw.symm.trans (op_of_C h)

theorem split_S {a b w : Tree} (hw : op a b = w) : S a b w := hw ▸ op_S a b

/-- `op` is the literal specification: the C-output where a clause fires, the free pair elsewhere. -/
theorem op_spec (a b : Tree) :
    (∀ o, C a b o → op a b = o) ∧ ((¬ ∃ o, C a b o) → op a b = node a b) := by
  constructor
  · intro o h; exact op_of_C h
  · intro hn
    rcases S_inv (op_S a b) with e | h
    · exact e
    · exact absurd ⟨_, h⟩ hn
"""


def _lt(t, nm) -> str:
    """Lean text of a pattern/term; nm maps variables to names."""
    if is_var(t):
        return nm[t]
    return f"(node {_lt(t[0], nm)} {_lt(t[1], nm)})"


class _EmitterV1:
    """First emitter (explicit disjunction lemmas S_inv / C_inv and `rcases`); superseded by Emitter (cases-with),
    which is about 5-10x cheaper for Lean.  Kept only for reference; not used."""
    def __init__(self, law, clauses, cert):
        self.law = law
        self.cl = C6._norm(clauses)
        self.cert = cert
        self.ctr = 0
        self.nprem = [len(c.prem) for c in self.cl]
        self.cvars = [sorted(c.all_vars()) for c in self.cl]
        self.lemmas = []
        self.used_lemmas = set()
        self.lemma_count = 0
        self.lemma_ind = 0

    def fresh(self, base):
        self.ctr += 1
        return f"{base}{self.ctr}"

    # ------------------------------------------------------------ declarations
    def clause_names(self, k):
        return {v: f"v{i}" for i, v in enumerate(self.cvars[k])}

    def inductives(self) -> str:
        lines = ["mutual",
                 "/-- `S a b o`: `o` is the free pair or a clause output for the inputs `a`, `b`. -/",
                 "inductive S : Tree → Tree → Tree → Prop where",
                 "  | free (a b : Tree) : S a b (node a b)",
                 "  | exc {a b o : Tree} : C a b o → S a b o",
                 "/-- `C a b o`: some clause fires on `(a, b)` with output `o` (least fixed point). -/",
                 "inductive C : Tree → Tree → Tree → Prop where"]
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            prem = "".join(f"S {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)} → " for p, q, h in c.prem)
            lines.append(f"  | c{k} {{{binder} : Tree}} : {prem}C {_lt(c.head[0], nm)} {_lt(c.head[1], nm)} "
                         f"{_lt(c.head[2], nm)}")
        lines.append("end")
        return "\n".join(lines) + "\n"

    def c_inv(self) -> str:
        n = len(self.cl)
        disj = []
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            parts = [f"a = {_lt(c.head[0], nm)}", f"b = {_lt(c.head[1], nm)}", f"o = {_lt(c.head[2], nm)}"]
            parts += [f"S {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)}" for p, q, h in c.prem]
            disj.append(f"(∃ {binder} : Tree, {' ∧ '.join(parts)})")
        lines = ["theorem C_inv {a b o : Tree} (h : C a b o) :", "    " + " ∨\n    ".join(disj) + " := by",
                 "  cases h with"]
        for k, c in enumerate(self.cl):
            hs = [f"h{j}" for j in range(len(c.prem))]
            wit = ", ".join(["_"] * len(self.cvars[k]) + ["rfl", "rfl", "rfl"] + hs)
            term = f"⟨{wit}⟩"
            if n > 1:
                term = ("Or.inr (" * k) + (f"Or.inl {term}" if k < n - 1 else term) + (")" * k)
            toks = [f"@c{k}"] + ["_"] * len(self.cvars[k]) + hs
            lines.append(f"  | {' '.join(toks)} => exact {term}")
        return "\n".join(lines) + "\n"

    def inv_pattern(self, k):
        """rcases pattern for disjunct k of C_inv, with fresh names.  Returns (pattern, names)."""
        vs = [self.fresh("t") for _ in self.cvars[k]]
        ea, eb, eo = self.fresh("ea"), self.fresh("eb"), self.fresh("eo")
        ps = [self.fresh("hp") for _ in range(self.nprem[k])]
        return "⟨" + ", ".join(vs + [ea, eb, eo] + ps) + "⟩", {"ea": ea, "eb": eb, "eo": eo, "prem": ps}

    def c_split(self, hc, alt_scripts_fn):
        """rcases C_inv hc into the clause alternatives; alt_scripts_fn(k, names) -> list of lines."""
        pats, names = [], []
        for k in range(len(self.cl)):
            p, nmk = self.inv_pattern(k)
            pats.append(p)
            names.append(nmk)
        lines = [f"rcases C_inv {hc} with " + " | ".join(pats)]
        if len(self.cl) == 1:
            return lines + alt_scripts_fn(0, names[0])
        for k in range(len(self.cl)):
            lines += bullet(alt_scripts_fn(k, names[k]))
        return lines

    # ------------------------------------------------------------ functionality
    def c_fun(self) -> str:
        pairs = {(p["i"], p["j"]): p for p in self.cert["F"]}
        n = len(self.cl)
        lines = ["/-- Functionality (replay of the checker's F certificate). -/",
                 "theorem C_fun {a b o o' : Tree} (h : C a b o) (h' : C a b o') : o = o' := by"]
        body = []

        def outer(i, ni):
            def inner(j, nj):
                if i <= j:
                    rec = pairs[(i, j)]
                    goals = ni["prem"] + nj["prem"]
                else:
                    rec = pairs[(j, i)]
                    goals = nj["prem"] + ni["prem"]
                s = [f"cases {ni['ea']}", f"cases {ni['eb']}", f"cases {ni['eo']}", f"cases {nj['eo']}"]
                if rec["fail"] is not None:
                    s += [f"cases {nj['ea']}"] + ([f"cases {nj['eb']}"] if rec["fail"] >= 1 else [])
                    return s
                s += [f"cases {nj['ea']}", f"cases {nj['eb']}"]
                return s + self.f_script(rec["tree"], [(g, None) for g in goals])
            return self.c_split("h'", inner)
        body = self.c_split("h", outer)
        return "\n".join(lines + ["  " + l for l in body]) + "\n"

    def f_script(self, node, goals):
        if node["t"] == "eq":
            return ["rfl"]
        g0 = goals[0][0]
        rest = goals[1:]
        hr, hc = self.fresh("hr"), self.fresh("hc")
        lines = [f"rcases S_inv {g0} with {hr} | {hc}"]
        raw = node["raw"]
        if raw.get("fail"):
            lines += bullet([f"cases {hr}"])
        else:
            lines += bullet([f"cases {hr}"] + self.f_script(raw["next"], rest))
        altmap = {a["c"]: a for a in node["alts"]}

        def alt(k, nmk):
            a = altmap[k]
            eqs = [f"cases {nmk['ea']}", f"cases {nmk['eb']}", f"cases {nmk['eo']}"]
            if a.get("fail") is not None:
                return eqs[:a["fail"] + 1]
            new = [(g, None) for g in nmk["prem"]] if a["more"] else []
            return eqs + self.f_script(a["next"], new + rest)
        lines += bullet(self.c_split(hc, alt))
        return lines

    # ------------------------------------------------------------ refutation of obligations (_possible == False)
    def ref_script(self, node, atoms):
        """Plain refutation script (no back-links): node 'split' (checker's tree, first atom) or 'split2'
        (RefSearch tree, atom j, children keep all other atoms)."""
        if node["t"] == "back":
            raise Unsupported("back-link in a plain refutation")
        assert node["n"] == len(atoms), (node["n"], len(atoms))
        j = node.get("j", 0)
        a0 = atoms[j]
        rest = atoms[:j] + atoms[j + 1:]
        hr, hc = self.fresh("hr"), self.fresh("hc")
        lines = [f"rcases S_inv {a0} with {hr} | {hc}"]
        raw = node["raw"]
        if raw.get("fail"):
            lines += bullet([f"cases {hr}"])
        else:
            lines += bullet([f"cases {hr}"] + self.ref_script(raw["next"], rest))
        altmap = {a["c"]: a for a in node["alts"]}

        def alt(k, nmk):
            a = altmap[k]
            eqs = [f"cases {nmk['ea']}", f"cases {nmk['eb']}", f"cases {nmk['eo']}"]
            if a.get("fail") is not None:
                return eqs[:a["fail"] + 1]
            if node["t"] == "split2":
                ch = list(nmk["prem"]) if a.get("only_prem") else rest
                return eqs + self.ref_script(a["next"], ch)
            if a["via"] == "prem":
                return eqs + self.ref_script(a["next"], list(nmk["prem"]))
            return eqs + self.ref_script(a["next"], rest)
        lines += bullet(self.c_split(hc, alt))
        return lines

    # ------------------------------------------------------------ sized relations (needed only for back-links)
    def sized_decls(self) -> str:
        """SN/CN: copies of S/C indexed by the number of derivation nodes; inversion lemmas; S -> exists n, SN."""
        n = len(self.cl)
        lines = ["mutual",
                 "/-- `SN n a b o`: a derivation of `S a b o` with `n` nodes (free pair: 1). -/",
                 "inductive SN : Nat → Tree → Tree → Tree → Prop where",
                 "  | free (a b : Tree) : SN 1 a b (node a b)",
                 "  | exc {n : Nat} {a b o : Tree} : CN n a b o → SN n a b o",
                 "/-- `CN n a b o`: a clause instance whose premise derivations have `n - 1` nodes in total. -/",
                 "inductive CN : Nat → Tree → Tree → Tree → Prop where"]
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            ms = [f"m{j}" for j in range(len(c.prem))]
            mb = ("{" + " ".join(ms) + " : Nat} ") if ms else ""
            prem = "".join(f"SN {ms[j]} {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)} → "
                           for j, (p, q, h) in enumerate(c.prem))
            size = " + ".join(ms + ["1"])
            lines.append(f"  | c{k} {mb}{{{binder} : Tree}} : {prem}CN ({size}) {_lt(c.head[0], nm)} "
                         f"{_lt(c.head[1], nm)} {_lt(c.head[2], nm)}")
        lines.append("end")
        lines += ["",
                  "theorem SN_inv {n : Nat} {a b o : Tree} (h : SN n a b o) : (o = node a b ∧ n = 1) ∨ CN n a b o := by",
                  "  cases h with", "  | free => exact Or.inl ⟨rfl, rfl⟩", "  | exc h => exact Or.inr h", ""]
        disj = []
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            ms = [f"m{j}" for j in range(len(c.prem))]
            parts = [f"a = {_lt(c.head[0], nm)}", f"b = {_lt(c.head[1], nm)}", f"o = {_lt(c.head[2], nm)}",
                     f"n = {' + '.join(ms + ['1'])}"]
            parts += [f"SN {ms[j]} {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)}" for j, (p, q, h) in enumerate(c.prem)]
            mq = f"∃ {' '.join(ms)} : Nat, " if ms else ""
            disj.append(f"(∃ {binder} : Tree, {mq}{' ∧ '.join(parts)})")
        lines += ["theorem CN_inv {n : Nat} {a b o : Tree} (h : CN n a b o) :",
                  "    " + " ∨\n    ".join(disj) + " := by", "  cases h with"]
        for k, c in enumerate(self.cl):
            hs = [f"h{j}" for j in range(len(c.prem))]
            wit = ", ".join(["_"] * (len(self.cvars[k]) + len(c.prem)) + ["rfl", "rfl", "rfl", "rfl"] + hs)
            term = f"⟨{wit}⟩"
            if n > 1:
                term = ("Or.inr (" * k) + (f"Or.inl {term}" if k < n - 1 else term) + (")" * k)
            toks = [f"@c{k}"] + ["_"] * (len(c.prem) + len(self.cvars[k])) + hs
            lines.append(f"  | {' '.join(toks)} => exact {term}")
        # S -> exists n, SN n  (mutual recursor; one minor premise per constructor)
        minors = ["(fun a b => ⟨1, SN.free a b⟩)", "(fun _ ih => match ih with | ⟨n, hn⟩ => ⟨n, SN.exc hn⟩)"]
        for k, c in enumerate(self.cl):
            m = len(c.prem)
            if m == 0:
                minors.append(f"(⟨1, CN.c{k}⟩)")
                continue
            us = " ".join(["_"] * m)
            ihs = [f"ih{j}" for j in range(m)]
            pats = ", ".join(f"⟨m{j}, g{j}⟩" for j in range(m))
            size = " + ".join([f"m{j}" for j in range(m)] + ["1"])
            gs = " ".join(f"g{j}" for j in range(m))
            minors.append(f"(fun {us} {' '.join(ihs)} => match {', '.join(ihs)} with | {pats} => "
                          f"⟨{size}, CN.c{k} {gs}⟩)")
        lines += ["", "theorem S_SN {a b o : Tree} (h : S a b o) : ∃ n, SN n a b o :=",
                  "  @S.rec (fun a b o _ => ∃ n, SN n a b o) (fun a b o _ => ∃ n, CN n a b o)"]
        lines += ["    " + mi for mi in minors]
        lines += ["    a b o h"]
        return "\n".join(lines) + "\n"

    def inv_pattern_sized(self, k):
        vs = [self.fresh("t") for _ in self.cvars[k]]
        ms = [self.fresh("m") for _ in range(self.nprem[k])]
        ea, eb, eo, en = self.fresh("ea"), self.fresh("eb"), self.fresh("eo"), self.fresh("en")
        ps = [self.fresh("g") for _ in range(self.nprem[k])]
        return ("⟨" + ", ".join(vs + ms + [ea, eb, eo, en] + ps) + "⟩",
                {"ea": ea, "eb": eb, "eo": eo, "prem": list(zip(ps, ms))})

    def cn_split(self, hc, alt_scripts_fn):
        pats, names = [], []
        for k in range(len(self.cl)):
            p, nmk = self.inv_pattern_sized(k)
            pats.append(p)
            names.append(nmk)
        lines = [f"rcases CN_inv {hc} with " + " | ".join(pats)]
        if len(self.cl) == 1:
            return lines + alt_scripts_fn(0, names[0])
        for k in range(len(self.cl)):
            lines += bullet(alt_scripts_fn(k, names[k]))
        return lines

    def ref_targets(self, tree):
        """The refutation nodes that some back-link points to, in DFS pre-order; each gets '_path' (ancestor ids)."""
        targets = set()
        acc = []

        def walk(node, path):
            if node["t"] == "back":
                targets.add(path[node["anc"]])
                return
            if node["t"] == "lemma":
                return
            node["_path"] = list(path)
            for ch in ref_children(node):
                walk(ch, path + [id(node)])

        def pre(node):
            if node["t"] in ("back", "lemma"):
                return
            if id(node) in targets:
                acc.append(node)
            for ch in ref_children(node):
                pre(ch)
        walk(tree, [])
        pre(tree)
        return acc

    def sref(self, node, atoms, path, mode, root_id, ctx):
        """Sized refutation script; atoms = [(hyp, size_var)] (None: an atom outside a lemma's core, never used).
        mode 'top' (outside the induction) or 'lemma'."""
        if node["t"] == "lemma":
            args = []
            for p in node["pos"]:
                assert atoms[p] is not None, "core atom missing"
                args.append(atoms[p][0])
            return [f"exact (L{node['id']} {' '.join(args)}).elim"]
        if node["t"] == "back":
            if mode != "lemma":
                raise Unsupported("back-link outside its induction")
            tid = ctx["tid"][path[node["anc"]]]
            args = " ".join(atoms[p][0] for p in node["pos"])
            return [f"exact ih{tid} {args} (by omega)"]
        nid = id(node)
        if nid in ctx["tid"] and not (mode == "lemma" and nid == root_id):
            tid = ctx["tid"][nid]
            args = " ".join(a for a, _ in atoms)
            if mode == "lemma":
                return [f"exact ih{tid} {args} (by omega)"]
            size = " + ".join([s for _, s in atoms] + ["1"])
            return [f"exact ({ctx['lemma']} ({size})){proj(tid, ctx['r'])} {args} (by omega)"]
        assert node["n"] == len(atoms), (node["n"], len(atoms))
        j = node.get("j", 0)
        assert atoms[j] is not None, "split atom outside the core"
        a0 = atoms[j][0]
        rest = atoms[:j] + atoms[j + 1:]
        path2 = path + [nid]
        hr, hn, hc = self.fresh("hr"), self.fresh("hn"), self.fresh("hc")
        lines = [f"rcases SN_inv {a0} with ⟨{hr}, {hn}⟩ | {hc}"]
        raw = node["raw"]
        if raw.get("fail"):
            lines += bullet([f"cases {hr}"])
        else:
            lines += bullet([f"cases {hr}"] + self.sref(raw["next"], rest, path2, mode, root_id, ctx))
        altmap = {a["c"]: a for a in node["alts"]}

        def alt(k, nmk):
            a = altmap[k]
            eqs = [f"cases {nmk['ea']}", f"cases {nmk['eb']}", f"cases {nmk['eo']}"]
            if a.get("fail") is not None:
                return eqs[:a["fail"] + 1]
            if node["t"] == "split2":
                ch = list(nmk["prem"]) if a.get("only_prem") else rest
                return eqs + self.sref(a["next"], ch, path2, mode, root_id, ctx)
            if a["via"] == "prem":
                return eqs + self.sref(a["next"], list(nmk["prem"]), path2, mode, root_id, ctx)
            return eqs + self.sref(a["next"], rest, path2, mode, root_id, ctx)
        lines += bullet(self.cn_split(hc, alt))
        return lines

    def ref_lemma(self, tree, name=None) -> tuple:
        """For a refutation tree with back-links: (lemma name, lemma text, ctx).  The lemma proves, by induction on
        N, for every back-link target Y: no assignment satisfies Y's atoms with total derivation size < N."""
        targets = self.ref_targets(tree)
        self.nref = getattr(self, "nref", 0) + 1
        name = name or f"ref{self.nref}"
        r = len(targets)
        ctx = {"tid": {id(t): i for i, t in enumerate(targets)}, "lemma": name, "r": r}
        stmts, scripts = [], []
        for i, y in enumerate(targets):
            goal = y["goal"]
            vs = sorted(set().union(*[tvars(g) for g in goal]))
            nm = {v: f"z{j}" for j, v in enumerate(vs)}
            ns = [f"n{j}" for j in range(len(goal))]
            atoms_t = [f"SN {ns[j]} {_lt(g[0], nm)} {_lt(g[1][0], nm)} {_lt(g[1][1], nm)}" for j, g in enumerate(goal)]
            stmts.append(f"(∀ {{{' '.join(nm[v] for v in vs)} : Tree}} {{{' '.join(ns)} : Nat}}, "
                         + " → ".join(atoms_t) + f" → {' + '.join(ns)} < N → False)")
            gs = [self.fresh("g") for _ in goal]
            intro = "intro " + " ".join([nm[v] for v in vs] + ns + gs + ["hlt"])
            body = self.sref(y, list(zip(gs, ns)), y["_path"], "lemma", id(y), ctx)
            scripts.append([intro] + body)
        # `∀ N` before the colon-free statement: a goal that STARTS with implicit binders would be auto-introduced
        # by `by` (implicit lambda) and the induction hypothesis would lose them (bug seen on A002, 2026-11-20).
        lines = [f"theorem {name} : ∀ N : Nat,", "    " + " ∧\n    ".join(stmts) + " := by",
                 "  intro N", "  induction N with"]
        if r == 1:
            lines.append("  | zero => intros; omega")
        else:
            lines.append(f"  | zero => refine ⟨{', '.join(['?_'] * r)}⟩ <;> intros <;> omega")
        # (r == 1: name the hypothesis ih0 directly; `have ih0 := ih` would instantiate its implicit binders)
        lines.append("  | succ N ih0 =>" if r == 1 else "  | succ N ih =>")
        if r == 1:
            lines += ["    " + l for l in scripts[0]]
        else:
            lines.append(f"    obtain ⟨{', '.join(f'ih{i}' for i in range(r))}⟩ := ih")
            lines.append(f"    refine ⟨{', '.join(['?_'] * r)}⟩")
            for s in scripts:
                lines += ["    " + l for l in bullet(s)]
        return name, "\n".join(lines) + "\n", ctx

    # ------------------------------------------------------------ the law
    def prem_proof(self, justs):
        out = []
        for j in justs:
            out.append("(S.free _ _)" if j[0] == "raw" else f"s{j[1]}")
        return out

    def law_script(self, node, obl):
        if node["t"] == "root":
            args = " ".join(self.prem_proof(node["prem"]))
            return [f"exact fire hw{self.root} (C.c{node['c']}{(' ' + args) if args else ''})"]
        if node["t"] == "fire":
            e = self.fresh("he")
            args = " ".join(self.prem_proof(node["prem"]))
            return [f"have {e} := fire hw{node['i']} (C.c{node['c']}{(' ' + args) if args else ''})",
                    f"subst {e}"] + self.law_script(node["next"], obl)
        i = node["i"]
        hr, hc = self.fresh("hr"), self.fresh("hc")
        lines = [f"rcases S_inv s{i} with {hr} | {hc}"]
        lines += bullet([f"subst {hr}"] + self.law_script(node["free"], obl))
        altmap = {a["c"]: a for a in node["alts"]}

        def alt(k, nmk):
            a = altmap[k]
            if a.get("fail") is not None:
                return [f"cases {nmk['ea']}", f"cases {nmk['eb']}"][:a["fail"] + 1]
            if "refute" in a:
                atoms = list(obl) + list(nmk["prem"])
                pre = [f"cases {nmk['ea']}", f"cases {nmk['eb']}"]
                ref = a["refute"]
                if "ref_lemma" in a:
                    lid, pos = a["ref_lemma"]
                    self.used_lemmas.add(lid)
                    conv, args = [], []
                    for p in pos:
                        kk, gg = self.fresh("k"), self.fresh("g")
                        conv.append(f"obtain ⟨{kk}, {gg}⟩ := S_SN {atoms[p]}")
                        args.append(gg)
                    return pre + conv + [f"exact (L{lid} {' '.join(args)}).elim"]
                if tree_has_backlink(ref):
                    name, text, ctx = self.ref_lemma(ref)
                    self.lemmas.append(text)
                    conv, sized = [], []
                    for h in atoms:
                        kk, gg = self.fresh("k"), self.fresh("g")
                        conv.append(f"obtain ⟨{kk}, {gg}⟩ := S_SN {h}")
                        sized.append((gg, kk))
                    return pre + conv + self.sref(ref, sized, [], "top", None, ctx)
                return pre + self.ref_script(ref, atoms)
            return ([f"cases {nmk['ea']}", f"cases {nmk['eb']}", f"subst {nmk['eo']}"]
                    + self.law_script(a["next"], list(obl) + list(nmk["prem"])))
        lines += bullet(self.c_split(hc, alt))
        return lines

    def law_section(self) -> str:
        x, t = self.law
        nv = nvars(self.law)
        nodes = internal_nodes(t)
        idx = {id(u): i for i, u in enumerate(nodes)}
        xs = [f"x{i}" for i in range(nv)]

        def nmof(u):
            return xs[u] if is_var(u) else f"w{idx[id(u)]}"
        R = len(nodes) - 1
        self.root = R
        hyps = " ".join(f"(hw{i} : op {nmof(u[0])} {nmof(u[1])} = w{i})" for i, u in enumerate(nodes))
        ws = " ".join(f"w{i}" for i in range(len(nodes)))
        lines = [f"theorem law_gen ({' '.join(xs)} {ws} : Tree)", f"    {hyps} :", f"    w{R} = x{x} := by"]
        body = [f"have s{i} := split_S hw{i}" for i in range(R)]
        body += self.law_script(self.cert["law"], [])
        lines += ["  " + l for l in body]

        def full(u):
            return xs[u] if is_var(u) else f"(op {full(u[0])} {full(u[1])})"
        top = full(t)
        top = top[1:-1] if top.startswith("(") else top
        lines.append("")
        lines.append(f"/-- The law (oriented as certified) holds for every assignment of trees. -/")
        lines.append(f"theorem law ({' '.join(xs)} : Tree) : {top} = x{x} :=")
        lines.append(f"  law_gen {' '.join(xs)} {' '.join(['_'] * len(nodes))} {' '.join(['rfl'] * len(nodes))}")
        pre = ""
        eng_text = self.engine_lemmas()
        if self.lemmas or eng_text:
            pre = ("\n/-! Refutations of joint obligations (size-indexed relations; back-links by induction on the "
                   "total derivation size). -/\n" + self.sized_decls() + "\n" + eng_text + "\n"
                   + "\n".join(self.lemmas) + "\n")
        return pre + "\n".join(lines) + "\n"

    def engine_lemmas(self) -> str:
        """Lean text of the RefEngine lemmas that the law proof uses (transitively), in id order."""
        eng = self.cert.get("engine")
        if eng is None or not self.used_lemmas:
            return ""
        need = set()
        stack = list(self.used_lemmas)
        while stack:
            k = stack.pop()
            if k in need:
                continue
            need.add(k)
            stack.extend(_lemma_refs(eng.table[k]["tree"]))
        self.lemma_count = len(need)
        self.lemma_ind = 0
        out = []
        for e in eng.table:
            if e["id"] in need:
                out.append(self.engine_lemma_text(e))
        return "\n".join(out)

    def engine_lemma_text(self, e) -> str:
        goal = e["goal"]
        vs = sorted(set().union(*[tvars(g) for g in goal]))
        nm = {v: f"z{j}" for j, v in enumerate(vs)}
        ns = [f"n{j}" for j in range(len(goal))]
        gs = [f"a{j}" for j in range(len(goal))]
        hyps = " ".join(f"({gs[j]} : SN {ns[j]} {_lt(g[0], nm)} {_lt(g[1][0], nm)} {_lt(g[1][1], nm)})"
                        for j, g in enumerate(goal))
        vb = f"{{{' '.join(nm[v] for v in vs)} : Tree}} " if vs else ""
        head = f"theorem L{e['id']} {vb}{{{' '.join(ns)} : Nat}} {hyps} : False := by"
        full = [None] * e["full_n"]
        for j, p in enumerate(e["pos"]):
            full[p] = (gs[j], ns[j])
        if e["plain"]:
            body = self.sref(e["tree"], full, [], "top", None, {"tid": {}, "lemma": None, "r": 0})
            return head + "\n" + "\n".join("  " + l for l in body) + "\n"
        self.lemma_ind += 1
        name, text, ctx = self.ref_lemma(e["tree"], name=f"L{e['id']}_ind")
        body = self.sref(e["tree"], full, [], "top", None, ctx)
        return text + "\n" + head + "\n" + "\n".join("  " + l for l in body) + "\n"


def _ind(lines, k=2):
    return [" " * k + l for l in lines]


class Emitter:
    """Certificate -> Lean text (v2).  Every case split is ONE `cases h with` that lists exactly the constructors
    whose index unification succeeds (Lean rejects an alternative for an eliminated constructor, and closes the
    eliminated ones itself: constructor clash, acyclicity = occurs check), so the prediction of the certificate is
    re-checked by Lean at every split.  Only hypotheses are named (premise fields of the alternatives); tree and
    size variables are never named after a split."""

    def __init__(self, law, clauses, cert):
        self.law = law
        self.cl = C6._norm(clauses)
        self.cert = cert
        self.ctr = 0
        self.nprem = [len(c.prem) for c in self.cl]
        self.cvars = [sorted(c.all_vars()) for c in self.cl]
        self.used_lemmas = set()
        self.lemma_count = 0
        self.lemma_ind = 0
        self.inline = set()

    def fresh(self, base):
        self.ctr += 1
        return f"{base}{self.ctr}"

    def clause_names(self, k):
        return {v: f"v{i}" for i, v in enumerate(self.cvars[k])}

    # ------------------------------------------------------------ declarations
    def inductives(self) -> str:
        lines = ["mutual",
                 "/-- `S a b o`: `o` is the free pair or a clause output for the inputs `a`, `b`. -/",
                 "inductive S : Tree → Tree → Tree → Prop where",
                 "  | free (a b : Tree) : S a b (node a b)",
                 "  | exc {a b o : Tree} : C a b o → S a b o",
                 "/-- `C a b o`: some clause fires on `(a, b)` with output `o` (least fixed point). -/",
                 "inductive C : Tree → Tree → Tree → Prop where"]
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            prem = "".join(f"S {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)} → " for p, q, h in c.prem)
            lines.append(f"  | c{k} {{{binder} : Tree}} : {prem}C {_lt(c.head[0], nm)} {_lt(c.head[1], nm)} "
                         f"{_lt(c.head[2], nm)}")
        lines.append("end")
        return "\n".join(lines) + "\n"

    def sized_decls(self) -> str:
        """SN/CN: copies of S/C indexed by the number of derivation nodes, and S -> exists n, SN n."""
        lines = ["mutual",
                 "/-- `SN n a b o`: a derivation of `S a b o` with `n` nodes (free pair: 1). -/",
                 "inductive SN : Nat → Tree → Tree → Tree → Prop where",
                 "  | free (a b : Tree) : SN 1 a b (node a b)",
                 "  | exc {n : Nat} {a b o : Tree} : CN n a b o → SN n a b o",
                 "/-- `CN n a b o`: a clause instance whose premise derivations have `n - 1` nodes in total. -/",
                 "inductive CN : Nat → Tree → Tree → Tree → Prop where"]
        for k, c in enumerate(self.cl):
            nm = self.clause_names(k)
            binder = " ".join(nm[v] for v in self.cvars[k])
            ms = [f"m{j}" for j in range(len(c.prem))]
            mb = ("{" + " ".join(ms) + " : Nat} ") if ms else ""
            prem = "".join(f"SN {ms[j]} {_lt(p, nm)} {_lt(q, nm)} {_lt(h, nm)} → "
                           for j, (p, q, h) in enumerate(c.prem))
            size = " + ".join(ms + ["1"])
            lines.append(f"  | c{k} {mb}{{{binder} : Tree}} : {prem}CN ({size}) {_lt(c.head[0], nm)} "
                         f"{_lt(c.head[1], nm)} {_lt(c.head[2], nm)}")
        lines.append("end")
        minors = ["(fun a b => ⟨1, SN.free a b⟩)", "(fun _ ih => match ih with | ⟨n, hn⟩ => ⟨n, SN.exc hn⟩)"]
        for k, c in enumerate(self.cl):
            m = len(c.prem)
            if m == 0:
                minors.append(f"(⟨1, CN.c{k}⟩)")
                continue
            us = " ".join(["_"] * m)
            ihs = [f"ih{j}" for j in range(m)]
            pats = ", ".join(f"⟨m{j}, g{j}⟩" for j in range(m))
            size = " + ".join([f"m{j}" for j in range(m)] + ["1"])
            gs = " ".join(f"g{j}" for j in range(m))
            minors.append(f"(fun {us} {' '.join(ihs)} => match {', '.join(ihs)} with | {pats} => "
                          f"⟨{size}, CN.c{k} {gs}⟩)")
        lines += ["", "theorem S_SN {a b o : Tree} (h : S a b o) : ∃ n, SN n a b o :=",
                  "  @S.rec (fun a b o _ => ∃ n, SN n a b o) (fun a b o _ => ∃ n, CN n a b o)"]
        lines += ["    " + mi for mi in minors]
        lines += ["    a b o h"]
        return "\n".join(lines) + "\n"

    # ------------------------------------------------------------ one split, as `cases ... with`
    def split(self, hyp, raw_fn, alt_fns):
        """`cases hyp with` on an S- or SN-hypothesis.  raw_fn: () -> lines, or None if the free constructor is
        eliminated; alt_fns: {clause k: (premise names) -> lines} for the clauses whose unification succeeds."""
        lines = [f"cases {hyp} with"]
        if raw_fn is not None:
            lines += ["| free =>"] + _ind(raw_fn())
        hc = self.fresh("hc")
        surv = [k for k in range(len(self.cl)) if k in alt_fns]
        if not surv:
            lines += [f"| exc {hc} =>", f"  cases {hc}"]
            return lines
        inner = [f"cases {hc} with"]
        for k in surv:
            ps = [self.fresh("q") for _ in range(self.nprem[k])]
            inner += [f"| c{k}{(' ' + ' '.join(ps)) if ps else ''} =>"] + _ind(alt_fns[k](ps))
        lines += [f"| exc {hc} =>"] + _ind(inner)
        return lines

    # ------------------------------------------------------------ functionality
    def c_fun(self) -> str:
        pairs = {(p["i"], p["j"]): p for p in self.cert["F"]}
        n = len(self.cl)
        lines = ["/-- Functionality (replay of the checker's F certificate). -/",
                 "theorem C_fun {a b o o' : Tree} (h : C a b o) (h' : C a b o') : o = o' := by",
                 "  cases h with"]
        for i in range(n):
            ps = [self.fresh("q") for _ in range(self.nprem[i])]
            surv = []
            for j in range(n):
                rec = pairs[(min(i, j), max(i, j))]
                if rec["fail"] is None:
                    surv.append((j, rec))
            body = []
            if not surv:
                body = ["cases h'"]
            else:
                body = ["cases h' with"]
                for j, rec in surv:
                    qs = [self.fresh("q") for _ in range(self.nprem[j])]
                    goals = (ps + qs) if i <= j else (qs + ps)
                    body += [f"| c{j}{(' ' + ' '.join(qs)) if qs else ''} =>"] + _ind(self.f_script(rec["tree"], goals))
            lines += [f"  | c{i}{(' ' + ' '.join(ps)) if ps else ''} =>"] + _ind(body, 4)
        return "\n".join(lines) + "\n"

    def f_script(self, node, goals):
        if node["t"] == "eq":
            return ["rfl"]
        g0, rest = goals[0], goals[1:]
        raw = node["raw"]
        raw_fn = None if raw.get("fail") else (lambda: self.f_script(raw["next"], rest))
        alt_fns = {}
        for a in node["alts"]:
            if a.get("fail") is None:
                alt_fns[a["c"]] = (lambda a: lambda qs: self.f_script(a["next"], (qs if a["more"] else []) + rest))(a)
        return self.split(g0, raw_fn, alt_fns)

    # ------------------------------------------------------------ refutations (size-indexed world)
    def sref(self, node, atoms, path, mode, root_id, ctx):
        """atoms: hypothesis names (None: an atom outside a lemma's core, never used).  mode 'top' or 'lemma'."""
        if node["t"] == "lemma":
            args = []
            for p in node["pos"]:
                assert atoms[p] is not None, "core atom missing"
                args.append(atoms[p])
            if node["id"] in self.inline:
                # a plain lemma used once: its proof is replayed here instead of stated separately
                e = self.cert["engine"].table[node["id"]]
                full = [None] * e["full_n"]
                for jj, p in enumerate(e["pos"]):
                    full[p] = args[jj]
                return self.sref(e["tree"], full, [], "top", None, {"tid": {}, "lemma": None, "r": 0})
            self.used_lemmas.add(node["id"])
            return [f"exact (L{node['id']} {' '.join(args)}).elim"]
        if node["t"] == "back":
            if mode != "lemma":
                raise Unsupported("back-link outside its induction")
            tid = ctx["tid"][path[node["anc"]]]
            return [f"exact ih{tid} {' '.join(atoms[p] for p in node['pos'])} (by omega)"]
        nid = id(node)
        if nid in ctx["tid"] and not (mode == "lemma" and nid == root_id):
            tid = ctx["tid"][nid]
            args = " ".join(atoms)
            if mode == "lemma":
                return [f"exact ih{tid} {args} (by omega)"]
            return [f"exact ({ctx['lemma']} _){proj(tid, ctx['r'])} {args} (Nat.lt_succ_self _)"]
        assert node["n"] == len(atoms), (node["n"], len(atoms))
        # v3: clear the atoms that this subtree never uses (smaller contexts: every later substitution and its
        # kernel motive only carries what is needed)
        used = node_used(node)
        clr = [a for i, a in enumerate(atoms) if a is not None and i not in used]
        pre = [f"clear {' '.join(clr)}"] if clr else []
        atoms = [a if i in used else None for i, a in enumerate(atoms)]
        j = node.get("j", 0)
        assert atoms[j] is not None, "split atom outside the core"
        rest = atoms[:j] + atoms[j + 1:]
        path2 = path + [nid]
        raw = node["raw"]
        raw_fn = None if raw.get("fail") else (lambda: self.sref(raw["next"], rest, path2, mode, root_id, ctx))
        alt_fns = {}
        drop = [r for r in rest if r is not None]
        for a in node["alts"]:
            if a.get("fail") is not None:
                continue
            if node["t"] == "split2":
                use_prem = bool(a.get("only_prem"))
            else:
                use_prem = a["via"] == "prem"
            # premises-only child: the other atoms are irrelevant there; clearing them keeps Lean's contexts (and
            # the motives of every later substitution) small
            alt_fns[a["c"]] = (lambda a, use_prem: lambda qs: (
                ([f"clear {' '.join(drop)}"] if (use_prem and drop) else [])
                + self.sref(a["next"], (list(qs) if use_prem else rest), path2, mode, root_id, ctx)))(a, use_prem)
        return pre + self.split(atoms[j], raw_fn, alt_fns)

    def ref_targets(self, tree):
        """Refutation nodes that some back-link points to, in DFS pre-order; each gets '_path' (ancestor ids)."""
        targets = set()
        acc = []

        def walk(node, path):
            if node["t"] == "back":
                targets.add(path[node["anc"]])
                return
            if node["t"] == "lemma":
                return
            node["_path"] = list(path)
            for ch in ref_children(node):
                walk(ch, path + [id(node)])

        def pre(node):
            if node["t"] in ("back", "lemma"):
                return
            if id(node) in targets:
                acc.append(node)
            for ch in ref_children(node):
                pre(ch)
        walk(tree, [])
        pre(tree)
        return acc

    def ind_lemma(self, tree, name) -> tuple:
        """Induction on N for every back-link target Y of the tree: no assignment satisfies Y's atoms with total
        derivation size < N.  Returns (text, ctx)."""
        targets = self.ref_targets(tree)
        r = len(targets)
        ctx = {"tid": {id(t): i for i, t in enumerate(targets)}, "lemma": name, "r": r}
        stmts, scripts = [], []
        for y in targets:
            goal = y["goal"]
            vs = sorted(set().union(*[tvars(g) for g in goal]))
            nm = {v: f"z{j}" for j, v in enumerate(vs)}
            ns = [f"n{j}" for j in range(len(goal))]
            atoms_t = [f"SN {ns[j]} {_lt(g[0], nm)} {_lt(g[1][0], nm)} {_lt(g[1][1], nm)}" for j, g in enumerate(goal)]
            vb = f"{{{' '.join(nm[v] for v in vs)} : Tree}} " if vs else ""
            stmts.append(f"(∀ {vb}{{{' '.join(ns)} : Nat}}, " + " → ".join(atoms_t) + f" → {' + '.join(ns)} < N → False)")
            gs = [self.fresh("g") for _ in goal]
            intro = "intro " + " ".join([nm[v] for v in vs] + ns + gs + ["hlt"])
            body = self.sref(y, gs, y["_path"], "lemma", id(y), ctx)
            scripts.append([intro] + body)
        # `∀ N` first: a goal that STARTS with implicit binders would be auto-introduced by `by`, and the induction
        # hypothesis would lose them (bug seen on A002, 2026-11-20).
        lines = [f"theorem {name} : ∀ N : Nat,", "    " + " ∧\n    ".join(stmts) + " := by", "  intro N",
                 "  induction N with"]
        if r == 1:
            lines.append("  | zero => intros; omega")
            lines.append("  | succ N ih0 =>")          # not `have ih0 := ih`: that would instantiate the binders
            lines += _ind(scripts[0], 4)
        else:
            lines.append(f"  | zero => refine ⟨{', '.join(['?_'] * r)}⟩ <;> intros <;> omega")
            lines.append("  | succ N ih =>")
            lines.append(f"    obtain ⟨{', '.join(f'ih{i}' for i in range(r))}⟩ := ih")
            lines.append(f"    refine ⟨{', '.join(['?_'] * r)}⟩")
            for s in scripts:
                lines += _ind(bullet(s), 4)
        return "\n".join(lines) + "\n", ctx

    def engine_lemmas(self) -> str:
        """The RefEngine lemmas that the law proof uses (transitively), in id order."""
        eng = self.cert.get("engine")
        if eng is None or not self.used_lemmas:
            return ""
        roots = set(self.used_lemmas)
        need = set()
        stack = list(roots)
        while stack:
            k = stack.pop()
            if k in need:
                continue
            need.add(k)
            stack.extend(_lemma_refs(eng.table[k]["tree"]))
        # reference counts inside the needed DAG (law-level uses count too); plain lemmas used exactly once by
        # another lemma are inlined into it
        cnt = collections.Counter()
        for k in need:
            for r in _lemma_ref_list(eng.table[k]["tree"]):
                cnt[r] += 1
        self.inline = {k for k in need if k not in roots and cnt[k] == 1 and eng.table[k]["plain"]}
        self.lemma_count = len(need) - len(self.inline)
        out = []
        for e in eng.table:
            if e["id"] in need and e["id"] not in self.inline:
                out.append(self.engine_lemma_text(e))
        return "\n".join(out)

    def engine_lemma_text(self, e) -> str:
        goal = e["goal"]
        vs = sorted(set().union(*[tvars(g) for g in goal]))
        nm = {v: f"z{j}" for j, v in enumerate(vs)}
        ns = [f"n{j}" for j in range(len(goal))]
        gs = [f"a{j}" for j in range(len(goal))]
        hyps = " ".join(f"({gs[j]} : SN {ns[j]} {_lt(g[0], nm)} {_lt(g[1][0], nm)} {_lt(g[1][1], nm)})"
                        for j, g in enumerate(goal))
        vb = f"{{{' '.join(nm[v] for v in vs)} : Tree}} " if vs else ""
        head = f"theorem L{e['id']} {vb}{{{' '.join(ns)} : Nat}} {hyps} : False := by"
        full = [None] * e["full_n"]
        for j, p in enumerate(e["pos"]):
            full[p] = gs[j]
        if e["plain"]:
            body = self.sref(e["tree"], full, [], "top", None, {"tid": {}, "lemma": None, "r": 0})
            return head + "\n" + "\n".join(_ind(body)) + "\n"
        self.lemma_ind += 1
        text, ctx = self.ind_lemma(e["tree"], f"L{e['id']}_ind")
        body = self.sref(e["tree"], full, [], "top", None, ctx)
        return text + "\n" + head + "\n" + "\n".join(_ind(body)) + "\n"

    # ------------------------------------------------------------ the law
    def prem_proof(self, justs):
        return ["(S.free _ _)" if j[0] == "raw" else f"s{j[1]}" for j in justs]

    def law_script(self, node, obl):
        if node["t"] == "root":
            args = " ".join(self.prem_proof(node["prem"]))
            return [f"exact fire hw{self.root} (C.c{node['c']}{(' ' + args) if args else ''})"]
        if node["t"] == "fire":
            e = self.fresh("he")
            args = " ".join(self.prem_proof(node["prem"]))
            return [f"have {e} := fire hw{node['i']} (C.c{node['c']}{(' ' + args) if args else ''})",
                    f"subst {e}"] + self.law_script(node["next"], obl)
        i = node["i"]
        cp = self.fresh("c")
        alt_fns = {}
        for a in node["alts"]:
            if a.get("fail") is not None:
                continue
            alt_fns[a["c"]] = (lambda a: lambda qs: self.law_alt(a, list(obl) + list(qs)))(a)
        return [f"have {cp} := s{i}"] + self.split(cp, lambda: self.law_script(node["free"], obl), alt_fns)

    def law_alt(self, a, atoms):
        if "refute" not in a:
            return self.law_script(a["next"], atoms)
        if "ref_lemma" not in a:
            raise Unsupported("refutation without a lemma")
        lid, pos = a["ref_lemma"]
        self.used_lemmas.add(lid)
        conv, args = [], []
        for p in pos:
            kk, gg = self.fresh("k"), self.fresh("g")
            conv.append(f"obtain ⟨{kk}, {gg}⟩ := S_SN {atoms[p]}")
            args.append(gg)
        return conv + [f"exact (L{lid} {' '.join(args)}).elim"]

    def law_section(self) -> str:
        x, t = self.law
        nv = nvars(self.law)
        nodes = internal_nodes(t)
        idx = {id(u): i for i, u in enumerate(nodes)}
        xs = [f"x{i}" for i in range(nv)]

        def nmof(u):
            return xs[u] if is_var(u) else f"w{idx[id(u)]}"
        R = len(nodes) - 1
        self.root = R
        hyps = " ".join(f"(hw{i} : op {nmof(u[0])} {nmof(u[1])} = w{i})" for i, u in enumerate(nodes))
        ws = " ".join(f"w{i}" for i in range(len(nodes)))
        lines = [f"theorem law_gen ({' '.join(xs)} {ws} : Tree)", f"    {hyps} :", f"    w{R} = x{x} := by"]
        body = [f"have s{i} := split_S hw{i}" for i in range(R)]
        body += self.law_script(self.cert["law"], [])
        lines += _ind(body)

        def full(u):
            return xs[u] if is_var(u) else f"(op {full(u[0])} {full(u[1])})"
        top = full(t)
        top = top[1:-1] if top.startswith("(") else top
        lines += ["", "/-- The law (oriented as certified) holds for every assignment of trees. -/",
                  f"theorem law ({' '.join(xs)} : Tree) : {top} = x{x} :=",
                  f"  law_gen {' '.join(xs)} {' '.join(['_'] * len(nodes))} {' '.join(['rfl'] * len(nodes))}"]
        pre = ""
        eng_text = self.engine_lemmas()
        if eng_text:
            pre = ("\n/-! Refutations of joint obligations: size-indexed relations; back-links by induction on the "
                   "total derivation size. -/\n" + self.sized_decls() + "\n" + eng_text + "\n")
        return pre + "\n".join(lines) + "\n"


def _lemma_refs(tree) -> set:
    return set(_lemma_ref_list(tree))


def _lemma_ref_list(tree) -> list:
    out = []

    def walk(t):
        if t["t"] == "lemma":
            out.append(t["id"])
        elif t["t"] in ("split", "split2"):
            for ch in ref_children(t):
                walk(ch)
    walk(tree)
    return out


def node_used(node) -> set:
    """Positions of the node's atoms that its refutation subtree uses (split atoms, embedded atoms of back-links and
    lemma uses), mapped up through the children (memoised in node['_used'])."""
    if "_used" in node:
        return node["_used"]
    t = node["t"]
    if t in ("back", "lemma"):
        u = set(node["pos"])
    else:
        n, j = node["n"], node.get("j", 0)
        u = {j}

        def up(child, prem_only):
            if prem_only:
                return
            for i in node_used(child):
                if i < n - 1:
                    u.add(i if i < j else i + 1)
        if not node["raw"].get("fail"):
            up(node["raw"]["next"], False)
        for a in node["alts"]:
            if a.get("fail") is not None:
                continue
            prem_only = bool(a.get("only_prem")) if t == "split2" else a.get("via") == "prem"
            up(a["next"], prem_only)
    node["_used"] = u
    return u


def ref_children(node):
    """Children of a refutation node ('split' or 'split2') that are not closed by unification failure."""
    out = []
    if not node["raw"].get("fail"):
        out.append(node["raw"]["next"])
    for a in node["alts"]:
        if a.get("fail") is None:
            out.append(a["next"])
    return out


def bullet(lines):
    if not lines:
        return []
    return ["· " + lines[0]] + ["  " + l for l in lines[1:]]


def proj(i, r) -> str:
    """Projection of conjunct i out of a right-nested conjunction of r statements."""
    if r == 1:
        return ""
    if i < r - 1:
        return ".2" * i + ".1"
    return ".2" * (r - 1)


LAWNAMES = "xyzwuv"


def lean_file(law_written, law_oriented, orientation, clauses, cert, program_text, info=None) -> str:
    """Complete Lean file: ALPS header for the law as written, model, certificate replay, `solution`."""
    from p8.lean_cert import problem_header
    em = Emitter(law_oriented, clauses, cert)
    if info is None:
        info = {}
    nv = nvars(law_written)
    if orientation == "law":
        opt = "B1M.op"
        args = [LAWNAMES[i] for i in range(nv)]
    else:
        ml, mr = mirror(law_written[0]), mirror(law_written[1])
        mp = {v: i for i, v in enumerate(var_list(mr, var_list(ml)))}
        inv = {i: v for v, i in mp.items()}
        opt = "(fun a b => B1M.op b a)"
        args = [LAWNAMES[inv[j]] for j in range(nv)]
    head = (f"/-\n  Clause-model certificate generated by p8/clauselean.py ({GEN_VERSION}), role B1, lab swarm "
            f"2026-11-20.\n  law (as written): {show_law(law_written)}\n  orientation: {orientation}\n"
            f"  program: {program_text}\n  Core Lean 4 only.  The Lean kernel is the acceptor; the generator is "
            f"untrusted.\n-/\n")
    body = (PRELUDE + "\n" + em.inductives() + S_INV + "\n" + em.c_fun() + GENERIC + "\n"
            + em.law_section() + "\nend B1M\n\n"
            + "theorem solution : Problem.AustinGoal :=\n"
            + f"  ⟨B1M.Tree, {opt}, ⟨B1M.Tree.atom 0, B1M.Tree.atom 1, B1M.atom_ne⟩,\n"
            + f"   fun {' '.join(LAWNAMES[:nv])} => (B1M.law {' '.join(args)}).symm⟩\n")
    footer = "\n#print axioms B1M.law\n#print axioms solution\n"
    info.update(lemmas_emitted=em.lemma_count, lemmas_inlined=len(em.inline), induction_lemmas=em.lemma_ind)
    return head + problem_header(law_written) + body + footer


BANNED = ["sorry", "admit", "native_decide", "unsafe", "implemented_by", "macro_rules", "macro ", "syntax ",
          "elab ", "decreasing_by", "partial ", "opaque ", "axiom "]


def scan(text: str) -> list:
    code = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", " ", code)
    return [t for t in BANNED if t in code]


def compile_lean(path: str, timeout: int = 300, threads: int = 1) -> dict:
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + ["-j", str(threads), path], capture_output=True, text=True, timeout=timeout,
                           encoding="utf-8", errors="replace")
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -9
    secs = round(time.time() - t0, 2)
    axioms = {}
    for name in ("B1M.law", "solution"):
        mm = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", out)
        if mm:
            axioms[name] = sorted(a.strip() for a in mm.group(1).split(",") if a.strip())
        elif f"'{name}' does not depend on any axioms" in out:
            axioms[name] = []
    errors = [ln for ln in out.splitlines() if ": error" in ln or ln.startswith("error")]
    ok = (code == 0 and not errors and "sorry" not in out and "solution" in axioms
          and set(axioms["solution"]) <= ALLOWED_AXIOMS)
    return {"ok": ok, "exit": code, "secs": secs, "axioms": axioms.get("solution"), "axioms_law": axioms.get("B1M.law"),
            "errors": [e[-300:] for e in errors[:3]], "out_head": out[:800] if not ok else ""}


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


# ====================================================================================== one program
def orient(law, clauses, max_branches=20000):
    """Which orientation clause6.check_law accepts: 'law', 'dual' or None (law first)."""
    for o, lm in (("law", law), ("dual", dual(law))):
        if nvars(lm) == nvars(law) and C6.check_law(lm, clauses, max_branches)[0]:
            return o
    return None


def certify(law_text, program_text, out_dir, orientation=None, tag=None, timeout=300, max_branches=20000,
            check_trusted=True, smart=True) -> dict:
    """Certificate -> Lean file -> compile.  Returns a JSON-able record (never raises on a bad program)."""
    rec = {"law": law_text, "program": program_text, "gen": GEN_VERSION, "gen_sha": GEN_SHA, "ok": False}
    t0 = time.process_time()
    w0 = time.time()
    try:
        law = parse_law(law_text)
        nv = nvars(law)
        clauses = parse_program(program_text, nv)
    except Exception as e:  # noqa: BLE001
        rec["why"] = f"parse: {e}"
        return rec
    orients = [orientation] if orientation else ["law", "dual"]
    chosen = None
    for o in orients:
        lm = law if o == "law" else dual(law)
        if nvars(lm) != nv:
            continue
        try:
            clauses_o = parse_program(program_text, nvars(lm))
        except Exception as e:  # noqa: BLE001
            continue
        okc, why, cert, stats = check_law_cert(lm, clauses_o, max_branches)
        if okc:
            chosen = (o, lm, clauses_o, cert, stats)
            break
        rec.setdefault("cert_fail", {})[o] = why
    rec["cert_cpu"] = round(time.process_time() - t0, 3)
    if chosen is None:
        rec["why"] = "certificate: re-implementation rejects " + json.dumps(rec.get("cert_fail"))
        return rec
    o, lm, clauses_o, cert, stats = chosen
    rec.update(orientation=o, clauses=len(clauses_o), stats=stats, backlink_checker=tree_has_backlink(cert))
    if smart:
        t2 = time.process_time()
        rec["refsearch"] = build_refutations(cert, clauses_o)
        rec["refsearch"]["cpu"] = round(time.process_time() - t2, 3)
    if check_trusted:
        t1 = time.process_time()
        trusted = C6.check_law(lm, clauses_o, max_branches)
        rec["trusted"] = list(trusted)
        rec["trusted_cpu"] = round(time.process_time() - t1, 3)
        if not trusted[0]:
            rec["why"] = "clause6.check_law rejects this orientation (disagreement)"
            return rec
    try:
        info = {}
        text = lean_file(law, lm, o, clauses_o, cert, program_text, info)
        rec["emit"] = info
        rec["uses_induction"] = info.get("induction_lemmas", 0) > 0
    except Unsupported as e:
        rec["why"] = f"unsupported: {e}"
        return rec
    bad = scan(text.split("end Problem", 1)[1])
    if bad:
        rec["why"] = f"banned tokens {bad}"
        return rec
    tag = tag or hashlib.sha1((law_text + "|" + program_text).encode()).hexdigest()[:12]
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, f"{tag}.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    rec.update(lean=os.path.relpath(path, LAB).replace("\\", "/"), sha256=sha256_text(text), lean_bytes=len(text),
               lean_lines=text.count("\n"))
    res = compile_lean(path, timeout)
    rec.update(lean_ok=res["ok"], lean_secs=res["secs"], axioms=res["axioms"], axioms_law=res["axioms_law"],
               lean_exit=res["exit"], lean_errors=res["errors"])
    if not res["ok"]:
        rec["why"] = "lean rejected: " + (" | ".join(res["errors"]) or res["out_head"][:300])
        rec["out_head"] = res["out_head"]
    rec["ok"] = res["ok"]
    rec["wall"] = round(time.time() - w0, 2)
    return rec


# ====================================================================================== resumable task runner
PY = sys.executable


def agree_task(task) -> dict:
    """Re-implementation vs clause6.check_law on one program, both orientations (same max_branches)."""
    law = parse_law(task["law"])
    out = {"key": task["key"], "law": task["law"], "program": task["program"], "src": task.get("src")}
    mb = task.get("max_branches", 20000)
    for o in ("law", "dual"):
        lm = law if o == "law" else dual(law)
        try:
            cl = parse_program(task["program"], nvars(lm))
        except Exception as e:  # noqa: BLE001
            out["o_" + o] = {"parse": str(e)}
            continue
        t0 = time.process_time()
        r1 = C6.check_law(lm, cl, mb)
        t1 = time.process_time()
        r2 = check_law_cert(lm, cl, mb)
        t2 = time.process_time()
        # NOTE (2026-11-20 13:45): rows of the first agree run stored the orientation results under the keys "law" /
        # "dual", so "law" overwrote the law text there (recoverable: key A### = row of rows_clause.json, mutant masks
        # are deterministic, seed 0).  From now on the results go under "o_law" / "o_dual".
        out["o_" + o] = {"trusted": list(r1), "mine": [r2[0], r2[1]], "agree": bool(r1[0] == r2[0] and r1[1] == r2[1]),
                  "t_trusted": round(t1 - t0, 3), "t_mine": round(t2 - t1, 3), "stats": r2[3],
                  "backlink": bool(r2[2] is not None and tree_has_backlink(r2[2])),
                  "sizes": ref_sizes(r2[2]) if r2[2] is not None else None}
    return out


def cert_task(task) -> dict:
    t0 = time.process_time()
    rec = certify(task["law"], task["program"], task["out_dir"], task.get("orientation"), task.get("tag"),
                  task.get("timeout", 300), task.get("max_branches", 20000), task.get("check_trusted", True))
    rec["key"] = task["key"]
    for k in ("id", "src", "kind", "by"):
        if k in task:
            rec[k] = task[k]
    rec["py_cpu"] = round(time.process_time() - t0, 3)
    rec["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    return rec


def sleep_task(task) -> dict:
    """Runner self-test only (no mathematics): sleeps task['secs'] seconds."""
    time.sleep(task.get("secs", 1))
    return {"key": task["key"], "slept": task.get("secs", 1)}


TASKS = {"agree": agree_task, "cert": cert_task, "sleep": sleep_task}


def worker_main(kind, tasks_path, out_path):
    """Run a list of tasks; append one JSON line per task to out_path; heartbeat in out_path + '.cur'.
    (Normal priority: at BELOW_NORMAL the workers and their Lean children starved on the shared machine,
    2026-11-20 14:13-14:28: a 1-second file did not finish in 15 minutes.)"""
    tasks = json.load(open(tasks_path, encoding="utf-8"))
    fn = TASKS[kind]
    for t in tasks:
        with open(out_path + ".cur", "w", encoding="utf-8") as fh:
            json.dump({"key": t["key"], "t0": time.time()}, fh)
        try:
            r = fn(t)
        except Exception as e:  # noqa: BLE001
            r = {"key": t["key"], "error": repr(e)[:400]}
        _append(out_path, r)
    with open(out_path + ".cur", "w", encoding="utf-8") as fh:
        json.dump({"key": None, "t0": time.time()}, fh)


def _ac_power() -> bool:
    try:
        from p8 import common as K
        return K.on_ac()
    except Exception:  # noqa: BLE001
        return True


def run_tasks(kind, tasks, out_path, per_task_timeout=120, workers=2, batch=10, cap_cpu_min=None, log=print):
    """Resumable: tasks whose key already has a row in out_path are skipped.  Per-task timeout via heartbeat; a
    killed task gets a row {"key", "timeout": true, "wall": ...}.  cap_cpu_min: stop launching once the summed
    cost (python CPU + Lean wall, + wall of killed tasks) of THIS invocation's rows reaches the cap."""
    done = {r["key"] for r in _jsonl(out_path)}
    todo = [t for t in tasks if t["key"] not in done]
    log(f"{time.strftime('%H:%M:%S')} {kind}: {len(tasks)} tasks, {len(done)} already done, {len(todo)} to run")
    batches = [todo[i:i + batch] for i in range(0, len(todo), batch)]
    running = []
    spent = [0.0]
    stopped = [False]
    paused = [None]
    tmpdir = out_path + ".work"
    os.makedirs(tmpdir, exist_ok=True)
    nb = [0]

    def cost(r):
        if r.get("timeout"):
            return r.get("wall", 0.0)
        return float(r.get("py_cpu") or 0.0) + float(r.get("lean_secs") or 0.0)

    def launch(b):
        nb[0] += 1
        tp = os.path.join(tmpdir, f"b{nb[0]}.json")
        op = os.path.join(tmpdir, f"b{nb[0]}.jsonl")
        json.dump(b, open(tp, "w", encoding="utf-8"))
        if os.path.exists(op):
            os.remove(op)
        env = dict(os.environ)
        p = subprocess.Popen([PY, "-m", "p8.clauselean", "worker", kind, tp, op], cwd=LAB, env=env,
                             stdout=subprocess.DEVNULL, stderr=open(op + ".err", "w"))
        running.append({"p": p, "b": b, "op": op, "seen": 0})

    def harvest(rw, final=False):
        rows = _jsonl(rw["op"])
        new = rows[rw["seen"]:]
        rw["seen"] = len(rows)
        for r in new:
            _append(out_path, r)
            spent[0] += cost(r)
        return {r["key"] for r in rows}

    last_beat = [time.time()]
    while batches or running:
        if time.time() - last_beat[0] > 120:
            last_beat[0] = time.time()
            cur_keys = []
            for rw in running:
                try:
                    cc = json.load(open(rw["op"] + ".cur", encoding="utf-8"))
                    cur_keys.append(f"{cc.get('key')}:{time.time() - cc['t0']:.0f}s")
                except Exception:  # noqa: BLE001
                    cur_keys.append("?")
            log(f"{time.strftime('%H:%M:%S')} alive: running {cur_keys}; batches left {len(batches)}; "
                f"cost {spent[0] / 60:.2f} CPU-min")
        if not stopped[0] and cap_cpu_min is not None and spent[0] >= cap_cpu_min * 60:
            log(f"{time.strftime('%H:%M:%S')} cap reached: {spent[0] / 60:.2f} CPU-min; no new launches")
            stopped[0] = True
            batches = []
        on_ac = _ac_power()
        if not stopped[0] and not on_ac:
            # pause launches until AC returns (running tasks stay monitored); give up after 10 minutes on battery
            if paused[0] is None:
                paused[0] = time.time()
                log(f"{time.strftime('%H:%M:%S')} on battery: pausing launches")
            elif time.time() - paused[0] > 600:
                log(f"{time.strftime('%H:%M:%S')} still on battery after 10 min: stopping launches")
                stopped[0] = True
                batches = []
        elif paused[0] is not None and on_ac:
            log(f"{time.strftime('%H:%M:%S')} AC back after {time.time() - paused[0]:.0f}s: resuming")
            paused[0] = None
        while len(running) < workers and batches and paused[0] is None:
            launch(batches.pop(0))
        time.sleep(0.5)
        for rw in list(running):
            keys = harvest(rw)
            if rw["p"].poll() is not None:
                harvest(rw)
                rest = [t for t in rw["b"] if t["key"] not in keys]
                if rest:
                    log(f"worker exited early ({rw['p'].returncode}); requeue {len(rest)}")
                    for t in rest:
                        r = {"key": t["key"], "error": f"worker exit {rw['p'].returncode}"}
                        _append(out_path, r)
                running.remove(rw)
                continue
            try:
                cur = json.load(open(rw["op"] + ".cur", encoding="utf-8"))
            except Exception:  # noqa: BLE001
                continue
            if cur.get("key") and time.time() - cur["t0"] > per_task_timeout:
                rw["p"].kill()
                rw["p"].wait()
                harvest(rw)
                wall = round(time.time() - cur["t0"], 1)
                r = {"key": cur["key"], "timeout": True, "wall": wall,
                     "finished": time.strftime("%Y-%m-%d %H:%M:%S")}
                t = next((t for t in rw["b"] if t["key"] == cur["key"]), {})
                for k in ("id", "law", "program", "src"):
                    if k in t:
                        r[k] = t[k]
                _append(out_path, r)
                spent[0] += wall
                log(f"{time.strftime('%H:%M:%S')} timeout {cur['key']} after {wall}s")
                keys = {x["key"] for x in _jsonl(rw["op"])} | {cur["key"]}
                rest = [t for t in rw["b"] if t["key"] not in keys]
                running.remove(rw)
                if rest and not stopped[0]:
                    batches.insert(0, rest)
    log(f"{time.strftime('%H:%M:%S')} {kind}: finished; cost this run {spent[0] / 60:.2f} CPU-min")
    return spent[0]


# ====================================================================================== task lists
def archive_rows():
    """Non-target development programs: runs8/clause/rows_clause.json, firewall applied (A1)."""
    from p8 import common as K
    bad = K.firewall_keys()
    rows = json.load(open(os.path.join(LAB, "runs8", "clause", "rows_clause.json"), encoding="utf-8"))
    out, skipped = [], 0
    for i, r in enumerate(rows):
        try:
            k = K.key(parse_law(r["law"]))
        except Exception:  # noqa: BLE001
            skipped += 1
            continue
        if k in bad:
            skipped += 1
            continue
        out.append({"key": f"A{i:03d}", "src": "rows_clause", "law": r["law"], "program": r["target"]})
    return out, skipped


def mutant_rows(base, per_law=3, seed=0):
    """Development-only rejections/acceptances for the agreement test: random masks of the archive laws."""
    import random
    rng = random.Random(seed)
    out = []
    for b in base:
        law = parse_law(b["law"])
        for o, lm in (("law", law), ("dual", dual(law))):
            n = len(internal_nodes(lm[1])) - 1
            for k in range(per_law):
                bits = [rng.random() < 0.4 for _ in range(n)]
                mask = {i for i in range(n) if bits[i]}
                c = C6.mask_clause(lm, mask)
                prog = show_program([c], nvars(lm))
                out.append({"key": f"{b['key']}-{o[0].upper()}{k}", "src": "mutant:" + o, "law": b["law"],
                            "program": prog, "max_branches": 2000})
    return out


def target_rows():
    """The checker-accepted candidates on record (targets; generator frozen before this is called)."""
    rows = []
    for r in _jsonl(os.path.join(LAB, "runs8", "sweep", "clause.jsonl")):
        if r.get("accepted"):
            rows.append({"key": f"sweep:{r['id']}", "id": r["id"], "src": "sweep", "kind": r.get("kind"),
                         "law": r["law"], "program": r["program"], "orientation": r.get("orientation")})
    for r in _jsonl(os.path.join(LAB, "runs8", "sweep", "budget_probe.jsonl")):
        if r.get("accepted"):
            rows.append({"key": f"budget:{r['id']}", "id": r["id"], "src": "budget_probe", "kind": r.get("kind"),
                         "law": r["law"], "program": r["program"], "orientation": r.get("orientation")})
    for r in _jsonl(os.path.join(LAB, "runs8", "clause", "open_probe.jsonl")):
        if r.get("accepted"):
            rows.append({"key": f"open:{r['id']}", "id": r["id"], "src": "open_probe", "kind": r.get("by"),
                         "law": r["law"], "program": r["program"], "orientation": r.get("orientation")})
    for r in _jsonl(os.path.join(LAB, "runs8", "clause", "r10_s0_vet.jsonl")):
        if (r.get("check_law") or [False])[0]:
            rows.append({"key": f"vet:{r['id']}", "id": r["id"], "src": "r10_s0_vet", "kind": r.get("by"),
                         "law": r["law"], "program": r["program"], "orientation": None})
    return rows


# ====================================================================================== CLI
def write_prov(out_path, kind, inputs, settings):
    """Provenance before checking (A5): inputs with sha256, settings, generator version and hash, clock time."""
    prov = {"kind": kind, "started": time.strftime("%Y-%m-%d %H:%M:%S"), "generator": "p8/clauselean.py",
            "gen_version": GEN_VERSION, "gen_sha256": GEN_SHA, "lean": " ".join(LEAN), "settings": settings,
            "inputs": {}}
    for p in inputs:
        fp = os.path.join(LAB, p)
        prov["inputs"][p] = hashlib.sha256(open(fp, "rb").read()).hexdigest() if os.path.exists(fp) else None
    _append(out_path.replace(".jsonl", "") + "_prov.jsonl", prov)
    return prov


def _jsonl(path):
    if not os.path.exists(path):
        return []
    out = []
    with open(path, encoding="utf-8") as fh:
        for ln in fh:
            ln = ln.strip()
            if ln:
                out.append(json.loads(ln))
    return out


def _append(path, rec):
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")


def main(argv=None):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a1 = sub.add_parser("one")
    a1.add_argument("--law", required=True)
    a1.add_argument("--program", required=True)
    a1.add_argument("--orientation", default=None)
    a1.add_argument("--out", default="runs8/swarm/B1/one")
    a1.add_argument("--tag", default=None)
    a1.add_argument("--timeout", type=int, default=300)
    w = sub.add_parser("worker")
    w.add_argument("kind")
    w.add_argument("tasks")
    w.add_argument("out")
    ag = sub.add_parser("agree")
    ag.add_argument("--out", default="runs8/swarm/B1/agree.jsonl")
    ag.add_argument("--mutants", type=int, default=2)
    ag.add_argument("--timeout", type=int, default=60)
    ag.add_argument("--workers", type=int, default=2)
    dv = sub.add_parser("dev")
    dv.add_argument("--out", default="runs8/swarm/B1/dev.jsonl")
    dv.add_argument("--lean-dir", default="runs8/swarm/B1/dev_lean")
    dv.add_argument("--timeout", type=int, default=300)
    dv.add_argument("--workers", type=int, default=2)
    dv.add_argument("--limit", type=int, default=0)
    bt = sub.add_parser("batch")
    bt.add_argument("--out", default="runs8/swarm/B1/targets.jsonl")
    bt.add_argument("--lean-dir", default="proofs/phase8/clause")
    bt.add_argument("--timeout", type=int, default=300)
    bt.add_argument("--workers", type=int, default=2)
    bt.add_argument("--cap-cpu-min", type=float, default=25.0)
    bt.add_argument("--only", default="")
    a = ap.parse_args(argv)
    if a.cmd == "one":
        rec = certify(a.law, a.program, a.out, a.orientation, a.tag, a.timeout)
        print(json.dumps(rec, indent=1, ensure_ascii=False))
    elif a.cmd == "worker":
        worker_main(a.kind, a.tasks, a.out)
    elif a.cmd == "agree":
        base, skipped = archive_rows()
        tasks = base + (mutant_rows(base, a.mutants) if a.mutants else [])
        print(f"archive rows {len(base)} (firewall skipped {skipped}); mutants {len(tasks) - len(base)}")
        run_tasks("agree", tasks, os.path.join(LAB, a.out), a.timeout, a.workers, batch=10)
    elif a.cmd == "dev":
        base, skipped = archive_rows()
        if a.limit:
            base = base[:a.limit]
        for t in base:
            t.update(out_dir=os.path.join(LAB, a.lean_dir), tag=t["key"], timeout=a.timeout)
        print(f"archive rows {len(base)} (firewall skipped {skipped})", flush=True)
        write_prov(os.path.join(LAB, a.out), "dev", ["runs8/clause/rows_clause.json"],
                   {"timeout": a.timeout, "workers": a.workers, "max_branches": 20000, "depth": 2,
                    "lean_threads": 1, "rows": len(base)})
        run_tasks("cert", base, os.path.join(LAB, a.out), a.timeout + 120, a.workers, batch=5)
    elif a.cmd == "batch":
        rows = target_rows()
        if a.only:
            rows = [r for r in rows if r["src"] in a.only.split(",")]
        for t in rows:
            safe = re.sub(r"[^A-Za-z0-9_]", "_", t["key"])
            t.update(out_dir=os.path.join(LAB, a.lean_dir), tag=safe, timeout=a.timeout)
        print(f"target rows {len(rows)}", flush=True)
        write_prov(os.path.join(LAB, a.out), "batch",
                   ["runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl", "runs8/clause/open_probe.jsonl",
                    "runs8/clause/r10_s0_vet.jsonl"],
                   {"timeout": a.timeout, "workers": a.workers, "max_branches": 20000, "depth": 2,
                    "lean_threads": 1, "rows": len(rows), "cap_cpu_min": a.cap_cpu_min, "only": a.only})
        run_tasks("cert", rows, os.path.join(LAB, a.out), a.timeout + 120, a.workers, batch=5,
                  cap_cpu_min=a.cap_cpu_min)


if __name__ == "__main__":
    main()
