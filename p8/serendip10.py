"""D3 of the swarm of 2026-11-20: the serendipity channel for clause models (rule A6) and consistency alarms.

MATHEMATICS.  A clause program P (semantics: docstring of protected/phase6/clause6.py) defines one magma M_P on the
finite binary trees over countably many atoms: C is the least relation closed under P's clauses,
S(a,b,o) <=> o = <a,b> or C(a,b,o), and a.b = o if C(a,b,o), else <a,b>.  M_P is nontrivial (two atoms differ).
For a law L: x = t,
    M_P |= L        gives L's class a nontrivial model (the infinite side);
    M_P |= dual(L)  does too, since the opposite magma M_P^op (a o b := b.a) satisfies L.
So every program is matched against every law of the universe in BOTH orientations.  A law that holds in M_P and was
not the law P was made for is a Level-3 (serendipitous) structure-law incidence.

PIPELINE.  Rejection in A and B is exact (a concrete assignment at which the law definitely fails in M_P); acceptance
comes only from clause6.check_law (the lab's sound checker); clausever (independent code) is second evidence.
  A  generic assignment sigma0 (variable i -> atom i), vectorised over a hash-consed DAG that holds every subterm of
     every oriented law.  A node can take a value other than its free pair only if some clause head matches its input
     pair.  With numpy each clause head is matched against all DAG nodes at once (one array test per pattern
     position: is-a-pair at inner positions, equality at repeated variables); only matched nodes and their ancestors
     are evaluated exactly (dirty propagation in id order, which is topological because children are interned
     first).  A law survives iff its root evaluates to atom 0 (= x) or to UNKNOWN.
  B  further assignments for the A-survivors: every map of the variables into three atoms, then random maps into a
     pool of small trees and firing instances of P's clauses.  One definite failure rejects.
  C  clause6.check_law (branch limit 20,000) on the B-survivors, in one worker process with a wall-clock timeout;
     and, as a soundness cross-test of the checker, on B-rejected pairs (a definite counterexample is on disk, so an
     acceptance is a CONSISTENCY ALARM).
  D  p8.clausever.run on every pair that check_law accepts outside the program's home law, and on every alarm pair.
CONSISTENCY ALARMS: (1) check_law accepts a law ALPS lists as TRIVIAL (a nontrivial model of a trivial law cannot
exist); (2) check_law accepts a pair for which B holds a definite counterexample; (3) A or B rejects a program's own
home law (the program was certified for it); (4) two clauses fire with different outputs (not a magma).

EXACT EVALUATOR (own code; shares only the clause parser with protected/).  op(a, b) on hash-consed ground trees:
match each clause head against (a, b) (all head variables, hence the output, become ground), then decide the
premises by SLD resolution over trees: a premise with ground inputs is decided through the memoised op (S holds iff
h = <p,q> or h = the C-output; C holds iff P fires), a premise with open inputs branches into Raw (h = <p,q>) and
resolution against every clause head (fresh variables, occurs check).  Every answer is exact or UNKNOWN: UNKNOWN when
resolution depth or the step budget is exhausted without a derivation, or when a ground evaluation depends on itself
(a cycle; the least fixed point is then not decided locally).  UNKNOWN never rejects.

  python -m p8.serendip10 build    [--universe main|dev]
  python -m p8.serendip10 selftest                         (development material only)
  python -m p8.serendip10 run --stage A|B|C|D [--universe main|dev] [--cpu-cap SECONDS]
  python -m p8.serendip10 report   [--universe main|dev]
Outputs: runs8/swarm/D3/<universe>/.  Every stage appends JSON lines and resumes where it stopped.
Human-written machinery (credit, rule A1): this module (D3 agent, 2026-11-20), clause6/clausedsl6 (phase 6),
clausever (2026-11-20).
"""
from __future__ import annotations

import argparse
import hashlib
import heapq
import itertools
import json
import multiprocessing as mp
import random
import sys
import time
from pathlib import Path

import numpy as np

from protected.phase5.terms5 import class_key, dual, law_key, parse_law, show_law
from protected.phase6 import clausedsl6

sys.setrecursionlimit(20000)

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "D3"
NATOMS = 8
UNK = -1
NOFIRE = -2

# Fixed before any target run (rule A1); the selftest on development material uses the same values.
SETTINGS = {"maxd": 4, "max_steps": 20000, "b_atoms": 3, "b_random": 200, "b_fire_attempts": 60, "b_pool_cap": 300,
            "c_max_branches": 20000, "c_timeout_s": 60, "c_cross_cap": 400, "c_home_sample": 40,
            "c_trivial_sample": 300, "d_trials": 500, "d_seed": 0, "d_timeout_s": 60,   # d_trials 2000 -> 500 at
            # 14:20, before stage D touched the main universe (dev used 2000)
            # 13:24 (after main stage A stalled on P1083; programs P0000-P1082 ran without these caps): per-program
            # CPU deadlines; past them every new evaluation is UNKNOWN, which never rejects
            "a_prog_cpu_s": 15, "b_prog_cpu_s": 30,
            # 13:29 (after stage A left one program, P1174, with 14,996 UNKNOWN laws): per-program caps on the pairs
            # examined in B and C, open-entry columns first; the rest is recorded as untested / capped
            "b_max_pairs_per_prog": 1500, "c_max_survivors_per_prog": 60}

SRC = {
    "sweep": "runs8/sweep/clause.jsonl",
    "budget": "runs8/sweep/budget_probe.jsonl",
    "open_probe": "runs8/clause/open_probe.jsonl",
    "vet": "runs8/clause/r10_s0_vet.jsonl",
    "archive": "runs8/clause/rows_clause.json",
    "alps": "runs8/alps_status.json",
    "hunt": "research/hunt_open_list.json",
    "open_all": "runs8/sets/open_all.json",
    "hard_all": "runs8/sets/hard_all.json",
}


# ---------------------------------------------------------------------------------------------------------- io
def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read_jsonl(p):
    p = Path(p)
    if not p.exists():
        return []
    out = []
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass                      # a line cut by an interruption; the stage redoes that unit
    return out


def append_jsonl(p, rec):
    with Path(p).open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec) + "\n")


def on_ac() -> bool:
    try:
        from p8.common import on_ac as _on_ac
        return _on_ac()
    except Exception:
        return True


def key(law) -> str:
    return str(class_key(law))


# ---------------------------------------------------------------------------------------------------------- trees
class Trees:
    """Hash-consed finite binary trees.  Ids 0..NATOMS-1 are atoms; a pair is interned after its children, so a
    child's id is always smaller than its parent's (id order is a topological order)."""

    def __init__(self, natoms=NATOMS):
        self.L = [-1] * natoms
        self.R = [-1] * natoms
        self.ids = {}

    def pair(self, a, b):
        k = (a, b)
        i = self.ids.get(k)
        if i is None:
            i = len(self.L)
            self.L.append(a)
            self.R.append(b)
            self.ids[k] = i
        return i

    def term(self, t, env):
        """A law term (variables = ints >= 0, products = 2-tuples) under env (variable -> tree id)."""
        if isinstance(t, int):
            return env[t]
        return self.pair(self.term(t[0], env), self.term(t[1], env))

    def truncate(self, n):
        for i in range(n, len(self.L)):
            del self.ids[(self.L[i], self.R[i])]
        del self.L[n:]
        del self.R[n:]

    def show(self, i):
        if i == UNK:
            return "?"
        if self.L[i] < 0:
            return "abcdefgh"[i]
        return f"<{self.show(self.L[i])},{self.show(self.R[i])}>"

    def size(self, i):
        return 1 if self.L[i] < 0 else 1 + self.size(self.L[i]) + self.size(self.R[i])

    def subtrees(self, i, acc):
        acc.add(i)
        if self.L[i] >= 0:
            self.subtrees(self.L[i], acc)
            self.subtrees(self.R[i], acc)
        return acc

    def to_nested(self, i):
        """for clausever / clause6.Concrete: atoms are strings, pairs are 2-tuples"""
        if self.L[i] < 0:
            return "abcdefgh"[i]
        return (self.to_nested(self.L[i]), self.to_nested(self.R[i]))


# ---------------------------------------------------------------------------------------------------------- programs
def _conv(t, m):
    """clause6 term (int variable / 2-tuple) -> template: variable j -> -(j+1)."""
    if isinstance(t, int):
        if t not in m:
            m[t] = len(m)
        return -(m[t] + 1)
    return (_conv(t[0], m), _conv(t[1], m))


def _shift(t, b):
    """rename template variables apart: -(j+1) -> -(b+j+1)"""
    if isinstance(t, int):
        return t - b
    return (_shift(t[0], b), _shift(t[1], b))


def _tvars(t, acc):
    if isinstance(t, int):
        acc.add(t)
    else:
        _tvars(t[0], acc)
        _tvars(t[1], acc)
    return acc


def parse_clauses(text):
    """Clause objects of clause6 from program text; clausedsl6 first, the length-unlimited clausever parser as a
    fallback (same grammar)."""
    try:
        return clausedsl6.parse_program(text, 0)
    except clausedsl6.ParseError:
        from protected.phase6.clause6 import Clause
        from p8 import clausever
        out = []
        for prem, head in clausever.parse_program(text):
            m = {}

            def r(t):
                if isinstance(t, tuple):
                    return (r(t[0]), r(t[1]))
                if t not in m:
                    m[t] = len(m)
                return m[t]
            hd = tuple(r(u) for u in head)
            out.append(Clause([tuple(r(u) for u in p) for p in prem], hd))
        return out


def canon_program(text) -> str:
    """Program text up to renaming of variables (names h1, h2, ... in order of first occurrence)."""
    return clausedsl6.show_program(parse_clauses(text), 0)


class Prog:
    def __init__(self, text):
        self.text = text
        self.clauses = []
        self.out_in_head = True           # information only: every output variable occurs in the head inputs
        for c in parse_clauses(text):
            m = {}
            head = tuple(_conv(u, m) for u in c.head)
            prem = [tuple(_conv(u, m) for u in p) for p in c.prem]
            if not _tvars(head[2], set()) <= _tvars(head[0], set()) | _tvars(head[1], set()):
                self.out_in_head = False
            self.clauses.append((prem, head, len(m)))


class Budget(Exception):
    pass


class Cycle(Exception):
    pass


class NonFunctional(Exception):
    pass


class Model:
    """Exact evaluation of M_P on ground trees, with UNKNOWN as the only escape."""

    def __init__(self, T: Trees, prog: Prog, maxd=None, max_steps=None, deadline=None):
        self.T, self.P = T, prog
        self.maxd = SETTINGS["maxd"] if maxd is None else maxd
        self.max_steps = SETTINGS["max_steps"] if max_steps is None else max_steps
        self.deadline = deadline          # process_time after which new top-level evaluations return UNK
        self.memo = {}
        self.busy = set()
        self.steps = 0
        self.stats = {"calls": 0, "fired": 0, "unknown": 0, "cycle": 0, "budget": 0, "recursion": 0, "deadline": 0}
        self.alarms = []

    # -- substitutions: variables are negative ints, ground trees are ids >= 0, open pairs are 2-tuples
    @staticmethod
    def _walk(t, s):
        while isinstance(t, int) and t < 0 and t in s:
            t = s[t]
        return t

    def _resolve(self, t, s):
        if isinstance(t, int):
            if t >= 0:
                return t
            u = s.get(t)
            return t if u is None else self._resolve(u, s)
        a = self._resolve(t[0], s)
        b = self._resolve(t[1], s)
        if isinstance(a, int) and a >= 0 and isinstance(b, int) and b >= 0:
            return self.T.pair(a, b)
        return (a, b)

    def _occurs(self, v, t, s):
        t = self._walk(t, s)
        if isinstance(t, int):
            return t == v
        return self._occurs(v, t[0], s) or self._occurs(v, t[1], s)

    def _unify(self, a, b, s):
        s = dict(s)
        L, R = self.T.L, self.T.R
        stack = [(a, b)]
        while stack:
            x, y = stack.pop()
            x, y = self._walk(x, s), self._walk(y, s)
            if x == y:
                continue
            if isinstance(x, int) and x < 0:
                if self._occurs(x, y, s):
                    return None
                s[x] = y
                continue
            if isinstance(y, int) and y < 0:
                if self._occurs(y, x, s):
                    return None
                s[y] = x
                continue
            if isinstance(x, int):                       # ground tree
                if isinstance(y, int) or L[x] < 0:       # two different ground trees, or an atom against a pair
                    return None
                stack.append((L[x], y[0]))
                stack.append((R[x], y[1]))
                continue
            if isinstance(y, int):
                if L[y] < 0:
                    return None
                stack.append((x[0], L[y]))
                stack.append((x[1], R[y]))
                continue
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
        return s

    def _gmatch(self, p, t, th):
        if isinstance(p, int):
            v = th.get(p)
            if v is None:
                th[p] = t
                return True
            return v == t
        L = self.T.L
        if L[t] < 0:
            return False
        return self._gmatch(p[0], L[t], th) and self._gmatch(p[1], self.T.R[t], th)

    # -- the operation
    def op(self, a, b):
        c = self.cfire(a, b)
        if c == NOFIRE:
            return self.T.pair(a, b)
        return c                                        # the C-output, or UNK

    def cfire(self, a, b):
        """The output o with C(a, b, o), NOFIRE if there is none, UNK if undecided."""
        k = (a, b)
        r = self.memo.get(k)
        if r is not None:
            return r
        top = not self.busy
        if top:
            if self.deadline is not None and time.process_time() > self.deadline:
                self.stats["deadline"] += 1          # not memoised: UNK only for this program's capped pass
                return UNK
            self.steps = 0
        elif k in self.busy:
            raise Cycle()
        self.busy.add(k)
        try:
            r = self._cfire(a, b)
        except (Cycle, Budget, RecursionError) as e:
            self.busy.discard(k)
            if not top:
                raise
            self.stats[{"Cycle": "cycle", "Budget": "budget"}.get(type(e).__name__, "recursion")] += 1
            r = UNK
        except NonFunctional as e:
            self.busy.discard(k)
            if not top:
                raise
            self.alarms.append({"kind": "non-functional", "at": [self.T.show(a), self.T.show(b)], "info": str(e)})
            r = UNK
        else:
            self.busy.discard(k)
        self.stats["calls"] += 1
        if r == UNK:
            self.stats["unknown"] += 1
        elif r != NOFIRE:
            self.stats["fired"] += 1
        self.memo[k] = r
        return r

    def _cfire(self, a, b):
        """The output variable need not occur in the head inputs (a mask clause can determine x through a premise,
        e.g. S(<h1,<x,x>>,y,h2) => C(y,<y,h2>,x)), so it is read from the premises' solution.  For a program that
        passed clause6's functionality check every solution gives the same output; a solution that leaves the
        output open would mean infinitely many outputs and is raised as NonFunctional (an alarm)."""
        outs, cut = set(), False
        for prem, head, nv in self.P.clauses:
            th = {}
            if not (self._gmatch(head[0], a, th) and self._gmatch(head[1], b, th)):
                continue
            st = {"fresh": nv + 1}
            r, ct = self._solve([("S", p, q, h, 0) for p, q, h in prem], th, st)
            if r is not None:
                out = self._resolve(head[2], r)
                if not (isinstance(out, int) and out >= 0):
                    raise NonFunctional("output left open by a solution of the premises")
                outs.add(out)
            elif ct:
                cut = True
        if len(outs) > 1:
            raise NonFunctional(f"outputs {[self.T.show(o) for o in outs]}")
        if outs:
            return outs.pop()
        return UNK if cut else NOFIRE

    @staticmethod
    def _vs(t, acc):
        if isinstance(t, int):
            if t < 0:
                acc.add(t)
        else:
            Model._vs(t[0], acc)
            Model._vs(t[1], acc)
        return acc

    def _solve(self, goals, s, st):
        """Returns (solution, cut): a substitution solving every goal, or None with cut = True when the failure is
        not definitive (a depth bound or an UNKNOWN ground evaluation was met in this subtree)."""
        self.steps += 1
        if self.steps > self.max_steps:
            raise Budget()
        if not goals:
            return s, False
        goals = [(k, self._resolve(p, s), self._resolve(q, s), self._resolve(h, s), d) for k, p, q, h, d in goals]
        # (1) free premise: S(p,q,h) whose output h is a variable occurring in no other goal and not in p, q.  Raw
        #     satisfies it and constrains nothing else, so the rest is satisfiable iff the whole is (complete).
        while True:
            gv = [self._vs((p, (q, h)), set()) for _, p, q, h, _ in goals]
            free = None
            for i, (k, p, q, h, d) in enumerate(goals):
                if k == "S" and isinstance(h, int) and h < 0 and h not in self._vs((p, q), set()) and \
                        not any(h in gv[j] for j in range(len(goals)) if j != i):
                    free = i
                    break
            if free is None:
                break
            k, p, q, h, d = goals.pop(free)
            s = dict(s)
            s[h] = self._resolve((p, q), s)
            if not goals:
                return s, False
        # (2) variable-disjoint groups are independent: solve each alone; one definite failure fails the conjunction
        if len(goals) > 1:
            comp = list(range(len(goals)))

            def find(i):
                while comp[i] != i:
                    comp[i] = comp[comp[i]]
                    i = comp[i]
                return i
            owner = {}
            for i, vs in enumerate(gv):
                for v in vs:
                    if v in owner:
                        comp[find(i)] = find(owner[v])
                    else:
                        owner[v] = i
            groups = {}
            for i in range(len(goals)):
                groups.setdefault(find(i), []).append(goals[i])
            if len(groups) > 1:
                merged, cut = dict(s), False
                for g in sorted(groups.values(), key=len):
                    r, c = self._solve1(g, s, st)
                    if r is None:
                        if not c:
                            return None, False
                        cut = True
                    elif not cut:
                        for v, t in r.items():
                            if v not in s:
                                merged[v] = t
                return (None, True) if cut else (merged, False)
        return self._solve1(goals, s, st)

    def _solve1(self, goals, s, st):
        """one SLD step on a connected goal list: select, branch, recurse"""
        sel, best = None, 9
        for i, (kind, p, q, h, d) in enumerate(goals):
            pr, qr = self._resolve(p, s), self._resolve(q, s)
            if isinstance(pr, int) and pr >= 0 and isinstance(qr, int) and qr >= 0:
                sel, best = (i, pr, qr), 0
                break
            hr = self._resolve(h, s)
            sc = 1 if (isinstance(hr, int) and hr >= 0) else 2
            if sc < best:
                sel, best = (i, pr, qr), sc
        i, pr, qr = sel
        kind, p, q, h, d = goals[i]
        rest = goals[:i] + goals[i + 1:]
        cut = False
        if best == 0:                                   # ground inputs: decided through the memoised op
            c = self.cfire(pr, qr)
            opts = [self.T.pair(pr, qr)] if kind == "S" else []
            if c >= 0:
                opts.append(c)
            for o in opts:
                s1 = self._unify(h, o, s)
                if s1 is not None:
                    r, ct = self._solve(rest, s1, st)
                    if r is not None:
                        return r, False
                    cut |= ct
            return None, cut or c == UNK
        if kind == "S":                                 # Raw
            s1 = self._unify(h, (p, q), s)
            if s1 is not None:
                r, ct = self._solve(rest, s1, st)
                if r is not None:
                    return r, False
                cut |= ct
        if d >= self.maxd:                              # C by resolution, depth-bounded
            return None, True
        for prem, head, nv in self.P.clauses:
            b0 = st["fresh"]
            st["fresh"] += nv + 1
            hd = (_shift(head[0], b0), (_shift(head[1], b0), _shift(head[2], b0)))
            s1 = self._unify((p, (q, h)), hd, s)
            if s1 is None:
                continue
            new = [("S", _shift(pp, b0), _shift(qq, b0), _shift(hh, b0), d + 1) for pp, qq, hh in prem]
            r, ct = self._solve(rest + new, s1, st)
            if r is not None:
                return r, False
            cut |= ct
        return None, cut

    def ev(self, t, env):
        """value of the law term t (variables ints, products tuples) under env (list: variable -> tree id)"""
        if isinstance(t, int):
            return env[t]
        a = self.ev(t[0], env)
        if a == UNK:
            return UNK
        b = self.ev(t[1], env)
        if b == UNK:
            return UNK
        return self.op(a, b)


# ---------------------------------------------------------------------------------------------------------- universe
def _forbidden_dev_keys():
    """classes that development may never touch: firewall (frozen open list, listed order-five laws, ladder units),
    ALPS OPEN classes listed in open_all, ALPS AUSTIN_PROVEN, ALPS NO_FINITE_MODEL and OPEN classes in general"""
    from p8.common import firewall_keys
    bad = set(firewall_keys())
    alps = json.loads((LAB / SRC["alps"]).read_text(encoding="utf-8"))["rows"]
    for r in alps:
        if r["status"] in ("AUSTIN_PROVEN", "NO_FINITE_MODEL", "OPEN", "SATISFIABLE_ONLY"):
            bad.add(key(parse_law(r["law"])))
    for t in json.loads((LAB / SRC["open_all"]).read_text(encoding="utf-8"))["laws"].values():
        bad.add(key(parse_law(t)))
    return bad


def build_programs(universe):
    """Every certified program on record; for 'dev' only archive programs whose home law is development material."""
    progs, order = {}, []

    def add(src, eid, law_text, orient, by, text):
        L = parse_law(law_text)
        Lo = L if orient == "law" else dual(L)
        ck = canon_program(text)
        rec = progs.get(ck)
        if rec is None:
            rec = {"pid": f"P{len(order):04d}", "text": text, "canon": ck, "origins": [], "home_keys": [],
                   "home_lkeys": []}
            Pr = Prog(text)
            rec["nclauses"] = len(Pr.clauses)
            rec["out_in_head"] = Pr.out_in_head
            progs[ck] = rec
            order.append(ck)
        rec["origins"].append({"src": src, "id": eid, "law": law_text, "orientation": orient, "by": by})
        k, lk = key(L), law_key(Lo)
        if k not in rec["home_keys"]:
            rec["home_keys"].append(k)
        if lk not in rec["home_lkeys"]:
            rec["home_lkeys"].append(lk)

    if universe == "main":
        for r in read_jsonl(LAB / SRC["sweep"]):
            if r.get("accepted"):
                add("sweep", r["id"], r["law"], r.get("orientation", "law"), "symbolic:" + r.get("kind", "?"),
                    r["program"])
        for r in read_jsonl(LAB / SRC["budget"]):
            if r.get("accepted"):
                add("budget_probe", r["id"], r["law"], r.get("orientation", "law"), "symbolic:" + r.get("kind", "?"),
                    r["program"])
        for r in read_jsonl(LAB / SRC["open_probe"]):
            if r.get("accepted"):
                add("open_probe", r["id"].split(":")[-1], r["law"], r.get("orientation", "law"), r.get("by", "?"),
                    r["program"])
        for r in read_jsonl(LAB / SRC["vet"]):
            if r.get("check_law", [False])[0] is True:
                add("vet", r["id"].split(":")[-1], r["law"], "law", r.get("by", "?"), r["program"])
    bad = _forbidden_dev_keys() if universe == "dev" else set()
    arc = json.loads((LAB / SRC["archive"]).read_text(encoding="utf-8"))
    for i, r in enumerate(arc):
        if universe == "dev" and key(parse_law(r["law"])) in bad:
            continue
        add("archive", f"arc{i:03d}", r["law"], "law", "archive", r["target"])
    return [progs[c] for c in order]


def build_universe(universe):
    """Columns = duality classes; each column carries its oriented laws (the reference law L and dual(L))."""
    alps = json.loads((LAB / SRC["alps"]).read_text(encoding="utf-8"))["rows"]
    cols, order = {}, []

    def col(L, text):
        k = key(L)
        c = cols.get(k)
        if c is None:
            c = {"col": len(order), "key": k, "ref": show_law(L), "alps": [], "hunt": [], "open_all": [], "other": []}
            cols[k] = c
            order.append(k)
        return c

    if universe == "main":
        from p8.common import open_list, OPEN_LIST_SHA
        for i, r in enumerate(alps):
            L = parse_law(r["law"])
            col(L, r["law"])["alps"].append({"row": i, "status": r["status"], "law": r["law"]})
        for e in open_list()["entries"]:
            L = parse_law(e["law"])
            col(L, e["law"])["hunt"].append({"id": e["id"], "law": e["law"], "target": e.get("target"),
                                              "source": e.get("source"), "status": e.get("status")})
        for oid, t in json.loads((LAB / SRC["open_all"]).read_text(encoding="utf-8"))["laws"].items():
            col(parse_law(t), t)["open_all"].append({"id": oid, "law": t})
        frozen = {"open_list_sha256": OPEN_LIST_SHA}
    else:
        from protected.phase5 import record5
        bad = _forbidden_dev_keys()
        for i, r in enumerate(alps):
            if r["status"] in ("TRIVIAL", "HAS_FINITE_MODEL"):
                L = parse_law(r["law"])
                if key(L) not in bad:
                    col(L, r["law"])["alps"].append({"row": i, "status": r["status"], "law": r["law"]})
        for n, t in record5.KNOWN_AUSTIN_10.items():
            col(parse_law(t), t)["other"].append({"id": f"KA{n}", "law": t, "status": "public Austin (Table 20.1)"})
        for p in build_programs("dev"):
            for o in p["origins"]:
                L = parse_law(o["law"])
                c = col(L, o["law"])
                if not any(x["id"] == o["id"] for x in c["other"]):
                    c["other"].append({"id": o["id"], "law": o["law"], "status": "archive home (certified)"})
        frozen = {}
    olaws = []
    for k in order:
        c = cols[k]
        L0 = parse_law(c["ref"])
        D0 = dual(L0)
        c["olaws"] = [len(olaws)]
        olaws.append({"ol": len(olaws), "col": c["col"], "orient": "L", "law": show_law(L0), "lkey": law_key(L0)})
        if law_key(D0) != law_key(L0):
            c["olaws"].append(len(olaws))
            olaws.append({"ol": len(olaws), "col": c["col"], "orient": "D", "law": show_law(D0), "lkey": law_key(D0)})
    inputs = {name: {"path": p, "sha256": sha(LAB / p)} for name, p in SRC.items()}
    return {"written": now(), "universe": universe, "frozen": frozen, "inputs": inputs, "settings": SETTINGS,
            "columns": [cols[k] for k in order], "olaws": olaws}


def udir(universe):
    d = OUT / universe
    d.mkdir(parents=True, exist_ok=True)
    return d


def load(universe):
    d = udir(universe)
    U = json.loads((d / "universe.json").read_text(encoding="utf-8"))
    P = json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]
    return U, P


def cmd_build(universe):
    d = udir(universe)
    if (d / "universe.json").exists():
        print("universe.json exists (frozen); not rebuilt")
        return
    U = build_universe(universe)
    P = build_programs(universe)
    (d / "universe.json").write_text(json.dumps(U), encoding="utf-8")
    (d / "programs.json").write_text(json.dumps({"written": now(), "universe": universe, "programs": P}),
                                     encoding="utf-8")
    print(f"{universe}: {len(U['columns'])} columns, {len(U['olaws'])} oriented laws, {len(P)} programs "
          f"(sha256 universe {sha(d / 'universe.json')[:16]})")


# ---------------------------------------------------------------------------------------------------------- stage A
def vmatch(pat, Ln, Rn, ISP, nodes):
    """Node ids among `nodes` whose tree matches the pattern pat (template: variables < 0, pairs = 2-tuples).
    Exact for the free tree of each node.  Progressive filtering: each test shrinks the candidate array."""
    pair_paths, varpos = [], {}
    stack = [(pat, ())]
    while stack:
        p, path = stack.pop()
        if isinstance(p, int):
            varpos.setdefault(p, []).append(path)
        else:
            if path:
                pair_paths.append(path)
            stack.append((p[1], path + (1,)))
            stack.append((p[0], path + (0,)))
    idx = nodes
    cache = {(): idx}

    def at(path):
        a = cache.get(path)
        if a is None:
            par = at(path[:-1])
            a = (Ln if path[-1] == 0 else Rn)[par]
            cache[path] = a
        return a

    def keep(mask):
        nonlocal idx, cache
        idx = idx[mask]
        cache = {k: v[mask] for k, v in cache.items()}

    for path in sorted(pair_paths, key=len):
        keep(ISP[at(path)])
        if idx.size == 0:
            return idx
    for ps in varpos.values():
        for p2 in ps[1:]:
            keep(at(ps[0]) == at(p2))
            if idx.size == 0:
                return idx
    return idx


class Dag:
    def __init__(self, U):
        self.T = Trees()
        env0 = list(range(NATOMS))
        self.roots = [self.T.term(parse_law(o["law"])[1], env0) for o in U["olaws"]]
        self.N = N = len(self.T.L)
        L = np.array(self.T.L, dtype=np.int64)
        R = np.array(self.T.R, dtype=np.int64)
        self.ISP = np.append(L >= 0, False)
        self.Ln = np.append(np.where(L < 0, N, L), N)          # atoms point to the sentinel N
        self.Rn = np.append(np.where(R < 0, N, R), N)
        self.pairs = np.nonzero(L >= 0)[0]
        self.parents = [[] for _ in range(N)]
        for k in self.pairs.tolist():
            l, r = self.T.L[k], self.T.R[k]
            self.parents[l].append(k)
            if r != l:
                self.parents[r].append(k)
        self.root_of = {}
        for j, r in enumerate(self.roots):
            self.root_of.setdefault(r, []).append(j)


def stage_a_program(D: Dag, prog: Prog):
    model = Model(D.T, prog, deadline=time.process_time() + SETTINGS["a_prog_cpu_s"])
    cands = set()
    for prem, head, nv in prog.clauses:
        cands.update(vmatch((head[0], head[1]), D.Ln, D.Rn, D.ISP, D.pairs).tolist())
    val = {}
    heap = sorted(cands)
    seen = set(cands)
    T = D.T
    while heap:
        k = heapq.heappop(heap)
        l, r = T.L[k], T.R[k]
        a, b = val.get(l, l), val.get(r, r)
        v = UNK if (a == UNK or b == UNK) else model.op(a, b)
        if v != k:
            val[k] = v
            for p in D.parents[k]:
                if p not in seen:
                    seen.add(p)
                    heapq.heappush(heap, p)
    passes, unks = [], []
    for k in seen:
        js = D.root_of.get(k)
        if js:
            v = val.get(k, k)
            if v == 0:
                passes += js
            elif v == UNK:
                unks += js
    return sorted(passes), sorted(unks), len(cands), len(seen), model


def stage_a(universe, cpu_cap):
    U, P = load(universe)
    d = udir(universe)
    out = d / "stageA.jsonl"
    done = {r["pid"] for r in read_jsonl(out)}
    t0 = time.process_time()
    D = Dag(U)
    print(f"DAG: {D.N} trees ({len(D.pairs)} pairs) for {len(U['olaws'])} oriented laws; "
          f"built in {time.process_time() - t0:.1f} s")
    n = 0
    for p in P:
        if p["pid"] in done:
            continue
        if time.process_time() - t0 > cpu_cap:
            print("cpu cap reached; resume later")
            break
        if not on_ac():
            print("on battery: stopping")
            break
        c0 = time.process_time()
        prog = Prog(p["text"])
        passes, unks, nc, nd, model = stage_a_program(D, prog)
        D.T.truncate(D.N)
        home = [j for j in passes + unks if U["olaws"][j]["lkey"] in p["home_lkeys"]]
        rec = {"pid": p["pid"], "pass": passes, "unk": unks, "cands": nc, "dirty": nd,
               "home_found": sorted(home), "home_expected": p["home_lkeys"], "stats": model.stats,
               "alarms": model.alarms, "cpu": round(time.process_time() - c0, 4)}
        append_jsonl(out, rec)
        n += 1
    cpu = time.process_time() - t0
    ledger(universe, "A", cpu, n)
    print(f"stage A: {n} programs this call, cpu {cpu:.1f} s")


def ledger(universe, stage, cpu, units, worker_cpu=0.0):
    append_jsonl(OUT / "cpu_ledger.jsonl", {"time": now(), "universe": universe, "stage": stage,
                                             "main_cpu_s": round(cpu, 2), "worker_cpu_s": round(worker_cpu, 2),
                                             "units": units})


# ---------------------------------------------------------------------------------------------------------- stage B
def build_pool(model: Model, rng: random.Random):
    T = model.T
    base = list(range(4)) + [T.pair(a, b) for a in range(3) for b in range(3)]
    fire = []
    for prem, head, nv in model.P.clauses:
        for _ in range(SETTINGS["b_fire_attempts"]):
            env = {}

            def inst(t):
                if isinstance(t, int):
                    if t not in env:
                        env[t] = rng.choice(base)
                    return env[t]
                return T.pair(inst(t[0]), inst(t[1]))
            ok = True
            for p, q, h in prem:
                a, b = inst(p), inst(q)
                v = model.op(a, b)
                if v == UNK:
                    ok = False
                    break
                cand = v if rng.random() < 0.7 else T.pair(a, b)
                if isinstance(h, int):
                    if h in env and env[h] != cand:
                        ok = False
                        break
                    env[h] = cand
                elif inst(h) != cand:
                    ok = False
                    break
            if not ok:
                continue
            a, b = inst(head[0]), inst(head[1])
            c = model.cfire(a, b)
            if c >= 0:
                fire.append((a, b))
    pool = set(base)
    for a, b in fire:
        T.subtrees(a, pool)
        T.subtrees(b, pool)
    pool = sorted(pool, key=lambda i: (T.size(i), i))[:SETTINGS["b_pool_cap"]]
    return pool, len(fire)


def test_law(model: Model, law, pool, rng):
    """('reject', env, value) at the first definite failure; else ('pass', tested, unknown)."""
    x, t = law
    n = clausedsl6.nvars(law)
    tested = unk = 0
    envs = itertools.chain((list(c) for c in itertools.product(range(SETTINGS["b_atoms"]), repeat=n)),
                           (None for _ in range(SETTINGS["b_random"])))
    for env in envs:
        if env is None:
            env = []
            for _ in range(n):
                env.append(rng.choice(env) if env and rng.random() < 0.15 else rng.choice(pool))
        v = model.ev(t, env)
        tested += 1
        if v == UNK:
            unk += 1
            continue
        if v != env[x]:
            return {"verdict": "reject", "tested": tested, "unknown": unk,
                    "env": [model.T.show(e) for e in env], "value": model.T.show(v)}
    return {"verdict": "pass" if unk < tested else "unknown", "tested": tested, "unknown": unk}


def stage_b(universe, cpu_cap):
    U, P = load(universe)
    d = udir(universe)
    arecs = {r["pid"]: r for r in read_jsonl(d / "stageA.jsonl")}
    out = d / "stageB.jsonl"
    done = {r["pid"] for r in read_jsonl(out)}
    t0 = time.process_time()
    n = 0
    for p in P:
        a = arecs.get(p["pid"])
        if a is None or p["pid"] in done:
            continue
        surv = a["pass"] + a["unk"]
        if not surv:
            continue
        if time.process_time() - t0 > cpu_cap:
            print("cpu cap reached; resume later")
            break
        if not on_ac():
            print("on battery: stopping")
            break
        c0 = time.process_time()
        T = Trees()
        model = Model(T, Prog(p["text"]), deadline=c0 + SETTINGS["b_prog_cpu_s"])
        rng = random.Random(f"pool:{p['pid']}")
        pool, nfire = build_pool(model, rng)
        res = []

        def prio(j):
            c = U["columns"][U["olaws"][j]["col"]]
            st = {x["status"] for x in c["alps"]}
            home = U["olaws"][j]["lkey"] in p["home_lkeys"]
            return (0 if home else 1 if (c["hunt"] or c["open_all"]) else 2 if "TRIVIAL" in st else 3, j)
        surv = sorted(surv, key=prio)
        for n_j, j in enumerate(surv):
            o = U["olaws"][j]
            if n_j >= SETTINGS["b_max_pairs_per_prog"]:
                res.append({"verdict": "untested", "tested": 0, "unknown": 0, "ol": j,
                            "home": o["lkey"] in p["home_lkeys"]})
                continue
            r = test_law(model, parse_law(o["law"]), pool, random.Random(f"{p['pid']}:{j}"))
            r["ol"] = j
            r["home"] = o["lkey"] in p["home_lkeys"]
            res.append(r)
        append_jsonl(out, {"pid": p["pid"], "pool": len(pool), "firing_instances": nfire, "results": res,
                           "stats": model.stats, "alarms": model.alarms, "cpu": round(time.process_time() - c0, 3)})
        n += 1
    cpu = time.process_time() - t0
    ledger(universe, "B", cpu, n)
    print(f"stage B: {n} programs this call, cpu {cpu:.1f} s")


# ---------------------------------------------------------------------------------------------------------- stage C
def _worker(conn):
    """One worker process: ('check', law, program, max_branches) -> clause6.check_law;
    ('cv', law, program, trials, seed) -> p8.clausever.run.  Replies (result, info, cpu seconds)."""
    from protected.phase5.terms5 import parse_law as _pl
    from protected.phase6 import clause6 as _c6
    from p8 import clausever as _cv
    from p8.serendip10 import parse_clauses as _pc
    while True:
        msg = conn.recv()
        if msg is None:
            return
        c0 = time.process_time()
        try:
            if msg[0] == "check":
                _, law_text, prog_text, mb = msg
                ok, info = _c6.check_law(_pl(law_text), _pc(prog_text), max_branches=mb)
                out = (ok, str(info)[:200])
            else:
                _, law_text, prog_text, trials, seed = msg
                rep = _cv.run(law_text, prog_text, trials, seed)
                out = (rep["verdict"], rep)
        except Exception as e:                       # a crash is recorded, never read as acceptance
            out = (None, f"error {e!r}"[:200])
        conn.send(out + (round(time.process_time() - c0, 3),))


class Checker:
    def __init__(self, timeout):
        self.timeout, self.p, self.conn = timeout, None, None

    def _start(self):
        ctx = mp.get_context("spawn")
        self.conn, child = ctx.Pipe()
        self.p = ctx.Process(target=_worker, args=(child,), daemon=True)
        self.p.start()

    def _ask(self, msg):
        if self.p is None or not self.p.is_alive():
            self._start()
        self.conn.send(msg)
        if self.conn.poll(self.timeout):
            return self.conn.recv()
        self.p.terminate()
        self.p.join(10)
        self.p = None
        return (None, "timeout", float(self.timeout))

    def check(self, law_text, prog_text, mb):
        return self._ask(("check", law_text, prog_text, mb))

    def cv(self, law_text, prog_text, trials, seed):
        return self._ask(("cv", law_text, prog_text, trials, seed))

    def close(self):
        if self.p is not None and self.p.is_alive():
            self.conn.send(None)
            self.p.join(10)
            if self.p.is_alive():
                self.p.terminate()


def c_queue(U, P, d):
    """[(pid, ol, kind)] in priority order:
      0 survivor on a column with an open entry (hunt H/E or open_all O)   1 survivor on a TRIVIAL column (alarm test)
      2 other survivors                                                    3 a fixed sample of home pairs
      4 'cross': B-rejected pairs (definite counterexample on disk; TRIVIAL columns first), capped
      5 'trivial-sample': A-rejected pairs on TRIVIAL columns (counterexample = the generic assignment), capped."""
    progs = {p["pid"]: p for p in P}
    surv, home, cross = [], [], []

    def status(col):
        return {a["status"] for a in U["columns"][col]["alps"]}
    for rec in read_jsonl(d / "stageB.jsonl"):
        for r in rec["results"]:
            o = U["olaws"][r["ol"]]
            c = U["columns"][o["col"]]
            item = (rec["pid"], r["ol"])
            if r["verdict"] == "reject":
                cross.append((0 if "TRIVIAL" in status(o["col"]) else 1, item))
            elif r["home"]:
                home.append(item)
            elif r["verdict"] != "untested":
                pr = 0 if (c["hunt"] or c["open_all"]) else (1 if "TRIVIAL" in status(o["col"]) else 2)
                surv.append((pr, 0 if r["verdict"] == "pass" else 1, item))
    # instances of a home law hold by logic: no checker call needed; a fixed sample cross-validates check_law
    inst_list = instance_pairs(U, P)
    inst = {(pid, ol) for pid, ol, _ in inst_list}
    inst_s = sorted(random.Random("instance-sample").sample(sorted(inst), min(len(inst), SETTINGS["c_home_sample"])))
    per, kept = {}, []
    for pr, vr, (pid, ol) in sorted(surv):
        if (pid, ol) in inst:
            continue
        per[pid] = per.get(pid, 0) + 1
        if per[pid] <= SETTINGS["c_max_survivors_per_prog"]:
            kept.append((pr, (pid, ol)))
    surv = kept
    rng = random.Random("home-sample")
    home = sorted(home)
    home_s = sorted(rng.sample(home, min(len(home), SETTINGS["c_home_sample"])))
    cross = [it for _, it in sorted(cross, key=lambda z: (z[0], random.Random(str(z[1])).random()))]
    cross = cross[:SETTINGS["c_cross_cap"]]
    triv_cols = [o["ol"] for o in U["olaws"] if "TRIVIAL" in status(o["col"])]
    arecs = {r["pid"]: set(r["pass"]) | set(r["unk"]) for r in read_jsonl(d / "stageA.jsonl")}
    rng = random.Random("trivial-sample")
    tsamp, pids = [], sorted(arecs)
    if triv_cols and pids:
        tries = 0
        while len(tsamp) < SETTINGS["c_trivial_sample"] and tries < 50 * SETTINGS["c_trivial_sample"]:
            tries += 1
            pid, ol = rng.choice(pids), rng.choice(triv_cols)
            if ol not in arecs[pid] and (pid, ol) not in tsamp:
                tsamp.append((pid, ol))
    q = [(pid, ol, "survivor") for _, (pid, ol) in sorted(surv)]
    q += [(pid, ol, "home-sample") for pid, ol in home_s]
    q += [(pid, ol, "instance-sample") for pid, ol in inst_s]
    q += [(pid, ol, "cross") for pid, ol in cross]
    q += [(pid, ol, "trivial-sample") for pid, ol in tsamp]
    # 14:20: one representative instance pair per open class without a program of its own (direct checker evidence
    # next to the logical argument)
    owned = {k for p in P for k in p["home_keys"]}
    reps = {}
    for pid, ol, _ in sorted(inst_list):
        c = U["columns"][U["olaws"][ol]["col"]]
        if (c["hunt"] or c["open_all"]) and c["key"] not in owned and c["key"] not in progs[pid]["home_keys"]:
            reps.setdefault(c["key"], (pid, ol))
    q += [(pid, ol, "instance-rep") for pid, ol in sorted(reps.values())]
    return q, progs


def stage_c(universe, cpu_cap):
    U, P = load(universe)
    d = udir(universe)
    out = d / "stageC.jsonl"
    done = {(r["pid"], r["ol"]) for r in read_jsonl(out)}
    queue, progs = c_queue(U, P, d)
    ck = Checker(SETTINGS["c_timeout_s"])
    t0 = time.process_time()
    wcpu, n = 0.0, 0
    try:
        for pid, ol, kind in queue:
            if (pid, ol) in done:
                continue
            if time.process_time() - t0 + wcpu > cpu_cap:
                print("cpu cap reached; resume later")
                break
            if not on_ac():
                print("on battery: stopping")
                break
            o = U["olaws"][ol]
            ok, info, secs = ck.check(o["law"], progs[pid]["text"], SETTINGS["c_max_branches"])
            wcpu += secs
            append_jsonl(out, {"pid": pid, "ol": ol, "kind": kind, "law": o["law"], "accepted": ok, "info": info,
                               "secs": secs, "time": now()})
            n += 1
    finally:
        ck.close()
    ledger(universe, "C", time.process_time() - t0, n, wcpu)
    print(f"stage C: {n} pairs this call, worker cpu {wcpu:.1f} s")


# ---------------------------------------------------------------------------------------------------------- stage D
def stage_d(universe, cpu_cap):
    """clausever (independent code) on every pair check_law accepted outside the home law; open-entry columns first.
    Runs in the worker with a wall-clock timeout; a timeout is recorded as TIMEOUT, never as a pass."""
    U, P = load(universe)
    d = udir(universe)
    progs = {p["pid"]: p for p in P}
    out = d / "stageD.jsonl"
    done = {(r["pid"], r["ol"]) for r in read_jsonl(out)}
    todo = []
    for r in read_jsonl(d / "stageC.jsonl"):
        if r["accepted"] is not True or r["kind"] == "home-sample" or (r["pid"], r["ol"]) in done:
            continue
        c = U["columns"][U["olaws"][r["ol"]]["col"]]
        todo.append(((0 if r["kind"] == "instance-rep" else 1) + (0 if (c["hunt"] or c["open_all"]) else 2), r))
    todo = [r for _, r in sorted(todo, key=lambda z: z[0])]
    ck = Checker(SETTINGS["d_timeout_s"])
    t0 = time.process_time()
    wcpu, n = 0.0, 0
    try:
        for r in todo:
            if time.process_time() - t0 + wcpu > cpu_cap:
                print("cpu cap reached; resume later")
                break
            if not on_ac():
                print("on battery: stopping")
                break
            verdict, rep, secs = ck.cv(r["law"], progs[r["pid"]]["text"], SETTINGS["d_trials"], SETTINGS["d_seed"])
            wcpu += secs
            append_jsonl(out, {"pid": r["pid"], "ol": r["ol"], "kind": r["kind"], "law": r["law"],
                               "verdict": verdict if verdict is not None else ("TIMEOUT" if rep == "timeout"
                                                                               else "ERROR"),
                               "report": rep, "secs": secs, "time": now()})
            n += 1
    finally:
        ck.close()
    ledger(universe, "D", time.process_time() - t0, n, wcpu)
    print(f"stage D: {n} pairs this call, worker cpu {wcpu:.1f} s")


# ---------------------------------------------------------------------------------------------------------- selftest
def selftest(n_progs=60, n_assign=25):
    """Development material only (archive programs of non-target laws, assignments of small trees): agreement of
    this evaluator with clausever.Model (independent) and clause6.Concrete (subtree-restricted) on every product."""
    from p8 import clausever
    from protected.phase6 import clause6
    P = build_programs("dev")
    rng = random.Random(0)
    sample = P[:n_progs]
    tally = {"ops": 0, "agree_cv": 0, "disagree_cv": 0, "unknown_mine": 0, "unknown_cv": 0, "agree_conc": 0,
             "disagree_conc": 0, "conc_error": 0, "home_reject": 0}
    bad = []
    for p in sample:
        T = Trees()
        prog = Prog(p["text"])
        M = Model(T, prog)
        cv = clausever.Model(clausever.parse_program(p["text"]))
        conc = clause6.Concrete(parse_clauses(p["text"]))
        law = parse_law(p["origins"][0]["law"])
        pool, _ = build_pool(M, random.Random(p["pid"]))
        for _ in range(n_assign):
            n = clausedsl6.nvars(law)
            env = [rng.choice(pool) for _ in range(n)]
            prods = []

            def walk(u):
                if isinstance(u, int):
                    return env[u]
                a, b = walk(u[0]), walk(u[1])
                if a == UNK or b == UNK:
                    return UNK
                prods.append((a, b))
                return M.op(a, b)
            v = walk(law[1])
            if v != UNK and v != env[0]:
                tally["home_reject"] += 1
                bad.append({"pid": p["pid"], "kind": "home law fails", "env": [T.show(e) for e in env]})
            for a, b in prods:
                tally["ops"] += 1
                mine = M.op(a, b)
                na, nb = T.to_nested(a), T.to_nested(b)
                try:
                    theirs = cv.op(na, nb)
                except clausever.Unknown:
                    theirs = None
                    tally["unknown_cv"] += 1
                if mine == UNK:
                    tally["unknown_mine"] += 1
                elif theirs is not None:
                    if T.to_nested(mine) == theirs:
                        tally["agree_cv"] += 1
                    else:
                        tally["disagree_cv"] += 1
                        bad.append({"pid": p["pid"], "kind": "clausever disagrees", "a": T.show(a), "b": T.show(b),
                                    "mine": T.show(mine), "clausever": str(theirs)})
                if mine != UNK and T.size(a) + T.size(b) <= 9:   # Concrete enumerates witnesses: small inputs only
                    try:
                        c = conc.op(na, nb)
                        if T.to_nested(mine) == c:
                            tally["agree_conc"] += 1
                        else:
                            tally["disagree_conc"] += 1
                    except (ValueError, RecursionError):
                        tally["conc_error"] += 1
    out = udir("dev") / "selftest_eval.json"
    out.write_text(json.dumps({"written": now(), "programs": len(sample), "assignments_per_program": n_assign,
                               "tally": tally, "problems": bad[:50]}, indent=1), encoding="utf-8")
    print(json.dumps(tally))
    return tally


# ---------------------------------------------------------------------------------------------------------- instances
def _template(t):
    """law term (variables ints >= 0) -> pattern template (variable i -> -(i+1))"""
    return -(t + 1) if isinstance(t, int) else (_template(t[0]), _template(t[1]))


def _first_path(t, v, path=()):
    if isinstance(t, int):
        return path if t == v else None
    return _first_path(t[0], v, path + (0,)) or _first_path(t[1], v, path + (1,))


def instance_pairs(U, P):
    """[(pid, ol, home law)] with the oriented law ol a substitution instance of a home law H of pid (H: x = t, the
    instance sigma(x) = sigma(t) with sigma(x) a variable, renamed to x), ol not itself a home law of pid.  Logic,
    not a check: M_P |= H implies M_P |= sigma(H) for every substitution sigma.  Vectorised: t is matched as a
    pattern against every DAG node (vmatch), and x's binding must be atom 0 (the instance's left side)."""
    D = Dag(U)
    out, seen = [], set()
    for p in P:
        for o in p["origins"]:
            L = parse_law(o["law"])
            H = L if o["orientation"] == "law" else dual(L)
            t = H[1]
            path0 = _first_path(t, H[0])
            if isinstance(t, int) or path0 is None:
                continue
            for k in vmatch(_template(t), D.Ln, D.Rn, D.ISP, D.pairs).tolist():
                js = D.root_of.get(k)
                if not js:
                    continue
                node = k
                for step in path0:
                    node = D.T.L[node] if step == 0 else D.T.R[node]
                if node != 0:
                    continue
                for j in js:
                    if U["olaws"][j]["lkey"] in p["home_lkeys"] or (p["pid"], j) in seen:
                        continue
                    seen.add((p["pid"], j))
                    out.append((p["pid"], j, show_law(H)))
    return out


# ---------------------------------------------------------------------------------------------------------- report
def cmd_report(universe):
    U, P = load(universe)
    d = udir(universe)
    progs = {p["pid"]: p for p in P}
    A = read_jsonl(d / "stageA.jsonl")
    B = read_jsonl(d / "stageB.jsonl")
    C = read_jsonl(d / "stageC.jsonl")
    Dd = read_jsonl(d / "stageD.jsonl")
    nol = len(U["olaws"])
    rep = {"written": now(), "universe": universe, "columns": len(U["columns"]), "oriented_laws": nol,
           "programs": len(P), "programs_stageA": len(A), "pairs_stageA": len(A) * nol}
    rep["A_pass"] = sum(len(r["pass"]) for r in A)
    rep["A_unknown"] = sum(len(r["unk"]) for r in A)
    lk2ol = {}
    for o in U["olaws"]:
        lk2ol.setdefault(o["lkey"], []).append(o["ol"])
    rep["A_home_in_universe"] = 0
    rep["A_home_missing"] = []
    for r in A:
        exp = sorted({j for lk in progs[r["pid"]]["home_lkeys"] for j in lk2ol.get(lk, [])})
        rep["A_home_in_universe"] += len(exp)
        miss = [j for j in exp if j not in r["home_found"]]
        if miss:
            rep["A_home_missing"].append({"pid": r["pid"], "missing": miss})
    rep["A_alarms"] = [dict(pid=r["pid"], **a) for r in A for a in r["alarms"]]
    rep["A_cpu_s"] = round(sum(r["cpu"] for r in A), 1)
    res = [(rec["pid"], r) for rec in B for r in rec["results"]]
    rep["B_pairs"] = len(res)
    rep["B_verdicts"] = {}
    for _, r in res:
        rep["B_verdicts"][r["verdict"]] = rep["B_verdicts"].get(r["verdict"], 0) + 1
    rep["B_home_rejected"] = [{"pid": pid, "ol": r["ol"], "env": r.get("env"), "value": r.get("value")}
                              for pid, r in res if r["home"] and r["verdict"] == "reject"]
    rep["B_cpu_s"] = round(sum(rec["cpu"] for rec in B), 1)
    rep["C_pairs"] = len(C)
    by = {}
    for r in C:
        k = f"{r['kind']}:{r['accepted']}"
        by[k] = by.get(k, 0) + 1
    rep["C_by_kind"] = by
    rep["C_worker_cpu_s"] = round(sum(r["secs"] for r in C), 1)
    alarms = []
    for r in C:
        o = U["olaws"][r["ol"]]
        c = U["columns"][o["col"]]
        st = sorted({a["status"] for a in c["alps"]})
        if r["accepted"] is True and "TRIVIAL" in st:
            alarms.append({"type": "accepted TRIVIAL law", **r, "alps_status": st})
        if r["accepted"] is True and r["kind"] == "cross":
            alarms.append({"type": "checker accepts a pair with a definite counterexample", **r})
        if r["kind"] == "home-sample" and r["accepted"] is not True:
            alarms.append({"type": "home pair not re-accepted", **r})
    for pid, r in res:
        if r["home"] and r["verdict"] == "reject":
            alarms.append({"type": "home law refuted by the exact evaluator", "pid": pid, "ol": r["ol"],
                           "env": r.get("env"), "value": r.get("value")})
    for z in rep["A_home_missing"]:
        alarms.append({"type": "home law rejected at sigma0 (stage A)", **z})
    for rec in A + B:
        for a in rec.get("alarms", []):
            alarms.append({"type": a["kind"], "pid": rec["pid"], **a})
    for r in Dd:
        if r["verdict"] == "FAIL":
            alarms.append({"type": "clausever FAIL on a checker-accepted pair", "pid": r["pid"], "ol": r["ol"],
                           "law": r["law"], "first_bad": {k: v.get("first_bad") for k, v in r["report"].items()
                                                          if isinstance(v, dict) and "first_bad" in v}})
    # instance closure: logic from the home certificate; an instance refuted by A or B is an alarm
    inst = instance_pairs(U, P)
    a_surv = {r["pid"]: set(r["pass"]) | set(r["unk"]) for r in A}
    b_ver = {(pid, r["ol"]): r["verdict"] for pid, r in res}
    rep["instance_pairs"] = len(inst)
    for pid, ol, H in inst:
        if pid in a_surv and ol not in a_surv[pid]:
            alarms.append({"type": "instance of a certified home law refuted at sigma0", "pid": pid, "ol": ol,
                           "home": H, "law": U["olaws"][ol]["law"]})
        elif b_ver.get((pid, ol)) == "reject":
            alarms.append({"type": "instance of a certified home law refuted in stage B", "pid": pid, "ol": ol,
                           "home": H, "law": U["olaws"][ol]["law"]})
    rep["alarms"] = alarms
    dver = {(r["pid"], r["ol"]): r["verdict"] for r in Dd}
    # incidence: home pairs as recorded by their source files, check_law acceptances, instances of home laws
    inc = {}
    for rec in B:
        for r in rec["results"]:
            if r["home"] and r["verdict"] != "reject":
                inc[(rec["pid"], r["ol"])] = {"pid": rec["pid"], "ol": r["ol"], "how": ["home (source file)"]}
    ck = {(r["pid"], r["ol"]): r for r in C}
    for (pid, ol), r in sorted(ck.items()):
        if r["accepted"] is True and U["olaws"][ol]["lkey"] not in progs[pid]["home_lkeys"]:
            inc.setdefault((pid, ol), {"pid": pid, "ol": ol, "how": []})["how"].append("check_law")
            inc[(pid, ol)]["clausever"] = dver.get((pid, ol))
    for pid, ol, H in inst:
        e = inc.setdefault((pid, ol), {"pid": pid, "ol": ol, "how": []})
        e["how"].append("instance of " + H)
    inc = [inc[k] for k in sorted(inc)]
    rep["incidence_pairs"] = len(inc)
    rep["incidence_by_how"] = {}
    for e in inc:
        k = "+".join(sorted(h.split(" of ")[0] for h in e["how"]))
        rep["incidence_by_how"][k] = rep["incidence_by_how"].get(k, 0) + 1
    hard_ids = set()
    if universe == "main":
        hard_ids = set(json.loads((LAB / SRC["hard_all"]).read_text(encoding="utf-8"))["laws"])
    owned = {k for p in P for k in p["home_keys"]}
    level3 = []
    for e in inc:
        p = progs[e["pid"]]
        o = U["olaws"][e["ol"]]
        c = U["columns"][o["col"]]
        if c["key"] in p["home_keys"]:
            continue
        cr = ck.get((e["pid"], e["ol"]))
        level3.append({"pid": e["pid"], "program": p["text"], "program_homes": [x["id"] for x in p["origins"]],
                       "program_home_laws": sorted({x["law"] for x in p["origins"]}),
                       "program_by": sorted({x["by"] for x in p["origins"]}), "law_satisfied": o["law"],
                       "orientation": o["orient"], "col": o["col"], "class_key": c["key"], "how": e["how"],
                       "check_law": None if cr is None else cr["accepted"], "check_info": None if cr is None
                       else cr["info"], "clausever": e.get("clausever"),
                       "hunt_ids": [h["id"] for h in c["hunt"]], "open_all_ids": [h["id"] for h in c["open_all"]],
                       "alps_status": sorted({a["status"] for a in c["alps"]}),
                       "other": [x["id"] for x in c["other"]],
                       "class_has_own_program": c["key"] in owned,
                       "in_hard_all": any(h["id"] in hard_ids for h in c["hunt"])})
    # leads: bounded evidence only (no assignment refutes the law; check_law does not certify it); open-entry classes
    acc_pairs = {(e["pid"], e["ol"]) for e in inc}
    leads = []
    for pid, r in res:
        if r["home"] or r["verdict"] in ("reject", "untested") or (pid, r["ol"]) in acc_pairs:
            continue
        o = U["olaws"][r["ol"]]
        c = U["columns"][o["col"]]
        if not (c["hunt"] or c["open_all"]) or c["key"] in progs[pid]["home_keys"]:
            continue
        cr = ck.get((pid, r["ol"]))
        leads.append({"pid": pid, "program": progs[pid]["text"], "program_homes": [x["id"] for x in
                                                                                   progs[pid]["origins"]],
                      "program_by": sorted({x["by"] for x in progs[pid]["origins"]}), "law": o["law"],
                      "orientation": o["orient"], "hunt_ids": [h["id"] for h in c["hunt"]],
                      "open_all_ids": [h["id"] for h in c["open_all"]],
                      "alps_status": sorted({a["status"] for a in c["alps"]}),
                      "B_tested": r["tested"], "B_unknown": r["unknown"],
                      "check_law": None if cr is None else cr["accepted"],
                      "check_info": None if cr is None else cr["info"],
                      "class_has_own_program": c["key"] in owned})
    rep["leads_open_uncertified"] = len(leads)
    rep["leads_open_classes"] = len({(tuple(z["hunt_ids"]), tuple(z["open_all_ids"])) for z in leads})
    (d / "leads.json").write_text(json.dumps({"written": now(), "label": "bounded evidence, not acceptance",
                                              "rows": leads}, indent=1), encoding="utf-8")
    rep["level3_all"] = len(level3)
    rep["level3_open"] = sum(1 for z in level3 if z["hunt_ids"] or z["open_all_ids"])
    rep["level3_open_classes"] = len({z["class_key"] for z in level3 if z["hunt_ids"] or z["open_all_ids"]})
    rep["level3_open_classes_without_own_program"] = len({z["class_key"] for z in level3 if
                                                           (z["hunt_ids"] or z["open_all_ids"]) and
                                                           not z["class_has_own_program"]})
    (d / "incidence.json").write_text(json.dumps({"written": now(), "pairs": inc}), encoding="utf-8")
    (d / "level3.json").write_text(json.dumps({"written": now(), "rows": level3}, indent=1), encoding="utf-8")
    (d / "alarms.json").write_text(json.dumps({"written": now(), "alarms": alarms}, indent=1), encoding="utf-8")
    (d / "summary.json").write_text(json.dumps(rep, indent=1), encoding="utf-8")
    print(json.dumps({k: v for k, v in rep.items() if k not in ("alarms", "A_alarms")}, indent=1))
    print("alarms:", len(alarms))


def cmd_tables(universe):
    """Markdown tables for the report, computed only from the stored files of `report`."""
    d = udir(universe)
    S_ = json.loads((d / "summary.json").read_text(encoding="utf-8"))
    L3 = json.loads((d / "level3.json").read_text(encoding="utf-8"))["rows"]
    AL = json.loads((d / "alarms.json").read_text(encoding="utf-8"))["alarms"]
    LE = json.loads((d / "leads.json").read_text(encoding="utf-8"))["rows"]
    print(f"### {universe}: funnel (summary.json written {S_['written']})\n")
    print("| quantity | value |\n|---|---|")
    for k in ("columns", "oriented_laws", "programs", "programs_stageA", "pairs_stageA", "A_pass", "A_unknown",
              "A_home_in_universe", "A_cpu_s", "B_pairs", "B_verdicts", "B_cpu_s", "C_pairs", "C_by_kind",
              "C_worker_cpu_s", "instance_pairs", "incidence_pairs", "incidence_by_how", "level3_all", "level3_open",
              "level3_open_classes", "level3_open_classes_without_own_program", "leads_open_uncertified",
              "leads_open_classes"):
        if k in S_:
            v = S_[k]
            print(f"| {k} | {json.dumps(v) if isinstance(v, (dict, list)) else v} |")
    print(f"| alarms | {len(AL)} |")
    kinds = {}
    for a in AL:
        kinds[a["type"]] = kinds.get(a["type"], 0) + 1
    if kinds:
        print("\n| alarm type | count |\n|---|---|")
        for k, v in sorted(kinds.items()):
            print(f"| {k} | {v} |")
    op = [z for z in L3 if z["hunt_ids"] or z["open_all_ids"]]
    if op:
        print("\n### Level-3 incidences on open entries (checker-accepted or instance of a checker-accepted home)\n")
        print("| program | made for | by | satisfies | orient | open ids | ALPS status | how | own program | "
              "clausever |\n|---|---|---|---|---|---|---|---|---|---|")
        for z in sorted(op, key=lambda z: (z["hunt_ids"] + z["open_all_ids"], z["pid"])):
            how = "+".join(sorted(h.split(" of ")[0] for h in z["how"]))
            print(f"| {z['pid']} | {','.join(z['program_homes'])} | {','.join(z['program_by'])} | "
                  f"`{z['law_satisfied']}` | {z['orientation']} | {','.join(z['hunt_ids'] + z['open_all_ids'])} | "
                  f"{','.join(z['alps_status'])} | {how} | {z['class_has_own_program']} | {z['clausever']} |")
    if LE:
        print("\n### Uncertified leads on open entries (bounded evidence only)\n")
        print("| program | made for | satisfies (no counterexample) | open ids | B tested/unknown | check_law |"
              "\n|---|---|---|---|---|---|")
        for z in sorted(LE, key=lambda z: (z["hunt_ids"] + z["open_all_ids"], z["pid"]))[:60]:
            print(f"| {z['pid']} | {','.join(z['program_homes'])} | `{z['law']}` | "
                  f"{','.join(z['hunt_ids'] + z['open_all_ids'])} | {z['B_tested']}/{z['B_unknown']} | "
                  f"{z['check_law']}: {(z['check_info'] or '')[:40]} |")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "selftest", "run", "report", "tables"])
    ap.add_argument("--universe", default="main", choices=["main", "dev"])
    ap.add_argument("--stage", choices=["A", "B", "C", "D"])
    ap.add_argument("--cpu-cap", type=float, default=300.0)
    a = ap.parse_args(argv)
    if a.cmd == "build":
        cmd_build(a.universe)
    elif a.cmd == "selftest":
        selftest()
    elif a.cmd == "report":
        cmd_report(a.universe)
    elif a.cmd == "tables":
        cmd_tables(a.universe)
    else:
        {"A": stage_a, "B": stage_b, "C": stage_c, "D": stage_d}[a.stage](a.universe, a.cpu_cap)
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
