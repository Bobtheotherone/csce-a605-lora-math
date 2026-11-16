"""p8.clause_ind: an independent exact checker for clause models on free trees (single- and multi-clause programs).

Written from the semantics, not from protected/phase6/clause6.py (only the Clause container is shared).

SEMANTICS.  Carrier: finite trees over countably many atoms with a free pairing <a, b>.  A program is a list of
clauses  S(p1,q1,h1) & ... & S(pm,qm,hm) => C(pL,pR,pO).  C is the LEAST relation closed under the clauses, where
S(a,b,o) :<=> o = <a,b> (Raw) or C(a,b,o).  Operation: a.b = o if C(a,b,o) (unique by F below), else <a,b>.
rk of a true ground S-atom: 0 if it is Raw, else the first stage n >= 1 of the least-fixed-point iteration at which
C(a,b,o) appears; a C-atom of stage n has a clause instance whose premises are all true S-atoms of rk < n.

CALCULUS.  A NODE is a set of constraints over tree-valued variables, all implicitly existentially quantified:
  P  pending S-atoms (true, not yet analysed)      K  S-atoms known true (kept for firing)
  Cs sites (a,b) with C(a,b,_) true                N  sites (a,b) with 'no clause fires on (a,b)'
  D  disequalities s != t                          equalities are solved at once (mgu) and applied to everything.
A node is REFUTED (shown unsatisfiable) by the rules below.  Soundness argument of every rule:
 (U)  an equality whose unification fails (occurs check; there are no constants) has no solution in finite trees.
 (D)  s != t with s, t syntactically equal is false.
 (NC) N-site syntactically equal to a Cs-site: 'no clause fires' contradicts 'C(a,b,_) holds'.
 (NF) N-site (a,b) on which a clause PROVABLY fires: its head inputs match (a,b) by theta and every premise theta is
      syntactically Raw or syntactically one of the node's true S-atoms (K or P); then C(a,b,_) holds under every
      assignment satisfying the node, contradicting the N-atom.
 (SPLIT) on the first pending atom S(p,q,h): children = Raw (add h = <p,q>, drop the atom) and, for every clause
      (fresh copy), inversion (unify (p,q,h) with its head, drop the atom, add its premises to P; at atom depth 0
      the new premises are dropped, which only weakens the child).  Exhaustive by the definition of S and of the
      least fixed point.  If the atom is already syntactically Raw only the Raw child is needed (it is satisfied
      by every assignment satisfying the node).  A node all of whose children are refuted is refuted.
 (IND) WELL-FOUNDED INDUCTION / back-link: a node N is refuted if some proper ANCESTOR A (an internal node of the
      same refutation tree) embeds in it: a substitution rho with rho(P_A) contained in P_N injectively, rho(K_A) in
      K_N u P_N, rho(Cs_A) in Cs_N, rho(N_A) in N_N, rho(D_A) in D_N.
      Soundness: measure m(node, alpha) = multiset of rk of the node's pending atoms under a satisfying assignment
      alpha.  (i) SPLIT strictly decreases it for a suitable child: if the atom is Raw under alpha take the Raw
      child (one element removed); otherwise take the clause instance realising the atom's stage n, whose premises
      have rk < n.  (ii) if alpha satisfies N then alpha o rho satisfies A with m(A, alpha o rho) <= m(N, alpha)
      (a sub-multiset).  Take, over all nodes of a finished refutation tree and all satisfying assignments, a pair
      of least measure (multiset order on naturals is well-founded): a contradiction leaf has no satisfying
      assignment; an internal node has a satisfied child of smaller measure; a back-link leaf gives its internal
      ancestor a satisfying assignment of no larger measure, hence a child of strictly smaller measure.  So no
      node is satisfiable.  Running out of budget or depth never refutes.
FUNCTIONALITY F: for every unordered pair of clauses (a clause with a copy of itself included) whose head inputs
      unify, the node {premises of both, o1 != o2} is refuted (the refutation never uses F).  Then C(a,b,o1) and
      C(a,b,o2) imply o1 = o2, since each is derived by some clause instance with true premises.
LAW x = T: symbolic evaluation of T in post-order.  At a node with inputs (A, B):
      - same site as an earlier N-site: value <A,B>; same site as an earlier Cs-site: its output (by F);
      - a clause provably fires (as in NF, premises among the branch's true S-atoms): value = its output (by F);
      - otherwise an exhaustive split: 'no clause fires' (value <A,B>, N-atom added) or, for every clause whose
        head inputs unify with (A,B), 'this clause fires with some instance' (value = its output, premises join
        the pending atoms, the site joins Cs).  After a split the branch is closed if (FN) two Cs-atoms on the
        same site have non-unifiable outputs (F makes them equal; unifiable outputs are unified), (NC), (NF), or
        the branch's constraints are refuted by the node calculus (first on the pending atoms alone, then with
        K, Cs and N).  A subset of a branch's constraints being unsatisfiable closes the branch.
      At the root every open branch must provably give the value x.
NOT IMPLEMENTED: using the LAW ITSELF at smaller arguments as an induction hypothesis (only ancestor goals are
used), and deriving negative facts from N-atoms beyond (NC)/(NF).  Both only cost completeness.
"""
from __future__ import annotations

import time

from protected.phase5.rewrite5 import unify, subst, match
from protected.phase6.clause6 import Clause

OFF = 1_000_000
OFF2 = 2_000_000
FRESH0 = 10_000_000


class Budget(Exception):
    pass


class _Ctx:
    def __init__(self, clauses, node_budget, time_limit, depth):
        self.clauses = clauses
        self.fresh = FRESH0
        self.node_budget = node_budget
        self.nodes = node_budget
        self.deadline = time.time() + time_limit
        self.depth = depth
        self.stats = {"refute_nodes": 0, "backlinks": 0, "nc": 0, "nf": 0, "fn": 0, "closed_pure": 0,
                      "closed_full": 0, "branches": 0}

    def copy_of(self, c):
        k = self.fresh
        self.fresh += 1000
        return Clause([tuple(_ren(u, k) for u in a) for a in c.prem], tuple(_ren(u, k) for u in c.head))


def _vars(t, acc):
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def _ren(t, k):
    if isinstance(t, int):
        return k + (t - OFF) if OFF <= t < OFF2 else t
    return (_ren(t[0], k), _ren(t[1], k))


def _has_cv(t):
    if isinstance(t, int):
        return OFF <= t < OFF2
    return _has_cv(t[0]) or _has_cv(t[1])


def normalise(clauses):
    """Own normalisation: every clause's variables become OFF, OFF+1, ... (in order of first occurrence)."""
    out = []
    for c in clauses:
        order = []

        def walk(u):
            if isinstance(u, int):
                if u not in order:
                    order.append(u)
            else:
                walk(u[0])
                walk(u[1])
        for a in c.prem:
            for u in a:
                walk(u)
        for u in c.head:
            walk(u)
        m = {v: OFF + i for i, v in enumerate(order)}
        out.append(Clause([tuple(subst(u, m) for u in a) for a in c.prem], tuple(subst(u, m) for u in c.head)))
    return out


def _ap3(lst, mu):
    return [tuple(subst(u, mu) for u in a) for a in lst]


def fires(A, B, clauses, known):
    """Output of a clause that provably fires on (A, B) given the true S-atoms `known`, or None."""
    for c in clauses:
        th = match((c.head[0], c.head[1]), (A, B), {})
        if th is None:
            continue
        res = _prem(c.prem, 0, th, known)
        if res is not None:
            o = subst(c.head[2], res)
            if not _has_cv(o):
                return o
    return None


def _prem(prem, i, th, known):
    if i == len(prem):
        return th
    p, q, h = prem[i]
    pp, qq, hh = subst(p, th), subst(q, th), subst(h, th)
    if not _has_cv(pp) and not _has_cv(qq):                      # Raw, inputs determined
        t2 = match(h, (pp, qq), dict(th))
        if t2 is not None:
            r = _prem(prem, i + 1, t2, known)
            if r is not None:
                return r
    elif not _has_cv(hh) and not isinstance(hh, int):            # Raw, output determined
        t2 = match((p, q), hh, dict(th))
        if t2 is not None:
            r = _prem(prem, i + 1, t2, known)
            if r is not None:
                return r
    for a in known:                                              # a true S-atom of the node
        t2 = match((p, (q, h)), (a[0], (a[1], a[2])), dict(th))
        if t2 is not None:
            r = _prem(prem, i + 1, t2, known)
            if r is not None:
                return r
    return None


def _embeds(g, goal):
    PA, KA, CA, NA, DA = g
    PN, KN, CN, NN, DN = goal
    if len(PA) > len(PN):
        return False
    s3 = lambda a: (a[0], (a[1], a[2]))
    items = [("P", s3(a)) for a, _ in PA] + [("K", s3(a)) for a in KA] + [("C", a) for a in CA] \
        + [("N", a) for a in NA] + [("D", a) for a in DA]
    tg = {"P": [s3(a) for a, _ in PN], "K": [s3(a) for a in KN] + [s3(a) for a, _ in PN], "C": list(CN),
          "N": list(NN), "D": list(DN)}

    def rec(i, th, used):
        if i == len(items):
            return True
        kind, a = items[i]
        for j, b in enumerate(tg[kind]):
            if kind == "P" and j in used:
                continue
            t2 = match(a, b, dict(th))
            if t2 is not None and rec(i + 1, t2, used | {j} if kind == "P" else used):
                return True
        return False
    return rec(0, {}, frozenset())


def _refute(P, K, Cs, N, D, keep, ctx, anc=()):
    """True only if the node (P, K, Cs, N, D) is unsatisfiable.  P: list of ((p,q,h), depth)."""
    ctx.nodes -= 1
    ctx.stats["refute_nodes"] += 1
    if ctx.nodes < 0 or time.time() > ctx.deadline:
        raise Budget()
    for s, t in D:
        if s == t:
            return True                                           # (D)
    for site in N:
        if site in Cs:
            ctx.stats["nc"] += 1
            return True                                           # (NC)
    if N:
        known = list(K) + [a for a, _ in P]
        for a, b in N:
            if fires(a, b, ctx.clauses, known) is not None:
                ctx.stats["nf"] += 1
                return True                                       # (NF)
    goal = (P, K, Cs, N, D)
    for g in anc:
        if _embeds(g, goal):
            ctx.stats["backlinks"] += 1
            return True                                           # (IND)
    if not P:
        return False
    anc2 = anc + (goal,)
    (p, q, h), d = P[0]
    rest = P[1:]

    def ap(mu):
        return ([(tuple(subst(u, mu) for u in a), dd) for a, dd in rest], _ap3(K, mu),
                [(subst(a, mu), subst(b, mu)) for a, b in Cs], [(subst(a, mu), subst(b, mu)) for a, b in N],
                [(subst(a, mu), subst(b, mu)) for a, b in D])
    mu = unify(h, (p, q))
    if mu is not None:                                            # Raw child
        P2, K2, C2, N2, D2 = ap(mu)
        if not _refute(P2, K2, C2, N2, D2, keep, ctx, anc2):
            return False
        if not mu:
            return True                                           # syntactically Raw: the Raw child covers all
    for c in ctx.clauses:                                         # inversion children
        cr = ctx.copy_of(c)
        mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
        if mu is None:
            continue
        P2, K2, C2, N2, D2 = ap(mu)
        newp = [(tuple(subst(u, mu) for u in a), d - 1) for a in cr.prem] if d > 0 else []
        if keep == "iso":
            # two WEAKENINGS of this child (a subset of its constraints; the measure only shrinks): the new premises
            # alone, or the child without them.  Refuting either one refutes the child.
            if newp and _refute(newp, [], [], [], [], keep, ctx, anc2):
                continue
            if not _refute(P2, K2, C2, N2, D2, keep, ctx, anc2):
                return False
            continue
        P2 = newp + P2
        if keep:
            K2 = K2 + [(subst(p, mu), subst(q, mu), subst(h, mu))]
            C2 = C2 + [(subst(p, mu), subst(q, mu))]
        if not _refute(P2, K2, C2, N2, D2, keep, ctx, anc2):
            return False
    return True


def refute(P, K, Cs, N, D, ctx):
    """Try the pure node (pending atoms and disequalities only), then the full node.  Never raises."""
    for keep, full in (("iso", False), (False, False), (True, True)):
        if full and not (K or Cs or N):
            continue
        ctx.nodes = ctx.node_budget if keep == "iso" else ctx.node_budget // 4
        try:
            PP = [(a, ctx.depth) for a in P]
            if _refute(PP, list(K) if full else [], list(Cs) if full else [], list(N) if full else [], list(D),
                       keep, ctx):
                ctx.stats["closed_full" if full else "closed_pure"] += 1
                return True
        except Budget:
            if time.time() > ctx.deadline:
                return False
        except RecursionError:
            pass
    return False


def check_F(clauses, node_budget: int = 4000, time_limit: float = 20.0, depth: int = 2, _ctx=None):
    cl = normalise(clauses)
    ctx = _ctx or _Ctx(cl, node_budget, time_limit, depth)
    for i, c1 in enumerate(cl):
        for c2 in cl[i:]:
            a, b = ctx.copy_of(c1), ctx.copy_of(c2)
            mu = unify((a.head[0], a.head[1]), (b.head[0], b.head[1]))
            if mu is None:
                continue
            P = _ap3(list(a.prem) + list(b.prem), mu)
            D = [(subst(a.head[2], mu), subst(b.head[2], mu))]
            if not refute(P, [], [], [], D, ctx):
                return False, "functionality not proved for a clause pair"
    return True, "ok"


def check_law(law, clauses, max_branches: int = 20000, node_budget: int = 4000, time_limit: float = 20.0,
              depth: int = 2, want_stats: bool = False):
    """Certify that the law x = T holds in the clause model.  Returns (ok, info) or (ok, info, stats)."""
    x, t = law

    def done(ok, why, ctx=None):
        return (ok, why, dict(ctx.stats) if ctx else {}) if want_stats else (ok, why)
    if not isinstance(x, int) or isinstance(t, int):
        return done(False, "law must have the shape x = T")
    if any(v >= OFF for v in _vars(t, {x})):
        return done(False, "law variables must be small integers")
    cl = normalise(clauses)
    ctx = _Ctx(cl, node_budget, time_limit, depth)
    ok, msg = check_F(clauses, _ctx=ctx)
    if not ok:
        return done(False, msg, ctx)
    nodes = []

    def post(u):
        if isinstance(u, int):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)

    def get(u, env, vals):
        return env[u] if isinstance(u, int) else vals[id(u)]

    def close(env, vals, K, cs, nof, obl):
        """Apply (FN), (NC), (NF) and the node calculus.  None if the branch is closed, else the new state."""
        while True:
            mu = None
            for i in range(len(cs)):
                for j in range(i + 1, len(cs)):
                    if cs[i][:2] == cs[j][:2] and cs[i][2] != cs[j][2]:
                        mu = unify(cs[i][2], cs[j][2])
                        if mu is None:
                            ctx.stats["fn"] += 1
                            return None                           # (FN)
                        break
                if mu is not None:
                    break
            if mu is None:
                break
            env = {v: subst(u, mu) for v, u in env.items()}
            vals = {k: subst(u, mu) for k, u in vals.items()}
            K, cs, obl = _ap3(K, mu), _ap3(cs, mu), _ap3(obl, mu)
            nof = [(subst(a, mu), subst(b, mu)) for a, b in nof]
        sites = [(a, b) for a, b, _ in cs]
        for s in nof:
            if s in sites:
                ctx.stats["nc"] += 1
                return None                                       # (NC)
        known = K + obl
        for a, b in nof:
            if fires(a, b, cl, known) is not None:
                ctx.stats["nf"] += 1
                return None                                       # (NF)
        if obl and refute(obl, K, sites, nof, [], ctx):
            return None
        return env, vals, K, cs, nof, obl

    def explore(i, env, vals, K, cs, nof, obl):
        if time.time() > ctx.deadline:
            raise Budget()
        n = nodes[i]
        A, B = get(n[0], env, vals), get(n[1], env, vals)
        out = None
        for a, b, o in cs:
            if (a, b) == (A, B):
                out = o
        if i == len(nodes) - 1:                                   # root
            ctx.stats["branches"] += 1
            if ctx.stats["branches"] > max_branches:
                raise Budget()
            if out is None and (A, B) not in nof:
                out = fires(A, B, cl, K + obl)
            if out is None:
                return False, f"root does not provably fire on {A} , {B}"
            if out != env[x]:
                return False, f"root gives {out}, not x"
            return True, "ok"
        if out is None and (A, B) in nof:
            v2 = dict(vals)
            v2[id(n)] = (A, B)
            return explore(i + 1, env, v2, K, cs, nof, obl)
        if out is None:
            out = fires(A, B, cl, K + obl)
            if out is not None:
                cs = cs + [(A, B, out)]
                K = K + [(A, B, out)]
        if out is not None:
            v2 = dict(vals)
            v2[id(n)] = out
            return explore(i + 1, env, v2, K, cs, nof, obl)
        v2 = dict(vals)                                           # 'no clause fires'
        v2[id(n)] = (A, B)
        ok, why = explore(i + 1, env, v2, K + [(A, B, (A, B))], cs, nof + [(A, B)], obl)
        if not ok:
            return ok, why
        for c in cl:                                              # 'this clause fires'
            cr = ctx.copy_of(c)
            mu = unify((A, B), (cr.head[0], cr.head[1]))
            if mu is None:
                continue
            A2, B2, o2 = subst(A, mu), subst(B, mu), subst(cr.head[2], mu)
            env2 = {v: subst(u, mu) for v, u in env.items()}
            v3 = {k: subst(u, mu) for k, u in vals.items()}
            v3[id(n)] = o2
            st = close(env2, v3, _ap3(K, mu) + [(A2, B2, o2)], _ap3(cs, mu) + [(A2, B2, o2)],
                       [(subst(a, mu), subst(b, mu)) for a, b in nof], _ap3(obl, mu) + _ap3(cr.prem, mu))
            if st is None:
                continue
            env3, v4, K3, cs3, nof3, obl3 = st
            if id(n) in v4:
                pass
            ok, why = explore(i + 1, env3, v4, K3, cs3, nof3, obl3)
            if not ok:
                return ok, why
        return True, "ok"

    env0 = {v: v for v in _vars(t, {x})}
    try:
        ok, why = explore(0, env0, {}, [], [], [], [])
    except Budget:
        return done(False, "budget", ctx)
    except RecursionError:
        return done(False, "recursion", ctx)
    return done(ok, why, ctx)


# ================================================================ cross-validation CLI (takeover reviewer, 2026-11-16)
# python -m p8.clause_ind xval --out runs8/agents/checker-induction/xval2_pos.jsonl     certified rows: both checkers
# python -m p8.clause_ind mut  --out runs8/agents/checker-induction/xval2_mut.jsonl     mutants: both checkers + Model2
# python -m p8.clause_ind null --out runs8/agents/checker-induction/null2.jsonl         dev laws without a mask program
# The pairs come from p8.clause_check2.load_pairs (same bundle; it applies triv_masks' 'dual' orientation, which the
# builder's scratch driver did not).  Concrete refutation is p8.clause_check2.test_program (exact-or-silent SLD
# evaluator, exhaustive small assignments plus self-nested adversarial ones).
def _xv_load(out):
    import json
    import os
    done = set()
    if os.path.exists(out):
        for line in open(out, encoding="utf-8"):
            if line.strip():
                r = json.loads(line)
                done.add((r["law"], r["program"], r.get("kind", "")))
    return done


def _concrete(law_text, prog_text, secs=10.0):
    from p8 import clause_check2 as K
    law2 = K.parse_law2(law_text)
    nv = 1 + max(K.tvars(law2[1]) | {law2[0]})
    cl, _ = K.parse_program2(prog_text, nv)
    r = K.test_program(law2, cl, cap=12000, n_random=300, deadline=time.time() + secs)
    return {"refuted": r["refuted"], "cex": r["cex"], "timeout": r["timeout"],
            "assign": sum(r["exh"].values()) + sum(r["adv"].values()),
            "unknown": r["exh"]["unknown"] + r["adv"]["unknown"]}


def main(argv=None):
    import argparse
    import json
    import random
    import sys
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6
    from protected.phase6.clausedsl6 import parse_program, nvars, show_program
    from p8 import clause_check2 as K
    sys.setrecursionlimit(20000)
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["xval", "mut", "null"])
    ap.add_argument("--out", required=True)
    ap.add_argument("--secs", type=float, default=270.0)
    ap.add_argument("--every", type=int, default=1)
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--time-limit", type=float, default=3.0, help="clause_ind time limit per program")
    ap.add_argument("--max-laws", type=int, default=30)
    ap.add_argument("--ind-first", action="store_true", help="null: run clause_ind on every mask first")
    a = ap.parse_args(argv)
    t_end = time.time() + min(a.secs, 280.0)
    done = _xv_load(a.out)
    n = 0
    with open(a.out, "a", encoding="utf-8") as fh:
        def put(rec):
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
        if a.cmd in ("xval", "mut"):
            items = K.load_pairs()[a.offset::a.every]
            for it in items:
                if time.time() > t_end:
                    break
                law = parse_law(it["law"])
                cl = parse_program(it["program"], nvars(law))
                if a.cmd == "xval":
                    if (it["law"], it["program"], "") in done:
                        continue
                    t0 = time.time()
                    ok6, why6 = clause6.check_law(law, cl)
                    t1 = time.time()
                    oki, whyi, st = check_law(law, cl, time_limit=a.time_limit, want_stats=True)
                    rec = {"law": it["law"], "program": it["program"], "src": it["src"], "clause6": bool(ok6),
                           "why6": str(why6)[:80], "ind": bool(oki), "why_ind": str(whyi)[:80],
                           "t6": round(t1 - t0, 3), "t_ind": round(time.time() - t1, 3), "stats": st}
                    if oki and not ok6:                     # an acceptance the trusted checker lacks: test it
                        rec["concrete"] = _concrete(it["law"], it["program"])
                    put(rec)
                    n += 1
                    continue
                nv = nvars(law)
                law2 = K.parse_law2(it["law"])
                cl2, names = K.parse_program2(it["program"], nv)
                rng = random.Random(len(it["law"]) * 7919 + len(it["program"]))
                for kind, c2 in K.mutants(cl2, rng, 1):
                    text = K.show_program2(c2, names)
                    if (it["law"], text, kind) in done or time.time() > t_end:
                        continue
                    cm = parse_program(text, nv)
                    oki, whyi = check_law(law, cm, time_limit=a.time_limit)
                    rec = {"law": it["law"], "program": text, "kind": kind, "base": it["program"],
                           "ind": bool(oki), "why_ind": str(whyi)[:80]}
                    if oki:
                        ok6, why6 = clause6.check_law(law, cm, max_branches=5000)
                        rec.update(clause6=bool(ok6), why6=str(why6)[:80], concrete=_concrete(it["law"], text))
                    put(rec)
                    n += 1
        else:
            # development laws WITHOUT a mask program: null entries of runs8/probe/triv_masks.json whose
            # runs8/sets/dev.json id is below L0300 (the others stay untouched), at most --max-laws laws
            from pathlib import Path
            from protected.phase5.terms5 import dual, show_law
            from protected.phase6.clausedsl6 import masks, x_ok
            lab = Path(__file__).resolve().parents[1]
            dev = json.loads((lab / "runs8" / "sets" / "dev.json").read_text(encoding="utf-8"))["laws"]
            tm = json.loads((lab / "runs8" / "probe" / "triv_masks.json").read_text(encoding="utf-8"))
            ids = sorted(k for k in dev if int(k[1:]) < 300 and dev[k] in tm and tm[dev[k]] is None
                         and not K.firewalled(dev[k]))[:a.max_laws]
            for k in ids:
                if time.time() > t_end:
                    break
                L0 = parse_law(dev[k])
                for ori, L in (("law", L0), ("dual", dual(L0))):
                    if not x_ok(L):
                        continue
                    for c in masks(L):
                        text = show_program([c], nvars(L))
                        if (show_law(L), text, ori) in done or time.time() > t_end:
                            continue
                        if a.ind_first:
                            # clause_ind first (fast); concrete test and clause6 only for its acceptances
                            oki, whyi = check_law(L, [c], time_limit=2.0)
                            rec = {"id": k, "law": show_law(L), "program": text, "kind": ori, "ind": bool(oki),
                                   "why_ind": str(whyi)[:60], "mode": "ind-first"}
                            if oki:
                                ok6, why6 = clause6.check_law(L, [c], max_branches=5000)
                                rec.update(clause6=bool(ok6), why6=str(why6)[:60],
                                           concrete=_concrete(show_law(L), text, 8.0))
                            put(rec)
                            n += 1
                            continue
                        # concrete test first (cheap refutation of most masks), then both exact checkers on the
                        # survivors: is there a mask that passes the deep tests while clause6 rejects it?
                        conc = _concrete(show_law(L), text, 4.0)
                        rec = {"id": k, "law": show_law(L), "program": text, "kind": ori, "concrete": conc}
                        if not conc["refuted"]:
                            ok6, why6 = clause6.check_law(L, [c], max_branches=5000)
                            oki, whyi = check_law(L, [c], time_limit=2.0)
                            rec.update(clause6=bool(ok6), why6=str(why6)[:60], ind=bool(oki), why_ind=str(whyi)[:60])
                        put(rec)
                        n += 1
    print(json.dumps({"cmd": a.cmd, "written": n}), flush=True)


if __name__ == "__main__":
    main()
