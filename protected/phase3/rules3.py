"""PROTECTED (phase 3). Certified-rule engine (paper D8.1) and the downstream utility metric of criterion (v) / P3.

Repair tasks follow Def. 6.3: a menu candidate H is a certified repair iff R1 (K |= P & H -> Q), R2 (P & H holds in
some K-structure of size >= 2) and R3 (H alone does not give Q in K).  A RULE is a law certified valid in K (every
enumerated size).  The engine uses rules to REFUTE candidates: if Q follows from H in one sound step with a rule
(H, Q equations),
  IMP rule  A_l = A_r -> B_l = B_r :  some substitution s matches (A_l, A_r) onto H (either orientation) and the
            canonical form of (B_l s = B_r s) -- variables of B outside A kept free (universal) -- equals Q;
  EQ rule   s = t :  rewriting ONE subterm of one side of H that matches s (resp. t) into t (resp. s) gives Q,
then K |= H -> Q at every enumerated size, so H violates R3 and is provably not a repair.
ERRATUM (pre-freeze review, 2026-11-08 05:35): the first draft PROMOTED such candidates -- exactly the R3 violators,
so no rule could ever have helped; found before any phase-3 evaluation and replaced by sound refutation.
Downstream solver P0 = T6.4 countermodel pruning (candidates true at the countermodel fail R1 and go last) + a fixed
hash order; P0 + R additionally moves rule-refuted candidates to the end.  Both refutations are sound, so a certified
repair is never moved back: a rule can only lower or keep the rank of the first repair (asserted on every task).
Effort = ln(rank of the first certified repair), pessimistic ties (protected.metric).  The kernel still certifies
every repair: the engine only reorders.
Necessary-condition filter (exact, never changes a result): a sound one-step refutation of H needs K |= H -> Q, which
is read off the frozen truth tables (tasks3.implies_mask); derives() is only tried on those menu items.
Utility of a rule set R on utility tasks U (criterion (v), P3): per task the saving s_t = rank_P0 - rank_{P0+R} >= 0
(kernel checks) and the effort gain d_t = ln rank_P0 - ln rank_{P0+R} >= 0 (nats); T9.3 net value
V = sum_t s_t - D (D = discovery cost in kernel checks); one-sided cluster-bootstrap bounds at level alpha with
B >= 20/alpha resamples (at most 400 000; below that resolution the bound is the resample minimum -- logged).
"""
from __future__ import annotations

import hashlib
import math

import numpy as np

from .. import metric as M
from . import laws3 as L
from .tasks3 import implies_mask


def _match(p, t, s):
    if p[0] == "v":
        if p[1] in s:
            return s if s[p[1]] == t else None
        s2 = dict(s)
        s2[p[1]] = t
        return s2
    if t[0] != "*":
        return None
    s1 = _match(p[1], t[1], s)
    return None if s1 is None else _match(p[2], t[2], s1)


def _subst(t, s, fresh):
    if t[0] == "v":
        if t[1] not in s:
            s[t[1]] = ("v", fresh[0])
            fresh[0] += 1
        return s[t[1]]
    return ("*", _subst(t[1], s, fresh), _subst(t[2], s, fresh))


def _positions(t, path=()):
    yield path, t
    if t[0] == "*":
        yield from _positions(t[1], path + (1,))
        yield from _positions(t[2], path + (2,))


def _replace(t, path, new):
    if not path:
        return new
    lst = list(t)
    lst[path[0]] = _replace(t[path[0]], path[1:], new)
    return tuple(lst)


def _maxvar(t):
    return t[1] if t[0] == "v" else max(_maxvar(t[1]), _maxvar(t[2]))


_DER = {}


def derives(rule, H, Q) -> bool:
    """one sound rule step from law H to law Q (pointwise semantics, every variable universal):
      H = (e)        EQ:  rewrite one subterm of e with an EQ rule, or apply an IMP rule to e  ->  e'
                          and Q = (e')  or  Q = (c -> e') for any antecedent c (weakening);
      H = (a -> b)   IMP: rewrite one subterm of a or of b with an EQ rule, or apply an IMP rule to b  ->  Q.
    (Refinement (k), pre-freeze 06:25: the first engine handled only EQ H and EQ Q -- 16% of the menu items that
    imply Q on U-search; IMP-shaped H and Q are handled by the same one-step rules.)"""
    if H is None or Q is None:
        return False
    ck = (L.show(rule), L.show(H), L.show(Q))
    if ck in _DER:
        return _DER[ck]
    _DER[ck] = r = _derives(rule, H, Q)
    return r


def _eq_steps(rule, e, base):
    """all equations e' obtained from equation e by one step with rule (raw terms; fresh variables from base)."""
    out = []
    e1, e2 = e
    if rule[0] == "IMP":
        (al, ar), (bl, br) = rule[1], rule[2]
        if L.ops(e1) + L.ops(e2) < L.ops(al) + L.ops(ar):
            return out                                         # an instance has at least the pattern's operations
        for x, y in ((e1, e2), (e2, e1)):
            s = _match(al, x, {})
            s = None if s is None else _match(ar, y, s)
            if s is not None:
                fresh = [base]
                s2 = dict(s)
                out.append((_subst(bl, s2, fresh), _subst(br, s2, fresh)))
        return out
    sl, sr = rule[1]
    for pat, rep in ((sl, sr), (sr, sl)):
        for side in (0, 1):
            other = (e1, e2)[1 - side]
            for path, sub in _positions((e1, e2)[side]):
                s = _match(pat, sub, {})
                if s is None:
                    continue
                fresh = [base]
                new = _replace((e1, e2)[side], path, _subst(rep, dict(s), fresh))
                out.append((new, other) if side == 0 else (other, new))
    return out


def _key(law):
    c = L.canonical(law)
    return None if c is None else L.show(c)


def _show_any(t) -> str:
    return f"v{t[1]}" if t[0] == "v" else f"({_show_any(t[1])}*{_show_any(t[2])})"


def _eqkey(e) -> str:
    """canonical key of a single universally closed equation (any size and number of variables, 0 operations
    allowed; never None): variables renamed by first occurrence, minimum over the two orientations."""
    best = None
    for s, t in ((e[0], e[1]), (e[1], e[0])):
        r = L._rename_seq([s, t])
        k = f"{_show_any(r[0])}={_show_any(r[1])}"
        if best is None or k < best:
            best = k
    return best


def _derives(rule, H, Q) -> bool:
    qkey = L.show(Q)
    eqs = H[1:]
    base = max(_maxvar(t) for e in eqs for t in e) + 1
    if H[0] == "EQ":
        target = _eqkey(Q[1]) if Q[0] == "EQ" else _eqkey(Q[2])   # IMP Q: H |- consequent(Q) => H |= Q (weakening)
        return any(_eqkey(e2) == target for e2 in _eq_steps(rule, H[1], base))
    if Q[0] != "IMP":
        return False
    a, b = H[1], H[2]
    for b2 in _eq_steps(rule, b, base):                        # EQ or IMP rule on the consequent
        if _key(("IMP", a, b2)) == qkey:
            return True
    if rule[0] == "EQ":
        for a2 in _eq_steps(rule, a, base):                    # EQ rule on the antecedent (equivalence)
            if _key(("IMP", a2, b)) == qkey:
                return True
    return False


_PREP = {}


def _prep(task: dict):
    """(P0 scores, parsed Q, parsed menu, implies mask) for a task; cached by task id (pure function of the task)."""
    tid = task["id"]
    if tid not in _PREP:
        cm = np.array([task["countermodel"]["table"]], dtype=np.int64)
        menu = [L.parse_canonical(k) for k in task["menu"]]
        base = []
        for k, law in zip(task["menu"], menu):
            true_at_cm = bool(L.evaluate(law, cm)[0][0])
            noise = int(hashlib.sha256(f"p0|{tid}|{k}".encode()).hexdigest()[:8], 16) / 2 ** 32
            base.append((0.0 if true_at_cm else 1.0) + 1e-3 * noise)
        _PREP[tid] = (np.array(base), L.parse_canonical(task["Q"]), menu, implies_mask(task))
    return _PREP[tid]


def p0_scores(task: dict) -> np.ndarray:
    """P0: T6.4 survivors (false at the countermodel) first, then a fixed hash order inside each group."""
    return _prep(task)[0].copy()


def refuted(task: dict, rules: list) -> np.ndarray:
    """menu items refuted (R3) by one sound step with some rule of `rules` (laws certified valid in the class)."""
    _, Q, menu, imp = _prep(task)
    out = np.zeros(len(menu), dtype=bool)
    if rules:
        for j, H in enumerate(menu):
            if imp[j]:
                out[j] = any(derives(r, H, Q) for r in rules)
    return out


def task_ranks(task: dict, rules: list) -> tuple:
    """(rank under P0, rank under P0 + rules, refuted flags); raises if a certified repair is refuted (unsound)."""
    b = p0_scores(task)
    ref = refuted(task, rules)
    if ref[list(task["valid"])].any():
        raise AssertionError(f"unsound refutation of a certified repair in task {task['id']}")
    return M.first_valid_rank(b, task["valid"]), M.first_valid_rank(b - 10.0 * ref, task["valid"]), ref


def task_effort(task: dict, rules: list, base=None) -> tuple:
    """(ln rank with rules, refuted flags) -- kept for callers of the first draft's interface."""
    _, rr, ref = task_ranks(task, rules)
    return math.log(rr), ref


def _boot_bounds(num: np.ndarray, den: np.ndarray, alpha: float, n_boot: int, seed: int, scale: float = 1.0,
                 shift: float = 0.0):
    """one-sided lower/upper bounds (alpha, 1-alpha quantiles) of scale * sum(m_c num_c)/sum(m_c den_c) - shift."""
    nb = int(min(400_000, max(n_boot, math.ceil(20.0 / alpha))))
    rng = np.random.default_rng(seed)
    C = len(num)
    vals = []
    for start in range(0, nb, 50_000):
        b = min(50_000, nb - start)
        idx = rng.integers(0, C, size=(b, C))
        vals.append(scale * num[idx].sum(1) / den[idx].sum(1) - shift)
    v = np.concatenate(vals)
    return float(np.quantile(v, alpha)), float(np.quantile(v, 1 - alpha)), nb


def utility(tasks: list, rules_by_class: dict, n_boot: int = 2000, alpha: float = 0.05, seed: int = 0,
            cost: float = 0.0) -> dict:
    """effort gain (nats) and T9.3 net value (kernel checks) of a rule set on utility tasks, with one-sided
    cluster-bootstrap bounds at level alpha.  cost = discovery cost D in kernel checks."""
    rb, rr, cl = [], [], []
    for t in tasks:
        a, b, _ = task_ranks(t, rules_by_class.get(t["class"], []))
        rb.append(a)
        rr.append(b)
        cl.append(t["cluster"])
    rb, rr = np.array(rb, dtype=float), np.array(rr, dtype=float)
    d = np.log(rb) - np.log(rr)
    s = rb - rr
    _, inv = np.unique(np.asarray(cl), return_inverse=True)
    Nc = np.bincount(inv).astype(float)
    Dc, Sc = np.bincount(inv, weights=d), np.bincount(inv, weights=s)
    N = len(tasks)
    out = {"n_tasks": N, "n_clusters": int(len(Nc)), "gain": float(d.mean()), "mlr_base": float(np.log(rb).mean()),
           "mlr_rules": float(np.log(rr).mean()), "kernel_checks_saved": float(s.sum()), "cost": float(cost),
           "net_value": float(s.sum() - cost), "tasks_changed": int((s != 0).sum()),
           "clusters_changed": int((Sc != 0).sum()), "alpha": alpha}
    if not s.any():                                            # exact: every resample is identical
        out.update(lcb=0.0, ucb=0.0, value_lcb=-float(cost), value_ucb=-float(cost), n_boot=0)
        return out
    lcb, ucb, nb = _boot_bounds(Dc, Nc, alpha, n_boot, seed)
    vl, vu, _ = _boot_bounds(Sc, Nc, alpha, n_boot, seed + 1, scale=N, shift=cost)
    out.update(lcb=lcb, ucb=ucb, value_lcb=vl, value_ucb=vu, n_boot=nb,
               resolution_limited=bool(nb * alpha < 1.0))
    return out


def oracle_ceiling(tasks: list) -> dict:
    """ceiling of any sound rule set: every menu item with K |= H -> Q refuted (all R3 violators)."""
    rb, ro = [], []
    for t in tasks:
        b, _, _, imp = _prep(t)
        rb.append(M.first_valid_rank(b, t["valid"]))
        ro.append(M.first_valid_rank(b - 10.0 * imp, t["valid"]))
    rb, ro = np.log(np.array(rb, float)), np.log(np.array(ro, float))
    return {"mlr_base": float(rb.mean()), "mlr_oracle": float(ro.mean()), "max_gain": float((rb - ro).mean())}
