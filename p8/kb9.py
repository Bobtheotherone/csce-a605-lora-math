"""Phase 8: an exact Knuth-Bendix completion and confluence checker for magma equations (no prover involved).

Why (user's directive of 2026-11-17 04:41, I7): a row may train the adapter only when it is kernel-checked or
exact-checked.  Vampire's "saturates" is solver-accepted.  This module gives an exact certificate for a rule set R:
  termination   every rule l -> r has size(l) > size(r) and no variable occurs more often in r than in l (the
                Knuth-Bendix order with unit weights), so every rewrite step lowers the size of the term;
  confluence    every critical pair of R (all overlaps of left-hand sides, the rule with itself included) has equal
                normal forms: by the critical pair lemma a terminating system with joinable critical pairs is confluent
                (left-linearity is not needed);
  model         the ground normal forms over two constants form a magma in which every rule holds; no left-hand side
                is a variable, so the two constants are distinct normal forms: the model has two elements.
So 'complete(E)' succeeding, plus 'the two sides of the law L have the same normal form', is an exact proof that L has
a model with two distinct elements.  It is the argument of external/ALPS/judge/confluence_cert.py for more than one rule.

Terms: a variable is an int, a product is a pair (a, b).  Equations and rules are pairs of terms.
  complete(eqs)            -> {"ok", "rules", "steps", "why", "obstructions"}
  confluent(rules)         -> (True, None) or (False, the first critical pair with different normal forms)
  certify(E, law)          -> {"exact": bool, "rules": [...], "why": ...}
  python -m p8.kb9 selftest
"""
from __future__ import annotations

import sys

MAX_SIZE = 90          # leaves of a term handled by the completion
NF_CAP = 20000         # rewrite steps of one normalisation


def is_var(t) -> bool:
    return isinstance(t, int)


def size(t) -> int:
    return 1 if is_var(t) else size(t[0]) + size(t[1])


def occ(t, acc=None) -> dict:
    acc = {} if acc is None else acc
    if is_var(t):
        acc[t] = acc.get(t, 0) + 1
    else:
        occ(t[0], acc)
        occ(t[1], acc)
    return acc


def subst(t, s: dict):
    if is_var(t):
        return s.get(t, t)
    return (subst(t[0], s), subst(t[1], s))


def shift(t, k: int):
    return t + k if is_var(t) else (shift(t[0], k), shift(t[1], k))


def canon_pair(l, r):
    """rename the variables of the pair in order of first occurrence (left side first)"""
    names = {}

    def go(t):
        if is_var(t):
            if t not in names:
                names[t] = len(names)
            return names[t]
        a = go(t[0])
        return (a, go(t[1]))
    a = go(l)
    return a, go(r)


def match(p, t, s: dict) -> bool:
    if is_var(p):
        if p in s:
            return s[p] == t
        s[p] = t
        return True
    if is_var(t):
        return False
    return match(p[0], t[0], s) and match(p[1], t[1], s)


# ------------------------------------------------------------------ unification (triangular substitution)
def walk(t, s):
    while is_var(t) and t in s:
        t = s[t]
    return t


def occurs_in(v, t, s) -> bool:
    t = walk(t, s)
    if is_var(t):
        return t == v
    return occurs_in(v, t[0], s) or occurs_in(v, t[1], s)


def unify(a, b, s: dict | None = None):
    s = {} if s is None else s
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x, s), walk(y, s)
        if x == y:
            continue
        if is_var(x):
            if occurs_in(x, y, s):
                return None
            s[x] = y
        elif is_var(y):
            if occurs_in(y, x, s):
                return None
            s[y] = x
        else:
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
    return s


def resolve(t, s):
    t = walk(t, s)
    return t if is_var(t) else (resolve(t[0], s), resolve(t[1], s))


# ------------------------------------------------------------------ orientation and rewriting
def orient(a, b):
    """the rule l -> r for the equation a = b in the Knuth-Bendix order with unit weights, or None"""
    for l, r in ((a, b), (b, a)):
        if is_var(l) or size(l) <= size(r):
            continue
        ol, orr = occ(l), occ(r)
        if all(ol.get(v, 0) >= n for v, n in orr.items()):
            return l, r
    return None


class Budget(Exception):
    pass


def normalise(t, rules, cap: int = NF_CAP):
    n = [0]

    def root(u):
        while not is_var(u):
            for l, r in rules:
                s = {}
                if match(l, u, s):
                    n[0] += 1
                    if n[0] > cap:
                        raise Budget("normalisation cap")
                    u = nf(subst(r, s))
                    break
            else:
                return u
        return u

    def nf(u):
        if is_var(u):
            return u
        return root((nf(u[0]), nf(u[1])))
    return nf(t)


def positions(t, p=()):
    """non-variable positions of t with their subterms"""
    if not is_var(t):
        yield p, t
        yield from positions(t[0], p + (0,))
        yield from positions(t[1], p + (1,))


def put(t, p, u):
    if not p:
        return u
    return (put(t[0], p[1:], u), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], u))


def critical_pairs(r1, r2, same: bool):
    """the critical pairs of r2's left side overlapping into r1's left side (r2 renamed apart)"""
    l1, t1 = r1
    k = 1 + max(list(occ(l1)) + list(occ(t1)) + [0])
    l2, t2 = shift(r2[0], k), shift(r2[1], k)
    out = []
    for p, sub in positions(l1):
        if same and not p:
            continue
        s = unify(sub, l2, {})
        if s is None:
            continue
        a = resolve(t1, s)
        b = resolve(put(l1, p, t2), s)
        if a != b:
            out.append(canon_pair(a, b))
    return out


def confluent(rules):
    """(True, None) when every critical pair has equal normal forms; (False, pair of normal forms) otherwise"""
    for i, r1 in enumerate(rules):
        for j, r2 in enumerate(rules):
            for a, b in critical_pairs(r1, r2, i == j):
                try:
                    na, nb = normalise(a, rules), normalise(b, rules)
                except Budget:
                    return False, (a, b)
                if na != nb:
                    return False, canon_pair(na, nb)
    return True, None


def complete(eqs, max_rules: int = 10, max_steps: int = 400, max_size: int = MAX_SIZE, time_limit: float | None = None,
             nf_cap: int = NF_CAP) -> dict:
    """basic completion (no deletion of rules).  ok: the returned rules are terminating and confluent (checked again
    at the end) and every input equation has equal normal forms.  steps: [{"rules": k, "pair": (s, t), "rule": (l, r)}]
    one per added rule after the first equation: the pair is a critical pair whose normal forms s, t differ (the
    OBSTRUCTION to confluence at that point) and the rule is its orientation.  why: '' or the reason of the failure.
    time_limit (seconds) and nf_cap only make the procedure give up earlier: a result with ok True is exact."""
    import time
    rules, steps, obstructions = [], [], []
    queue = [canon_pair(a, b) for a, b in eqs]
    n = 0
    deadline = None if time_limit is None else time.perf_counter() + time_limit
    try:
        while queue:
            n += 1
            if n > max_steps:
                return {"ok": False, "rules": rules, "steps": steps, "why": "step limit", "obstructions": obstructions}
            if deadline is not None and time.perf_counter() > deadline:
                return {"ok": False, "rules": rules, "steps": steps, "why": "time limit", "obstructions": obstructions}
            queue.sort(key=lambda e: size(e[0]) + size(e[1]))
            a, b = queue.pop(0)
            a, b = normalise(a, rules, nf_cap), normalise(b, rules, nf_cap)
            if a == b:
                continue
            a, b = canon_pair(a, b)
            if rules:
                obstructions.append((a, b))
            if size(a) > max_size or size(b) > max_size:
                return {"ok": False, "rules": rules, "steps": steps, "why": "term size limit", "obstructions": obstructions}
            rule = orient(a, b)
            if rule is None:
                return {"ok": False, "rules": rules, "steps": steps, "why": "unorientable equation", "obstructions": obstructions}
            rule = canon_pair(*rule)
            if rules:
                steps.append({"rules": len(rules), "pair": (a, b), "rule": rule})
            if len(rules) >= max_rules:
                return {"ok": False, "rules": rules, "steps": steps, "why": "rule limit", "obstructions": obstructions}
            rules.append(rule)
            for other in list(rules):
                queue += critical_pairs(rule, other, other is rule)
                if other is not rule:
                    queue += critical_pairs(other, rule, False)
        ok, bad = confluent(rules)
        if not ok:
            return {"ok": False, "rules": rules, "steps": steps, "why": "final confluence check failed", "obstructions": obstructions}
        for a, b in eqs:
            if normalise(a, rules) != normalise(b, rules):
                return {"ok": False, "rules": rules, "steps": steps, "why": "an input equation does not normalise", "obstructions": obstructions}
    except Budget:
        return {"ok": False, "rules": rules, "steps": steps, "why": "normalisation cap", "obstructions": obstructions}
    except RecursionError:
        return {"ok": False, "rules": rules, "steps": steps, "why": "recursion", "obstructions": obstructions}
    return {"ok": True, "rules": rules, "steps": steps, "why": "", "obstructions": obstructions}


def certify(E, law, **kw) -> dict:
    """exact certificate that the law has a model with two distinct elements: the completion of E ends with a
    terminating confluent system in which the two sides of the law have the same normal form."""
    c = complete(list(E), **kw)
    if not c["ok"]:
        return {"exact": False, "why": c["why"], "rules": c["rules"]}
    try:
        if normalise(law[0], c["rules"]) != normalise(law[1], c["rules"]):
            return {"exact": False, "why": "the law does not follow by rewriting", "rules": c["rules"]}
    except Budget:
        return {"exact": False, "why": "normalisation cap", "rules": c["rules"]}
    return {"exact": True, "why": "", "rules": c["rules"]}


def selftest() -> bool:
    from protected.phase5.terms5 import parse_law, show_law
    ok = True
    cases = [("x = (((((y*y)*z)*x)*y)*y)*y", 1), ("x = (y*(x*x))*((y*z)*y)", 2), ("x = ((((y*y)*y)*y)*x)*(y*z)", 2),
             ("x = (y*z)*(x*(z*(z*z)))", 2), ("x = (((y*y)*z)*(y*(x*x)))*y", 2), ("x = (y*(x*x))*(((y*z)*(y*w))*y)", None)]
    for text, want in cases:
        L = parse_law(text)
        c = complete([(L[1], L[0])])
        print(f"{'ok ' if c['ok'] else 'NO '} {len(c['rules'])} rules ({c['why'] or 'confluent'}): {text}")
        for l, r in c["rules"]:
            print("      ", show_law((r, l)) if is_var(r) else f"{l} -> {r}")
        ok &= c["ok"] and (want is None or len(c["rules"]) == want)
    # a law that collapses: x = y*z  (completion must not certify a model: the critical pair forces x = y)
    c = complete([(parse_law("x = y*z")[1], 0)])
    print("collapse test (x = y*z):", "certified (WRONG)" if c["ok"] else f"not certified ({c['why']})")
    ok &= not c["ok"]
    # an instance that follows by rewriting from a certified system
    G, B = parse_law("x = (y*(x*x))*((y*z)*y)"), parse_law("x = ((y*z)*(x*x))*(((y*z)*w)*(y*z))")
    r = certify([(G[1], G[0])], B)
    print("instance certified from the artifact's system:", r["exact"])
    ok &= r["exact"]
    print("selftest", "PASSED" if ok else "FAILED")
    return ok


if __name__ == "__main__":
    sys.exit(0 if selftest() else 1)
