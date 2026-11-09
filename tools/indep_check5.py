#!/usr/bin/env python3
"""Independent checker for ground-convergent rewriting certificates of magma models.

Stdlib only (Python 3.13), no lab imports.
Usage: python indep_check5.py CERT.json [--allow-var-rhs] [--verbose]
CERT = {"order": "kbo_lr|kbo_rl|lpo_lr|lpo_rl", "rules": [[l, r]...], "eqs": [[s, t]...],
"law": "x = ...", "extra_laws": [...] (optional)}.  Variables: a letter other than c with
optional digits; constants c0, c1, ...; binary infix '*', left-associative.
size = number of symbol occurrences; s = s1*s2, t = t1*t2.
KBO: s > t iff s not a variable, s != t, count_v(s) >= count_v(t) for all v, and
  size(s) > size(t), or equal sizes and (both constants, name(s) > name(t) as strings, or
  both products and lex-greater: lr (s1,t1) then (s2,t2), rl (s2,t2) then (s1,t1); the
  first unequal component decides by >).
LPO (product > every constant, constants by name): s > t iff s not a variable, s != t and:
  t variable: t occurs in s; s constant: t constant, name(s) > name(t); t constant: true;
  else s1 == t or s2 == t or s1 > t or s2 > t, or (s > t1 and s > t2 and lex-greater as KBO).
Ordered rewriting: rule l -> r rewrites any instance; equation s = t rewrites s.sigma ->
  t.sigma iff vars(t) <= vars(s) and s.sigma > t.sigma (likewise t -> s).  Strategy:
  leftmost-outermost (pre-order) redex; at a position rules first (given order), then
  equations (given order, s -> t before t -> s); more than 100000 steps = failure.
Critical pairs: items = rules + both orientations of each equation; for each ordered pair
  (A, B), B renamed apart, each non-variable position p of lhs(A) (not the root if A is B),
  sigma = mgu(lhs(A)|p, lhs(B)); skip if an equation item X in {A, B} has rhs(X).sigma >
  lhs(X).sigma; CP = (rhs(A).sigma, lhs(A).sigma[p := rhs(B).sigma]).
ACCEPT iff all rules have lhs > rhs, no rule/equation side is a variable (--allow-var-rhs
  exempts rule right-hand sides), all CPs joinable (same normal form), law sides joinable.
  Extra laws are only reported; "reason" lists every failed condition; --verbose prints
  the CPs on stderr.  Output: JSON on stdout; exit status 0 (2 for a usage error).
"""
import json
import re
import sys

STEP_CAP = 100000
sys.setrecursionlimit(50000)
_ATOMS, _PRODS, _VARCOUNT = {}, {}, {}


class Term:
    """Hash-consed term (op 'v', 'c' or '*'), built only via atom()/prod(): equal terms
    are the same object, so 'is' decides equality and hashing is O(1)."""
    __slots__ = ('op', 'name', 'l', 'r', 'size')

    def __init__(self, op, name, l, r, size):
        self.op, self.name, self.l, self.r, self.size = op, name, l, r, size


def atom(op, name):
    if (t := _ATOMS.get((op, name))) is None:
        t = _ATOMS[(op, name)] = Term(op, name, None, None, 1)
    return t

def prod(l, r):
    if (t := _PRODS.get((l, r))) is None:
        t = _PRODS[(l, r)] = Term('*', None, l, r, 1 + l.size + r.size)
    return t

def varcount(t):
    """Variable multiset of t as {name: occurrences} (memoised; never mutate it)."""
    if (d := _VARCOUNT.get(t)) is None:
        d = {t.name: 1} if t.op == 'v' else {}
        if t.op == '*':
            d = dict(varcount(t.l))
            for v, n in varcount(t.r).items():
                d[v] = d.get(v, 0) + n
        _VARCOUNT[t] = d
    return d

def show(t, top=True):
    if t is None or (top and t.size > 400):
        return '<no normal form within the step cap>' if t is None else f'<term of size {t.size}>'
    if t.op != '*':
        return t.name
    s = show(t.l, False) + '*' + show(t.r, False)
    return s if top else f'({s})'

_TOKEN = re.compile(r'\s*(?:([a-z][0-9]*)|([*()]))')

def parse(src):
    if not isinstance(src, str):
        raise ValueError(f'term must be a string: {src!r}')
    text, toks, pos = src.rstrip(), [], 0
    while pos < len(text):
        if (m := _TOKEN.match(text, pos)) is None:
            raise ValueError(f'bad character at offset {pos} in {src!r}')
        toks.append(m.group(1) or m.group(2))
        pos = m.end()
    toks.append(None)                            # end marker
    i = 0
    def expr():                                  # primary ('*' primary)*, left-assoc
        nonlocal i
        t = primary()
        while toks[i] == '*':
            i += 1
            t = prod(t, primary())
        return t
    def primary():
        nonlocal i
        tok, i = toks[i], i + 1
        if tok == '(':
            t = expr()
            if toks[i] != ')':
                raise ValueError(f'missing ")" in {src!r}')
            i += 1
            return t
        if tok is None or tok in ('*', ')', 'c'):
            raise ValueError(f'unexpected {tok or "end of term"!r} in {src!r} '
                             '(constants are c0, c1, ...)')
        return atom('c' if tok[0] == 'c' else 'v', tok)
    t = expr()
    if toks[i] is not None:
        raise ValueError(f'unexpected {toks[i]!r} in {src!r}')
    return t

def parse_law(src):
    if not isinstance(src, str) or src.count('=') != 1:
        raise ValueError(f'a law needs exactly one "=": {src!r}')
    return tuple(parse(side) for side in src.split('='))

def make_order(name):
    """gt(s, t) deciding s > t for the order named in the certificate (memoised)."""
    kind, _, direction = str(name).partition('_')
    if kind not in ('kbo', 'lpo') or direction not in ('lr', 'rl'):
        raise ValueError(f'unknown order {name!r}')
    rl, memo = direction == 'rl', {}
    def lex(s, t):                               # both products: first unequal pair decides
        for a, b in (((s.r, t.r), (s.l, t.l)) if rl else ((s.l, t.l), (s.r, t.r))):
            if a is not b:
                return gt(a, b)
        return False
    def kbo(s, t):
        vs = varcount(s)
        if any(vs.get(v, 0) < n for v, n in varcount(t).items()):
            return False
        if s.size != t.size:
            return s.size > t.size
        if s.op == 'c' and t.op == 'c':
            return s.name > t.name
        return s.op == '*' and t.op == '*' and lex(s, t)
    def lpo(s, t):
        if t.op == 'v':
            return t.name in varcount(s)
        if s.op == 'c':
            return t.op == 'c' and s.name > t.name
        if t.op == 'c':
            return True
        if s.l is t or s.r is t or gt(s.l, t) or gt(s.r, t):
            return True
        return gt(s, t.l) and gt(s, t.r) and lex(s, t)
    core = kbo if kind == 'kbo' else lpo
    def gt(s, t):
        if s.op == 'v' or s is t:
            return False
        if (r := memo.get((s, t))) is None:
            if len(memo) > 2000000:
                memo.clear()
            r = memo[(s, t)] = core(s, t)
        return r
    return gt

def match(p, t, sub):
    """Extend sub (in place) so that p.sub is t; True on success."""
    if p.op == 'v':
        if (b := sub.get(p.name)) is None:
            sub[p.name] = t
            return True
        return b is t
    if p.op == 'c':
        return p is t
    return t.op == '*' and match(p.l, t.l, sub) and match(p.r, t.r, sub)

def subst(t, sub):
    if t.op == 'v':
        return sub.get(t.name, t)
    return t if t.op == 'c' else prod(subst(t.l, sub), subst(t.r, sub))

def unify(a, b):
    """Most general unifier of a and b as an idempotent dict, or None."""
    sub, todo = {}, [(a, b)]
    while todo:
        s, t = todo.pop()
        s, t = subst(s, sub), subst(t, sub)
        if s is t:
            continue
        if s.op != 'v' and t.op == 'v':
            s, t = t, s
        if s.op == 'v':
            if s.name in varcount(t):            # occurs check
                return None
            one = {s.name: t}
            for k in sub:
                sub[k] = subst(sub[k], one)
            sub[s.name] = t
        elif s.op == '*' and t.op == '*':
            todo += [(s.l, t.l), (s.r, t.r)]
        else:                                    # constant clash or constant vs product
            return None
    return sub

def rename(t):
    """Prime every variable (parsed variable names never contain a prime)."""
    if t.op == 'v':
        return atom('v', t.name + "'")
    return t if t.op == 'c' else prod(rename(t.l), rename(t.r))

def positions(t, path=()):
    """Non-variable positions of t in pre-order as (path, subterm); 1 = left, 2 = right."""
    if t.op == 'v':
        return []
    if t.op == 'c':
        return [(path, t)]
    return [(path, t)] + positions(t.l, path + (1,)) + positions(t.r, path + (2,))

def replace(t, path, u):
    if not path:
        return u
    if path[0] == 1:
        return prod(replace(t.l, path[1:], u), t.r)
    return prod(t.l, replace(t.r, path[1:], u))

def make_normalizer(items, gt):
    """Ordered-rewriting normaliser for items (name, lhs, rhs, is_equation)."""
    usable = [(l, r, eq) for _, l, r, eq in items
              if not eq or set(varcount(r)) <= set(varcount(l))]
    by_op = {op: [it for it in usable if it[0].op in (op, 'v')] for op in 'vc*'}
    nf_known, cache = set(), {}                  # being a normal form is context-free
    def at_root(t):
        for l, r, eq in by_op[t.op]:
            sub = {}
            if match(l, t, sub):
                u = subst(r, sub)
                if not eq or gt(t, u):           # t is l.sigma, u is r.sigma
                    return u
        return None
    def step(t):
        """Contract the leftmost-outermost redex of t; None if t is a normal form."""
        if t in nf_known:
            return None
        u = at_root(t)
        if u is None and t.op == '*':
            if (v := step(t.l)) is not None:
                u = prod(v, t.r)
            elif (v := step(t.r)) is not None:
                u = prod(t.l, v)
        if u is None:
            nf_known.add(t)
        return u
    def normalize(t):
        """Normal form of t, or None if more than STEP_CAP steps would be needed."""
        if t not in cache:
            nf, steps = t, 0
            try:
                while nf is not None and (u := step(nf)) is not None:
                    steps += 1
                    nf = u if steps <= STEP_CAP else None
            except RecursionError:
                nf = None
            cache[t] = nf
        return cache[t]
    return normalize

def check(cert, allow_var_rhs=False, verbose=False):
    gt = make_order(cert['order'])
    def pairs(key):
        es = cert.get(key) or []
        if not all(isinstance(e, list) and len(e) == 2 for e in es):
            raise ValueError(f'"{key}" must be a list of [string, string] pairs')
        return [(parse(a), parse(b)) for a, b in es]
    rules, eqs = pairs('rules'), pairs('eqs')
    law = parse_law(cert['law'])
    extras = {e: parse_law(e) for e in cert.get('extra_laws') or []}
    fails = []
    for i, (l, r) in enumerate(rules, 1):
        if not gt(l, r):
            fails.append(f'rule {i} [{show(l)} -> {show(r)}] is not oriented (lhs > rhs fails)')
        if l.op == 'v' or (r.op == 'v' and not allow_var_rhs):
            fails.append(f'rule {i} [{show(l)} -> {show(r)}] has a variable as a whole side')
    for i, (s, t) in enumerate(eqs, 1):
        if s.op == 'v' or t.op == 'v':
            fails.append(f'equation {i} [{show(s)} = {show(t)}] has a variable as a whole side')
    items = [(f'rule {i}', l, r, False) for i, (l, r) in enumerate(rules, 1)]
    for i, (s, t) in enumerate(eqs, 1):
        items += [(f'eq {i} (l->r)', s, t, True), (f'eq {i} (r->l)', t, s, True)]
    normalize = make_normalizer(items, gt)
    n_cp, n_bad, bad = 0, 0, []
    for ia, (name_a, la, ra, eq_a) in enumerate(items):
        for ib, (name_b, lb0, rb0, eq_b) in enumerate(items):
            lb, rb = rename(lb0), rename(rb0)
            for p, at_p in positions(la):
                if (ia == ib and not p) or (sigma := unify(at_p, lb)) is None:
                    continue
                las, ras, lbs, rbs = (subst(x, sigma) for x in (la, ra, lb, rb))
                if (eq_a and gt(ras, las)) or (eq_b and gt(rbs, lbs)):
                    continue
                n_cp += 1
                u, v = ras, replace(las, p, rbs)
                nu, nv = normalize(u), normalize(v)
                ok = nu is not None and nu is nv
                desc = (f'A={name_a}, B={name_b}, p={".".join(map(str, p)) or "root"}: '
                        f'{show(u)} vs {show(v)} (normal forms {show(nu)} vs {show(nv)})')
                if verbose:
                    print(f'CP {n_cp}: {desc}{"" if ok else "  NOT JOINABLE"}', file=sys.stderr)
                if not ok:
                    n_bad += 1
                    bad += [desc] if len(bad) < 3 else []
    if n_bad:
        fails.append(f'{n_bad} of {n_cp} critical pairs not joinable, first: ' + ' | '.join(bad))
    def joinable(s, t):
        ns = normalize(s)
        return ns is not None and ns is normalize(t)
    law_ok = joinable(*law)
    if not law_ok:
        fails.append(f'law not joinable: normal forms {show(normalize(law[0]))} vs '
                     f'{show(normalize(law[1]))}')
    reason = '; '.join(fails) or (f'all {len(rules)} rules oriented, all {n_cp} critical '
                                  'pairs joinable, law joinable')
    return {"accept": not fails, "reason": reason, "n_rules": len(rules), "n_eqs": len(eqs),
            "n_critical_pairs": n_cp, "law_joinable": law_ok,
            "extra": {e: joinable(*st) for e, st in extras.items()}}

def main(argv):
    flags = {a for a in argv[1:] if a.startswith('--')}
    files = [a for a in argv[1:] if not a.startswith('--')]
    if len(files) != 1 or flags - {'--allow-var-rhs', '--verbose'}:
        print('usage: indep_check5.py CERT.json [--allow-var-rhs] [--verbose]', file=sys.stderr)
        return 2
    out = {"accept": False, "reason": "", "n_rules": None, "n_eqs": None,
           "n_critical_pairs": None, "law_joinable": False, "extra": {}}
    try:
        with open(files[0], encoding='utf-8-sig') as fh:
            cert = json.load(fh)
        out.update(check(cert, '--allow-var-rhs' in flags, '--verbose' in flags))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as exc:
        out['reason'] = f'malformed certificate or internal limit: {type(exc).__name__}: {exc}'
    print(json.dumps(out))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
