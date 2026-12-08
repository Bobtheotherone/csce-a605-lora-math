"""p8/fincollapse_check.py -- role A1 (swarm 2026-11-20): independent checker of finite-collapse proofs.

Shares NO code with p8/fincollapse_prover.py, protected/phase5 or protected/phase6: own term parser (terms are
nested lists ['*', a, b] and variable names), own positions, own instantiation, own renaming test.

A proof is the JSON object exported by the prover:
    {"eqs": [{"id", "lhs", "rhs", "just"}, ...], "final": id, ...}
Every equation is universally quantified over its variables.  It is accepted when it is justified by
  ax      : it is the law  x = t  itself, up to a bijective renaming of variables (same orientation or swapped);
  chain   : starting from its lhs, every step {"pos", "eq", "dir", "sub"} replaces, at position pos (a string of 0/1,
            0 = left factor), the instance sub(A) of side A of an EARLIER accepted equation e by sub(B), where
            (A, B) = (e.lhs, e.rhs) for dir = +1 and (e.rhs, e.lhs) for dir = -1; sub must give a value to every
            variable of e; after the last step the term must be its rhs.  (Valid in every model of the law.)
  fininv  : the parent (an EARLIER accepted equation) has a variable v as the side "vside" and R as the other side;
            f is a term; G := R with every occurrence of f replaced by a hole; v must not occur in G; the equation
            must be  f{v := G{hole := v}} = v  up to a bijective renaming.  (Valid in every FINITE model: with the
            other variables fixed, g(u) = G[u] and h(b) = f[b] satisfy g(h(b)) = b, so h is injective, hence onto
            when the carrier is finite, hence h(g(u)) = u.)
The final equation must have a variable side that does not occur in the other side.  Then every finite model of
the law is trivial.
    python -m p8.fincollapse_check <proof.json> --law "x = ..."
"""
from __future__ import annotations

import json
import re
import sys

_TOKEN = re.compile(r"\s*(v\d+|[a-zA-Z]\w*|\*|◇|\(|\))")


def parse_term(text: str):
    toks = []
    i = 0
    text = text.strip()
    while i < len(text):
        m = _TOKEN.match(text, i)
        if not m:
            raise ValueError(f"cannot read {text[i:i + 12]!r}")
        toks.append(m.group(1))
        i = m.end()
    pos = [0]

    def atom():
        tok = toks[pos[0]]
        pos[0] += 1
        if tok == "(":
            node = expr()
            if toks[pos[0]] != ")":
                raise ValueError("missing )")
            pos[0] += 1
            return node
        if tok in ("*", "◇", ")"):
            raise ValueError(f"unexpected {tok}")
        return tok

    def expr():
        node = atom()
        while pos[0] < len(toks) and toks[pos[0]] in ("*", "◇"):
            pos[0] += 1
            node = ["*", node, atom()]
        return node

    node = expr()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens")
    return node


def is_v(t) -> bool:
    return isinstance(t, str)


def names(t, acc: list) -> list:
    if is_v(t):
        if t not in acc:
            acc.append(t)
    else:
        names(t[1], acc)
        names(t[2], acc)
    return acc


def same(a, b) -> bool:
    if is_v(a) or is_v(b):
        return a == b
    return same(a[1], b[1]) and same(a[2], b[2])


def inst(t, sub: dict):
    if is_v(t):
        if t not in sub:
            raise KeyError(t)
        return sub[t]
    return ["*", inst(t[1], sub), inst(t[2], sub)]


def get(t, pos: str):
    for c in pos:
        if is_v(t):
            raise ValueError("position below a variable")
        t = t[1] if c == "0" else t[2]
    return t


def put(t, pos: str, u):
    if pos == "":
        return u
    if is_v(t):
        raise ValueError("position below a variable")
    if pos[0] == "0":
        return ["*", put(t[1], pos[1:], u), t[2]]
    return ["*", t[1], put(t[2], pos[1:], u)]


def swap_all(t, f, hole):
    if same(t, f):
        return hole
    if is_v(t):
        return t
    return ["*", swap_all(t[1], f, hole), swap_all(t[2], f, hole)]


def renaming_of(pairs) -> bool:
    """True when one bijective renaming of variables maps every left term of the pairs onto its right term"""
    fwd, bwd = {}, {}

    def go(a, b) -> bool:
        if is_v(a) and is_v(b):
            if fwd.setdefault(a, b) != b or bwd.setdefault(b, a) != a:
                return False
            return True
        if is_v(a) or is_v(b):
            return False
        return go(a[1], b[1]) and go(a[2], b[2])
    return all(go(a, b) for a, b in pairs)


def check(proof: dict, law_text: str) -> tuple:
    """(True, 'ok') or (False, reason)"""
    lt, rt = law_text.split("=")
    law = (parse_term(lt), parse_term(rt))
    if not is_v(law[0]):
        return False, "the law is not of the form x = t"
    done = {}
    last = -1
    for rec in proof["eqs"]:
        i = rec["id"]
        if not isinstance(i, int) or i <= last:
            return False, f"ids must increase ({i})"
        last = i
        lhs, rhs = parse_term(rec["lhs"]), parse_term(rec["rhs"])
        j = rec["just"]
        rule = j.get("rule")
        if rule == "ax":
            if not (renaming_of([(law[0], lhs), (law[1], rhs)]) or renaming_of([(law[0], rhs), (law[1], lhs)])):
                return False, f"eq {i}: not the law"
        elif rule == "chain":
            cur = lhs
            for k, st in enumerate(j["steps"]):
                e = done.get(st["eq"])
                if e is None:
                    return False, f"eq {i} step {k}: reference to {st['eq']} which is not an earlier accepted equation"
                a, b = (e[0], e[1]) if st["dir"] == 1 else (e[1], e[0]) if st["dir"] == -1 else (None, None)
                if a is None:
                    return False, f"eq {i} step {k}: bad direction"
                sub = {x: parse_term(v) for x, v in st["sub"].items()}
                try:
                    want = inst(a, sub)
                    put_in = inst(b, sub)
                    here = get(cur, st["pos"])
                except (KeyError, ValueError) as ex:
                    return False, f"eq {i} step {k}: {ex!r}"
                if not same(here, want):
                    return False, f"eq {i} step {k}: the subterm at {st['pos']!r} is not the instance"
                cur = put(cur, st["pos"], put_in)
            if not same(cur, rhs):
                return False, f"eq {i}: the chain does not end at the rhs"
        elif rule == "fininv":
            p = done.get(j["parent"])
            if p is None:
                return False, f"eq {i}: parent {j['parent']} is not an earlier accepted equation"
            v, R = (p[0], p[1]) if j["vside"] == "lhs" else (p[1], p[0]) if j["vside"] == "rhs" else (None, None)
            if v is None or not is_v(v):
                return False, f"eq {i}: the parent's side {j['vside']} is not a variable"
            f = parse_term(j["f"])
            hole = "#hole"
            G = swap_all(R, f, hole)
            if v in names(G, []):
                return False, f"eq {i}: the variable occurs outside the occurrences of f"
            want_l = inst(f, {**{x: x for x in names(f, [])}, v: inst(G, {**{x: x for x in names(G, [])}, hole: v})})
            if not renaming_of([(want_l, lhs), (v, rhs)]):
                return False, f"eq {i}: not the FININV conclusion"
        else:
            return False, f"eq {i}: unknown rule {rule!r}"
        done[i] = (lhs, rhs)
    fin = done.get(proof["final"])
    if fin is None:
        return False, "the final equation is not accepted"
    l, r = fin
    if not ((is_v(l) and l not in names(r, [])) or (is_v(r) and r not in names(l, []))):
        return False, "the final equation does not collapse"
    return True, "ok"


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("proof")
    ap.add_argument("--law", required=True)
    a = ap.parse_args()
    pr = json.loads(open(a.proof, encoding="utf-8").read())
    pr = pr.get("proof", pr)
    ok, why = check(pr, a.law)
    print("ACCEPT" if ok else "REJECT", why)
    sys.exit(0 if ok else 1)
