"""p9.ccheck: ground congruence closure; the second, independent checker of an implication certificate.

A certificate (the format of p9.implies) is
    {"U": "u0 = <term over u0, u1, ...>",  "L": "x = <term over x, y, ...>",  "instances": [{"u0": "<ground term>", ...}]}
and claims: the listed substitution instances of the law U, taken as ground equations, imply the law L with its
variables read as constants.  Then U |= L, because every instance of a law holds wherever the law holds.

entails(cert) builds every instance from the text of U itself, closes the equations under congruence (union-find and
a signature table, to a fixed point) and answers whether the two sides of L fell into one class.  It imports nothing
from the lab and nothing from z3; its parser is its own.  (Claude, lab agent, 2026-11-30.)

  python -m p9.ccheck <certificate.json>          prints True or False
"""
from __future__ import annotations

import json
import sys


def parse(s):
    """name | ( term ) | term * term  (left associative).  Returns nested 2-tuples with names (str) at the leaves."""
    toks, i = [], 0
    while i < len(s):
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch in "()*":
            toks.append(ch)
            i += 1
        elif ch.isalnum() or ch in "_!":
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in "_!"):
                j += 1
            toks.append(s[i:j])
            i = j
        else:
            raise ValueError(f"unexpected character {ch!r}")
    pos = [0]

    def atom():
        if pos[0] >= len(toks):
            raise ValueError("unexpected end")
        t = toks[pos[0]]
        pos[0] += 1
        if t == "(":
            e = expr()
            if pos[0] >= len(toks) or toks[pos[0]] != ")":
                raise ValueError("missing )")
            pos[0] += 1
            return e
        if t in ")*":
            raise ValueError("unexpected " + t)
        return t

    def expr():
        e = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            e = (e, atom())
        return e
    e = expr()
    if pos[0] != len(toks):
        raise ValueError("trailing text")
    return e


def _law(text):
    lhs, rhs = text.split("=")
    lhs = lhs.strip()
    if not lhs or not all(c.isalnum() or c == "_" for c in lhs):
        raise ValueError("the left side of a law must be a variable")
    return lhs, parse(rhs)


def _subst(t, env):
    if isinstance(t, str):
        return env[t] if t in env else t
    return (_subst(t[0], env), _subst(t[1], env))


class Closure:
    def __init__(self):
        self.ids = {}
        self.kids = []
        self.parent = []

    def node(self, t):
        stack, out = [(t, False)], []
        while stack:                                      # iterative: instance terms can be deep
            u, ready = stack.pop()
            if isinstance(u, str):
                out.append(self._intern(u))
            elif ready:
                b = out.pop()
                a = out.pop()
                out.append(self._intern((a, b)))
            else:
                stack.append((u, True))
                stack.append((u[1], False))
                stack.append((u[0], False))
        return out[0]

    def _intern(self, key):
        i = self.ids.get(key)
        if i is None:
            i = len(self.parent)
            self.ids[key] = i
            self.parent.append(i)
            self.kids.append(key if isinstance(key, tuple) else None)
        return i

    def find(self, i):
        r = i
        while self.parent[r] != r:
            r = self.parent[r]
        while self.parent[i] != r:
            self.parent[i], i = r, self.parent[i]
        return r

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.parent[a] = b

    def close(self):
        changed = True
        while changed:
            changed = False
            sig = {}
            for i, k in enumerate(self.kids):
                if k is None:
                    continue
                s = (self.find(k[0]), self.find(k[1]))
                j = sig.get(s)
                if j is None:
                    sig[s] = i
                elif self.find(i) != self.find(j):
                    self.union(i, j)
                    changed = True


def entails(cert, skip=()) -> bool:
    """True iff the instances (without those whose index is in skip) imply L by congruence closure."""
    ul, ur = _law(cert["U"])
    cc = Closure()
    for k, row in enumerate(cert["instances"]):
        if k in skip:
            continue
        env = {name: parse(text) for name, text in row.items()}
        if ul not in env:
            raise ValueError("an instance does not give the left variable of U")
        cc.union(cc.node(env[ul]), cc.node(_subst(ur, env)))
    ll, lr = _law(cert["L"])
    a, b = cc.node(ll), cc.node(lr)
    cc.close()
    return cc.find(a) == cc.find(b)


if __name__ == "__main__":
    print(entails(json.load(open(sys.argv[1]))))
