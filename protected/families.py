"""PROTECTED. Finite theory families for the certified-repair benchmark (paper Sec. 6, Def. 6.3).

A family enumerates ALL structures of a finite universe (so exhaustive model checking is complete for
that universe: certificates are exact, status [E], entailment is |=_U for the stated universe only),
a vocabulary of named properties, optional theory axioms (subclasses), and a text renderer.
"""
from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from typing import Callable, List, Sequence

import numpy as np


@dataclass
class Prop:
    key: str
    text: str            # natural-language name used in prompts
    fn: Callable         # structure -> bool


@dataclass
class Family:
    name: str
    universe_text: str   # e.g. "binary relations R on the set {0,1,2}"
    structures: List     # all structures
    props: List[Prop]
    render: Callable     # structure -> str
    axioms: dict = field(default_factory=dict)  # axiom key -> (text, fn)

    def truth_table(self) -> np.ndarray:
        return np.array([[bool(p.fn(s)) for p in self.props] for s in self.structures], dtype=bool)

    def axiom_mask(self, axiom: str | None) -> np.ndarray:
        if axiom is None:
            return np.ones(len(self.structures), dtype=bool)
        fn = self.axioms[axiom][1]
        return np.array([bool(fn(s)) for s in self.structures], dtype=bool)


# ------------------------------------------------------------------ relations on [n]
def _rel_family(n: int) -> Family:
    idx = [(i, j) for i in range(n) for j in range(n)]
    S = []
    for bits in itertools.product((0, 1), repeat=n * n):
        R = np.array(bits, dtype=bool).reshape(n, n)
        S.append(R)
    I = np.eye(n, dtype=bool)

    def trans(R):
        return not np.any((R.astype(int) @ R.astype(int) > 0) & ~R)

    def euclid(R):
        return all((not (R[x, y] and R[x, z])) or R[y, z] for x in range(n) for y in range(n) for z in range(n))

    props = [
        Prop("refl", "reflexive", lambda R: bool(np.all(np.diag(R)))),
        Prop("irrefl", "irreflexive", lambda R: not np.any(np.diag(R))),
        Prop("sym", "symmetric", lambda R: bool(np.array_equal(R, R.T))),
        Prop("antisym", "antisymmetric", lambda R: not np.any(R & R.T & ~I)),
        Prop("trans", "transitive", trans),
        Prop("total", "total (any two elements are related in some direction)", lambda R: bool(np.all(R | R.T))),
        Prop("serial", "serial (every element relates to something)", lambda R: bool(np.all(R.any(axis=1)))),
        Prop("func", "functional (every element relates to at most one element)", lambda R: bool(np.all(R.sum(axis=1) <= 1))),
        Prop("injr", "injective (every element is related to by at most one element)", lambda R: bool(np.all(R.sum(axis=0) <= 1))),
        Prop("surjr", "surjective (every element is related to by something)", lambda R: bool(np.all(R.any(axis=0)))),
        Prop("empty", "empty", lambda R: not R.any()),
        Prop("euclid", "euclidean", euclid),
        Prop("loop", "has a loop (some element relates to itself)", lambda R: bool(np.any(np.diag(R)))),
    ]

    def render(R):
        pairs = [f"({i},{j})" for i, j in idx if R[i, j]]
        return "R = {" + ", ".join(pairs) + "}"

    axioms = {"sym": ("every relation considered is symmetric", lambda R: bool(np.array_equal(R, R.T)))}
    return Family(f"REL{n}", f"binary relations R on the set {{{','.join(map(str, range(n)))}}}", S, props, render, axioms)


# ------------------------------------------------------------------ functions [n] -> [n]
def _fun_family(n: int) -> Family:
    S = list(itertools.product(range(n), repeat=n))

    def comp(f, g):
        return tuple(f[g[x]] for x in range(n))

    def iterate(f, k):
        g = tuple(range(n))
        for _ in range(k):
            g = comp(f, g)
        return g

    props = [
        Prop("inj", "injective", lambda f: len(set(f)) == n),
        Prop("surj", "surjective", lambda f: set(f) == set(range(n))),
        Prop("idem", "idempotent (f(f(x)) = f(x))", lambda f: comp(f, f) == f),
        Prop("invol", "an involution (f(f(x)) = x)", lambda f: comp(f, f) == tuple(range(n))),
        Prop("const", "constant", lambda f: len(set(f)) == 1),
        Prop("ident", "the identity", lambda f: f == tuple(range(n))),
        Prop("fp", "has a fixed point", lambda f: any(f[x] == x for x in range(n))),
        Prop("small", "has image of size at most 2", lambda f: len(set(f)) <= 2),
        Prop("mono", "monotone (x <= y implies f(x) <= f(y))", lambda f: all(f[x] <= f[y] for x in range(n) for y in range(x, n))),
        Prop("f0", "maps 0 to 0", lambda f: f[0] == 0),
        Prop("cyc2", "has a 2-cycle (x != y with f(x) = y and f(y) = x)", lambda f: any(f[x] != x and f[f[x]] == x for x in range(n))),
        Prop("evconst", "eventually constant (some iterate of f is constant)", lambda f: len(set(iterate(f, n))) == 1),
        Prop("decr", "non-increasing (f(x) <= x for every x)", lambda f: all(f[x] <= x for x in range(n))),
    ]

    def render(f):
        return "f = [" + ", ".join(f"{x}->{f[x]}" for x in range(n)) + "]"

    axioms = {"perm": ("every function considered is a bijection", lambda f: len(set(f)) == n)}
    return Family(f"FUN{n}", f"functions f from {{{','.join(map(str, range(n)))}}} to itself", S, props, render, axioms)


# ------------------------------------------------------------------ simple graphs on [n]
def _graph_family(n: int) -> Family:
    E = list(itertools.combinations(range(n), 2))
    S = [frozenset(e for e, b in zip(E, bits) if b) for bits in itertools.product((0, 1), repeat=len(E))]

    def adj(G):
        A = [[False] * n for _ in range(n)]
        for (u, v) in G:
            A[u][v] = A[v][u] = True
        return A

    def comps(G):
        A = adj(G)
        seen, cs = set(), 0
        for s in range(n):
            if s in seen:
                continue
            cs += 1
            stack = [s]
            seen.add(s)
            while stack:
                u = stack.pop()
                for v in range(n):
                    if A[u][v] and v not in seen:
                        seen.add(v)
                        stack.append(v)
        return cs

    def deg(G):
        d = [0] * n
        for (u, v) in G:
            d[u] += 1
            d[v] += 1
        return d

    def bipartite(G):
        A = adj(G)
        col = [-1] * n
        for s in range(n):
            if col[s] >= 0:
                continue
            col[s] = 0
            stack = [s]
            while stack:
                u = stack.pop()
                for v in range(n):
                    if A[u][v]:
                        if col[v] < 0:
                            col[v] = 1 - col[u]
                            stack.append(v)
                        elif col[v] == col[u]:
                            return False
        return True

    def triangle(G):
        A = adj(G)
        return any(A[a][b] and A[b][c] and A[a][c] for a, b, c in itertools.combinations(range(n), 3))

    def diam2(G):
        A = adj(G)
        for u in range(n):
            for v in range(u + 1, n):
                if not A[u][v] and not any(A[u][w] and A[w][v] for w in range(n)):
                    return False
        return True

    props = [
        Prop("conn", "connected", lambda G: comps(G) == 1),
        Prop("acyc", "acyclic (a forest)", lambda G: len(G) == n - comps(G)),
        Prop("tree", "a tree", lambda G: comps(G) == 1 and len(G) == n - 1),
        Prop("bip", "bipartite", bipartite),
        Prop("compl", "complete", lambda G: len(G) == len(E)),
        Prop("emptyg", "edgeless", lambda G: len(G) == 0),
        Prop("tri", "contains a triangle", triangle),
        Prop("iso", "has an isolated vertex", lambda G: 0 in deg(G)),
        Prop("reg", "regular", lambda G: len(set(deg(G))) == 1),
        Prop("even", "has all degrees even", lambda G: all(d % 2 == 0 for d in deg(G))),
        Prop("maxd2", "has maximum degree at most 2", lambda G: max(deg(G)) <= 2),
        Prop("leaf", "has a vertex of degree 1", lambda G: 1 in deg(G)),
        Prop("diam2", "has every two vertices at distance at most 2", diam2),
    ]

    def render(G):
        return "E = {" + ", ".join(f"{u}-{v}" for (u, v) in sorted(G)) + "}"

    axioms = {"conn": ("every graph considered is connected", lambda G: comps(G) == 1)}
    return Family(f"GRAPH{n}", f"simple undirected graphs on the vertices {{{','.join(map(str, range(n)))}}}", S, props, render, axioms)


# ------------------------------------------------------------------ endomorphisms x -> a x of Z/n, 2 <= n <= N
def _endo_family(N: int) -> Family:
    S = [(n, a) for n in range(2, N + 1) for a in range(n)]

    def is_prime(n):
        return n >= 2 and all(n % d for d in range(2, int(math.isqrt(n)) + 1))

    props = [
        Prop("einj", "injective", lambda s: math.gcd(s[1], s[0]) == 1),
        Prop("esurj", "surjective", lambda s: math.gcd(s[1], s[0]) == 1),
        Prop("zero", "the zero map", lambda s: s[1] == 0),
        Prop("eid", "the identity map", lambda s: s[1] == 1),
        Prop("eidem", "idempotent (a*a = a mod n)", lambda s: (s[1] * s[1]) % s[0] == s[1]),
        Prop("einvol", "an involution (a*a = 1 mod n)", lambda s: (s[1] * s[1]) % s[0] == 1 % s[0]),
        Prop("nprime", "defined on Z/n with n prime", lambda s: is_prime(s[0])),
        Prop("neven", "defined on Z/n with n even", lambda s: s[0] % 2 == 0),
        Prop("aeven", "given by an even multiplier a", lambda s: s[1] % 2 == 0),
        Prop("ker2", "has a kernel with exactly 2 elements", lambda s: math.gcd(s[1], s[0]) == 2),
        Prop("nilp", "nilpotent (some power of a is 0 mod n)", lambda s: pow(s[1], s[0], s[0]) == 0),
        Prop("fixnz", "fixes some nonzero element", lambda s: any((s[1] * x) % s[0] == x for x in range(1, s[0]))),
        Prop("sq", "given by a multiplier that is a square mod n", lambda s: any((y * y) % s[0] == s[1] for y in range(s[0]))),
    ]

    def render(s):
        return f"the map x -> {s[1]}x on Z/{s[0]}"

    axioms = {"prime": ("only maps on Z/n with n prime are considered", lambda s: is_prime(s[0]))}
    return Family(f"ENDO{N}", f"maps x -> a*x on Z/n (2 <= n <= {N}, 0 <= a < n)", S, props, render, axioms)


# ------------------------------------------------------------------ binary words of length n (held-out transfer family)
def _word_family(n: int) -> Family:
    S = ["".join(w) for w in itertools.product("01", repeat=n)]
    props = [
        Prop("pal", "a palindrome", lambda w: w == w[::-1]),
        Prop("st1", "starting with 1", lambda w: w[0] == "1"),
        Prop("en1", "ending with 1", lambda w: w[-1] == "1"),
        Prop("bal", "balanced (as many 0s as 1s)", lambda w: w.count("0") == w.count("1")),
        Prop("all0", "all zeros", lambda w: set(w) == {"0"}),
        Prop("all1", "all ones", lambda w: set(w) == {"1"}),
        Prop("c11", "containing 11", lambda w: "11" in w),
        Prop("c00", "containing 00", lambda w: "00" in w),
        Prop("sorted", "sorted (no 1 before a 0)", lambda w: "10" not in w),
        Prop("alt", "alternating (no two equal neighbours)", lambda w: "00" not in w and "11" not in w),
        Prop("per2", "periodic with period 2", lambda w: all(w[i] == w[i + 2] for i in range(len(w) - 2))),
        Prop("odd1", "containing an odd number of 1s", lambda w: w.count("1") % 2 == 1),
        Prop("maj1", "containing more 1s than 0s", lambda w: w.count("1") > w.count("0")),
    ]
    axioms = {"pal": ("only palindromes are considered", lambda w: w == w[::-1])}
    return Family(f"WORD{n}", f"binary words of length {n}", S, props, lambda w: f"w = {w}", axioms)


def build_families() -> dict:
    fams = [_rel_family(3), _fun_family(4), _graph_family(5), _endo_family(24), _word_family(8)]
    return {f.name: f for f in fams}


TRAIN_FAMILIES = ["REL3", "FUN4", "GRAPH5", "ENDO24"]   # search / select / sealed / fresh pools
TRANSFER_FAMILIES = ["WORD8"]                           # never in search or select (transfer track only)
