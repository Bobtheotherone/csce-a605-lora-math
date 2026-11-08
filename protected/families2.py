"""PROTECTED (phase 2). Six new finite theory families for the certified-repair benchmark (paper Def. 6.3).

Same contract as families.py: ALL structures of a finite universe are enumerated, so certificates are exhaustive
model checks over that universe (status [E]; entailment |=_U for the stated universe only, paper T2.5).
In-family (search/select/sealed/fresh):  BOOL3, SET12, MAT2F3, PERM5.
Held-out transfer families (t-pools only, never trained on in phase 2):  TERN5 (near: word vocabulary, cf. WORD8),
PART16 (far: integer partitions, no analogous training family).
Each family's axiom coincides with one of its properties (checked in test_protected2.py).
"""
from __future__ import annotations

import itertools
import math

import numpy as np

from .families import Family, Prop


# ------------------------------------------------------------------ Boolean functions of 3 variables
def _bool3() -> Family:
    xs = list(itertools.product((0, 1), repeat=3))
    ix = {x: i for i, x in enumerate(xs)}
    S = list(itertools.product((0, 1), repeat=8))
    leq = [(ix[x], ix[y]) for x in xs for y in xs if all(a <= b for a, b in zip(x, y))]
    affine = {tuple((sum(a * v for a, v in zip(av, x)) + c) % 2 for x in xs)
              for av in itertools.product((0, 1), repeat=3) for c in (0, 1)}
    thresh = {tuple(int(sum(w * v for w, v in zip(wv, x)) >= t) for x in xs)
              for wv in itertools.product(range(-3, 4), repeat=3) for t in range(-9, 11)}

    def flip(x, k):
        return tuple(v ^ (1 if j == k else 0) for j, v in enumerate(x))

    def depends(f, k):
        return any(f[ix[x]] != f[ix[flip(x, k)]] for x in xs)

    props = [
        Prop("bconst", "constant", lambda f: len(set(f)) == 1),
        Prop("bbal", "balanced (exactly four inputs give 1)", lambda f: sum(f) == 4),
        Prop("bmono", "monotone (raising an input from 0 to 1 never lowers the output)",
             lambda f: all(f[i] <= f[j] for i, j in leq)),
        Prop("baff", "affine over GF(2) (a XOR of some inputs, possibly negated)", lambda f: tuple(f) in affine),
        Prop("bsdual", "self-dual (negating all inputs negates the output)",
             lambda f: all(f[ix[tuple(1 - v for v in x)]] == 1 - f[ix[x]] for x in xs)),
        Prop("bsym", "symmetric (the output depends only on how many inputs are 1)",
             lambda f: all(f[ix[x]] == f[ix[y]] for x in xs for y in xs if sum(x) == sum(y))),
        Prop("bz", "0-preserving (f(000) = 0)", lambda f: f[ix[(0, 0, 0)]] == 0),
        Prop("bo", "1-preserving (f(111) = 1)", lambda f: f[ix[(1, 1, 1)]] == 1),
        Prop("bdep1", "dependent on its first input", lambda f: depends(f, 0)),
        Prop("bdepall", "dependent on all three inputs", lambda f: all(depends(f, k) for k in range(3))),
        Prop("bthr", "a threshold function (1 iff a weighted sum of the inputs reaches a threshold)",
             lambda f: tuple(f) in thresh),
        Prop("bone", "true on exactly one input", lambda f: sum(f) == 1),
        Prop("bodd", "true on an odd number of inputs", lambda f: sum(f) % 2 == 1),
    ]

    def render(f):
        return "f = [" + ", ".join(f"{x[0]}{x[1]}{x[2]}->{f[i]}" for i, x in enumerate(xs)) + "]"

    axioms = {"zp": ("only functions with f(000) = 0 are considered", lambda f: f[ix[(0, 0, 0)]] == 0)}
    return Family("BOOL3", "Boolean functions f of three inputs (inputs written x1x2x3)", S, props, render, axioms)


# ------------------------------------------------------------------ subsets of Z/12
def _set12() -> Family:
    n = 12
    S = [frozenset(i for i in range(n) if m >> i & 1) for m in range(1 << n)]

    def ap3(s):
        return any((a + d) % n in s and (a + 2 * d) % n in s for a in s for d in range(1, n) if (2 * d) % n != 0)

    def interval(s):
        if len(s) in (0, n):
            return True
        return any(s == frozenset((a + j) % n for j in range(len(s))) for a in range(n))

    props = [
        Prop("s0", "containing 0", lambda s: 0 in s),
        Prop("ssym", "symmetric (s in S implies -s in S)", lambda s: all((-a) % n in s for a in s)),
        Prop("ssf", "sum-free (no a, b in S with a + b in S)", lambda s: not any((a + b) % n in s for a in s for b in s)),
        Prop("ssub", "a subgroup of Z/12", lambda s: len(s) > 0 and all((a + b) % n in s for a in s for b in s)),
        Prop("ssmall", "of size at most 3", lambda s: len(s) <= 3),
        Prop("seven", "of even size", lambda s: len(s) % 2 == 0),
        Prop("sap", "containing a 3-term arithmetic progression of distinct elements", ap3),
        Prop("sper", "periodic (S + k = S for some k not 0)",
             lambda s: any(all((a + k) % n in s for a in s) for k in range(1, n))),
        Prop("sgen", "containing a generator of Z/12 (an element coprime to 12)",
             lambda s: any(math.gcd(a, n) == 1 for a in s)),
        Prop("sempty", "empty", lambda s: len(s) == 0),
        Prop("shaseven", "containing an even element", lambda s: any(a % 2 == 0 for a in s)),
        Prop("sint", "a cyclic interval (consecutive residues)", interval),
        Prop("sbig", "of size more than 6", lambda s: len(s) > 6),
    ]

    def render(s):
        return "S = {" + ", ".join(str(a) for a in sorted(s)) + "}"

    axioms = {"sym": ("only symmetric sets (S = -S) are considered", lambda s: all((-a) % n in s for a in s))}
    return Family("SET12", "subsets S of Z/12 (the integers mod 12)", S, props, render, axioms)


# ------------------------------------------------------------------ 2x2 matrices over F3
def _mat2f3() -> Family:
    S = list(itertools.product(range(3), repeat=4))          # (a, b, c, d) = [[a, b], [c, d]]

    def mul(X, Y):
        a, b, c, d = X
        e, f, g, h = Y
        return ((a * e + b * g) % 3, (a * f + b * h) % 3, (c * e + d * g) % 3, (c * f + d * h) % 3)

    I, Z = (1, 0, 0, 1), (0, 0, 0, 0)

    def det(A):
        return (A[0] * A[3] - A[1] * A[2]) % 3

    props = [
        Prop("minv", "invertible", lambda A: det(A) != 0),
        Prop("msym", "symmetric", lambda A: A[1] == A[2]),
        Prop("mdiag", "diagonal", lambda A: A[1] == 0 and A[2] == 0),
        Prop("mscal", "a scalar matrix", lambda A: A[1] == 0 and A[2] == 0 and A[0] == A[3]),
        Prop("mnil", "nilpotent (A^2 = 0)", lambda A: mul(A, A) == Z),
        Prop("midem", "idempotent (A^2 = A)", lambda A: mul(A, A) == A),
        Prop("minvol", "an involution (A^2 = I)", lambda A: mul(A, A) == I),
        Prop("mtr0", "of trace 0", lambda A: (A[0] + A[3]) % 3 == 0),
        Prop("mdet1", "of determinant 1", lambda A: det(A) == 1),
        Prop("mup", "upper triangular", lambda A: A[2] == 0),
        Prop("meig1", "having eigenvalue 1 (det(A - I) = 0)", lambda A: ((A[0] - 1) * (A[3] - 1) - A[1] * A[2]) % 3 == 0),
        Prop("morth", "orthogonal (A^T A = I)", lambda A: mul((A[0], A[2], A[1], A[3]), A) == I),
        Prop("mzero", "the zero matrix", lambda A: A == Z),
    ]

    def render(A):
        return f"A = [[{A[0]}, {A[1]}], [{A[2]}, {A[3]}]] over F3"

    axioms = {"inv": ("only invertible matrices are considered", lambda A: det(A) != 0)}
    return Family("MAT2F3", "2x2 matrices A over the field F3 = {0, 1, 2}", S, props, render, axioms)


# ------------------------------------------------------------------ permutations of {0..4}
def _perm5() -> Family:
    S = list(itertools.permutations(range(5)))
    ident = tuple(range(5))
    t01 = (1, 0, 2, 3, 4)

    def comp(p, q):
        return tuple(p[q[i]] for i in range(5))

    def cycles(p):
        seen, out = set(), []
        for s in range(5):
            if s in seen:
                continue
            c, x = [], s
            while x not in seen:
                seen.add(x)
                c.append(x)
                x = p[x]
            out.append(c)
        return out

    def order(p):
        o = 1
        for c in cycles(p):
            o = o * len(c) // math.gcd(o, len(c))
        return o

    def even(p):
        return sum(len(c) - 1 for c in cycles(p)) % 2 == 0

    props = [
        Prop("pid", "the identity", lambda p: p == ident),
        Prop("pinv", "an involution (p o p = identity)", lambda p: comp(p, p) == ident),
        Prop("peven", "even", even),
        Prop("pfix", "having a fixed point", lambda p: any(p[i] == i for i in range(5))),
        Prop("p5c", "a single 5-cycle", lambda p: [len(c) for c in cycles(p)] == [5]),
        Prop("po3", "of order 3", lambda p: order(p) == 3),
        Prop("po6", "of order 6", lambda p: order(p) == 6),
        Prop("p2c", "containing a 2-cycle", lambda p: any(len(c) == 2 for c in cycles(p))),
        Prop("pcomm", "commuting with the transposition (0 1)", lambda p: comp(p, t01) == comp(t01, p)),
        Prop("pfix0", "fixing 0", lambda p: p[0] == 0),
        Prop("p1fix", "having exactly one fixed point", lambda p: sum(p[i] == i for i in range(5)) == 1),
        Prop("p01", "mapping 0 to 1", lambda p: p[0] == 1),
        Prop("po4", "of order 4", lambda p: order(p) == 4),
    ]

    def render(p):
        cs = [c for c in cycles(p) if len(c) > 1]
        return "p = " + ("identity" if not cs else "".join("(" + " ".join(map(str, c)) + ")" for c in cs))

    axioms = {"even": ("only even permutations are considered", even)}
    return Family("PERM5", "permutations p of {0,1,2,3,4} (cycle notation)", S, props, render, axioms)


# ------------------------------------------------------------------ ternary words (held-out, near transfer)
def _tern5() -> Family:
    S = ["".join(w) for w in itertools.product("abc", repeat=5)]
    props = [
        Prop("tpal", "a palindrome", lambda w: w == w[::-1]),
        Prop("tsa", "starting with a", lambda w: w[0] == "a"),
        Prop("tec", "ending with c", lambda w: w[-1] == "c"),
        Prop("tall", "using all three letters", lambda w: set(w) == {"a", "b", "c"}),
        Prop("taa", "containing aa", lambda w: "aa" in w),
        Prop("tnoeq", "without two equal neighbours", lambda w: all(w[i] != w[i + 1] for i in range(4))),
        Prop("tsort", "sorted (letters in alphabetical order)", lambda w: list(w) == sorted(w)),
        Prop("tab", "containing more a's than b's", lambda w: w.count("a") > w.count("b")),
        Prop("tper", "periodic with period 2", lambda w: all(w[i] == w[i + 2] for i in range(3))),
        Prop("tabc", "containing abc", lambda w: "abc" in w),
        Prop("tfl", "with the same first and last letter", lambda w: w[0] == w[-1]),
        Prop("t1c", "containing exactly one c", lambda w: w.count("c") == 1),
        Prop("tconst", "constant (one letter repeated)", lambda w: len(set(w)) == 1),
    ]
    axioms = {"pal": ("only palindromes are considered", lambda w: w == w[::-1])}
    return Family("TERN5", "words of length 5 over the letters a, b, c", S, props, lambda w: f"w = {w}", axioms)


# ------------------------------------------------------------------ integer partitions (held-out, far transfer)
def _part16() -> Family:
    def parts(n, m=None):
        m = n if m is None else m
        if n == 0:
            yield ()
            return
        for k in range(min(n, m), 0, -1):
            for rest in parts(n - k, k):
                yield (k,) + rest

    S = [(n, p) for n in range(1, 17) for p in parts(n)]

    def conj(p):
        return tuple(sum(1 for x in p if x > i) for i in range(p[0]))

    def is_prime(n):
        return n >= 2 and all(n % d for d in range(2, int(math.isqrt(n)) + 1))

    props = [
        Prop("qdist", "with all parts distinct", lambda s: len(set(s[1])) == len(s[1])),
        Prop("qodd", "with all parts odd", lambda s: all(x % 2 for x in s[1])),
        Prop("qself", "self-conjugate", lambda s: conj(s[1]) == s[1]),
        Prop("q1", "containing a part equal to 1", lambda s: 1 in s[1]),
        Prop("qevenk", "with an even number of parts", lambda s: len(s[1]) % 2 == 0),
        Prop("qmax3", "with largest part at most 3", lambda s: s[1][0] <= 3),
        Prop("qrect", "with all parts equal", lambda s: len(set(s[1])) == 1),
        Prop("qprime", "of a prime number n", lambda s: is_prime(s[0])),
        Prop("qeven", "of an even number n", lambda s: s[0] % 2 == 0),
        Prop("q2", "with at most two parts", lambda s: len(s[1]) <= 2),
        Prop("qwide", "with largest part greater than the number of parts", lambda s: s[1][0] > len(s[1])),
        Prop("qpow2", "with all parts powers of 2", lambda s: all(x & (x - 1) == 0 for x in s[1])),
        Prop("qone", "with exactly one part", lambda s: len(s[1]) == 1),
    ]

    def render(s):
        return f"{s[0]} = " + " + ".join(map(str, s[1]))

    axioms = {"even": ("only partitions of even numbers n are considered", lambda s: s[0] % 2 == 0)}
    return Family("PART16", "integer partitions of n for 1 <= n <= 16 (parts in non-increasing order)", S, props,
                  render, axioms)


def build_families2() -> dict:
    fams = [_bool3(), _set12(), _mat2f3(), _perm5(), _tern5(), _part16()]
    return {f.name: f for f in fams}


INFAMILY2 = ["BOOL3", "SET12", "MAT2F3", "PERM5"]
TRANSFER2 = ["TERN5", "PART16"]        # near / far
