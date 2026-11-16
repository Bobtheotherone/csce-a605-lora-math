"""Tests of p8/linmodel.py (linear magma models over Z[B], the polycyclic ring P2 and Z[t]).  No target law is used."""
import itertools
import random

from p8.linmodel import (CONTROLS, Ring, augment, candidates, holds_mono, int_pairs, law_holds, law_leaves, pmul,
                         search, shadow, term_coeffs)
from protected.phase5.terms5 import parse_law

P1, P2, ZT = Ring("P1"), Ring("P2"), Ring("Zt")
S, T = {((0,), ()): 1}, {((), (0,)): 1}
X1, X2, Y1, Y2 = {((0,), ()): 1}, {((1,), ()): 1}, {((), (0,)): 1}, {((), (1,)): 1}


def act_p1(m, v):
    """S^i T^j on a finitely supported sequence {index: value}: e_n -> e_{n-j+i} if n >= j else 0."""
    i, j = len(m[0]), len(m[1])
    return {n - j + i: c for n, c in v.items() if n >= j}


def act_p2(m, v):
    """X_al Y_be on {index: value}, indices = binary words (tuples), e_w -> e_{al + rest} if w = reversed(be) + rest."""
    al, be = m
    pre = tuple(reversed(be))
    return {al + w[len(pre):]: c for w, c in v.items() if w[:len(pre)] == pre}


def test_relations():
    assert P1.mul(T, S) == P1.one and P1.mul(S, T) != P1.one            # one-sided inverse only
    assert P1.mul(S, T) == {((0,), (0,)): 1}
    assert P2.mul(Y1, X1) == P2.one and P2.mul(Y2, X2) == P2.one
    assert P2.mul(Y1, X2) == {} and P2.mul(Y2, X1) == {}
    assert ZT.mul({1: 1, 0: 1}, {1: 1, 0: -1}) == {2: 1, 0: -1}


def test_associative_and_faithful_action():
    rng = random.Random(8)
    for R, act, n in ((P1, act_p1, 1), (P2, act_p2, 2)):
        mons = R.monomials(3)
        for _ in range(400):
            m1, m2, m3 = (rng.choice(mons) for _ in range(3))
            l = pmul(m1, m2)
            l = None if l is None else pmul(l, m3)
            r = pmul(m2, m3)
            r = None if r is None else pmul(m1, r)
            assert l == r
            # the product acts as the composition (m1 after m2) on basis vectors
            for _ in range(4):
                if n == 1:
                    v = {rng.randrange(6): 1}
                else:
                    v = {tuple(rng.randrange(2) for _ in range(rng.randrange(5))): 1}
                comp = act(m1, act(m2, v))
                p = pmul(m1, m2)
                assert comp == ({} if p is None else act(p, v))


def test_controls_exact_counts():
    # C1: a = -1, b any signed monomial; C2 mirrored; C3: a = b = -1 only.
    n1, n2 = 2 * len(P1.monomials(3)), 2 * len(P2.monomials(3))
    assert (n1, n2) == (20, 98)
    for R, n in ((P1, n1), (P2, n2)):
        for pf in (True, False):
            assert search(parse_law(CONTROLS["C1"]), R, 3, 1, prefilter=pf)["n_hits"] == n
            assert search(parse_law(CONTROLS["C2"]), R, 3, 1, prefilter=pf)["n_hits"] == n
            assert search(parse_law(CONTROLS["C3"]), R, 3, 1, prefilter=pf)["n_hits"] == 1
    r = search(parse_law(CONTROLS["C4"]), P1, 1, 2)                      # x = x*x needs a + b = 1
    assert r["n_hits"] > 0
    assert search(parse_law(CONTROLS["C4"]), P1, 3, 1)["n_hits"] == 0


def test_fast_path_equals_general():
    rng = random.Random(5)
    laws = [parse_law(s) for s in list(CONTROLS.values()) + ["x = (y*(x*y))*(x*z)", "x = y*((x*y)*x)",
                                                             "x*y = (y*x)*x"]]
    for R in (P1, P2, ZT):
        mons = R.monomials(2)
        for law in laws:
            lv = law_leaves(law)
            for _ in range(300):
                ma, mb, sa, sb = rng.choice(mons), rng.choice(mons), rng.choice((1, -1)), rng.choice((1, -1))
                assert holds_mono(lv, sa, ma, sb, mb, R) == law_holds(law, {ma: sa}, {mb: sb}, R)


def test_prefilter_is_exact_on_p1():
    for s in list(CONTROLS.values()) + ["x = (y*(x*y))*(x*z)", "x = (x*x)*(x*x)"]:
        law = parse_law(s)
        for level, maxlen in ((1, 3), (2, 1)):
            a = search(law, P1, maxlen, level, prefilter=True)
            b = search(law, P1, maxlen, level, prefilter=False)
            assert a["n_hits"] == b["n_hits"] and a["tested"] <= b["tested"]


def test_obstruction_every_p1_or_zt_hit_has_a_finite_shadow():
    """A hit over Z[B] or Z[t] maps (S, T, t -> 1) to an integer linear model, hence to one on Z/2."""
    for s in list(CONTROLS.values()) + ["x = (y*(x*y))*(x*z)", "x = (x*x)*(x*x)"]:
        law = parse_law(s)
        for R in (P1, ZT):
            cands = candidates(R, 1, 2)
            for a, b in itertools.product(cands, cands):
                if law_holds(law, a, b, R):
                    assert (augment(a), augment(b)) in int_pairs(law, range(-2, 3))
                    assert (augment(a) % 2, augment(b) % 2) in shadow(law, (2,))[2]


def test_model_on_sequences_matches_ring_identity():
    """A P1 hit really is a model on finitely supported sequences: evaluate both sides on random vectors."""
    rng = random.Random(3)
    law = parse_law(CONTROLS["C1"])
    a, b = {((), ()): -1}, {((0,), ()): 1}                                # a = -1, b = S
    assert law_holds(law, a, b, P1)

    def lin(u, v):
        out = {}
        for m, c in u.items():
            for n, x in act_p1(m, v).items():
                out[n] = out.get(n, 0) + c * x
        return {n: x for n, x in out.items() if x}

    def op(x, y):
        out = dict(lin(a, x))
        for n, v in lin(b, y).items():
            out[n] = out.get(n, 0) + v
        return {n: v for n, v in out.items() if v}

    def ev(t, env):
        return env[t] if isinstance(t, int) else op(ev(t[0], env), ev(t[1], env))

    for _ in range(50):
        env = {v: {n: rng.randrange(-3, 4) for n in range(4) if rng.random() < .7} for v in range(2)}
        env = {v: {n: x for n, x in d.items() if x} for v, d in env.items()}
        assert ev(law[0], env) == ev(law[1], env)
    assert set(term_coeffs(law[1], a, b, P1)) == {0}
