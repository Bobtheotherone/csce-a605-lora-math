"""Tests of p8/finmodel.py on small public laws (no target law, no GPU, no Lean run; a few seconds)."""
import itertools
import random

import numpy as np
import pytest

from p8 import finmodel as fm

XOR = [[0, 1], [1, 0]]
LEFT3 = [[i] * 3 for i in range(3)]


def test_checker_known_tables():
    assert fm.check_table(XOR, "x = (x*y)*y")["model"]
    assert fm.check_table(LEFT3, "x = x*y")["model"]
    r = fm.check_table(LEFT3, "x = y*x")
    assert not r["ok"] and r["violations"] == 6 and r["counterexample"] is not None
    x, y = r["counterexample"]
    assert LEFT3[y][x] != x
    one = fm.check_table([[0]], "x = y*x")
    assert one["ok"] and not one["nontrivial"] and not one["model"]


def test_checker_rejects_bad_tables():
    for bad in ([[0, 1]], [[0, 2], [1, 0]], [[0.5, 0], [0, 0]]):
        with pytest.raises(ValueError):
            fm.check_table(bad, "x = x*x")


def test_fast_and_slow_checkers_agree():
    rng = random.Random(1)
    laws = ["x = (y*x)*(x*z)", "x = ((x*y)*z)*(y*x)", "x*y = y*x", "x = (y*(x*y))*y", "x = x*((y*z)*(w*x))"]
    for _ in range(40):
        n = rng.randint(1, 4)
        t = [[rng.randrange(n) for _ in range(n)] for _ in range(n)]
        for law in laws:
            assert fm.check_table(t, law)["violations"] == fm.check_table_slow(t, law)
            assert fm.check_table(t, law, cap=5)["violations"] == fm.check_table_slow(t, law)   # chunked path


def test_exhaustive_counts():
    assert len(fm.exhaustive("x*y = y*x", 2)) == 8            # 2^3 commutative tables
    assert len(fm.exhaustive("x*y = y*x", 3)) == 3 ** 6
    assert len(fm.exhaustive("x = x*x", 2)) == 4              # idempotent: diagonal fixed
    assert fm.exhaustive("x = y", 2) == [] and fm.exhaustive("x = y*y", 3) == []
    for t in fm.exhaustive("x = (x*y)*y", 3):
        assert fm.check_table_slow(t, "x = (x*y)*y") == 0
    brute = [t for t in itertools.product(range(2), repeat=4)
             if fm.check_table_slow([list(t[:2]), list(t[2:])], "x = (x*y)*y") == 0]
    assert len(brute) == len(fm.exhaustive("x = (x*y)*y", 2))


def test_fields_are_fields():
    for q in (4, 8, 9):
        r = fm.ring_gf(q)
        add, mul = r["add"], r["mul"]
        e = range(q)
        assert all(add[0, x] == x and mul[1, x] == x and mul[0, x] == 0 for x in e)
        assert (add == add.T).all() and (mul == mul.T).all()
        assert all(any(mul[x, y] == 1 for y in e) for x in e if x)
        assert all(mul[mul[x, y], z] == mul[x, mul[y, z]] and mul[x, add[y, z]] == add[mul[x, y], mul[x, z]]
                   and add[add[x, y], z] == add[x, add[y, z]] for x in e for y in e for z in e)


def test_affine_family_is_exact():
    law = "x = (y*x)*(x*(z*y))"
    for ring in [fm.ring_zn(n) for n in (2, 3, 4, 5, 6)] + [fm.ring_gf(4)]:
        sols = set(fm.affine_models(law, ring))
        q = ring["q"]
        brute = {(a, b, c) for a in range(q) for b in range(q) for c in range(q)
                 if fm.check_table_slow(fm.affine_table(ring, a, b, c), law) == 0}
        assert sols == brute
    assert (1, 1, 0) in fm.affine_models("x = (x*y)*y", fm.ring_zn(2))
    rows = fm.structured_search("x = (x*y)*y", 12)
    assert rows and rows[0]["ring"] == "Z2"


def test_sls_finds_and_respects_trivial_laws():
    r = fm.sls("x = (x*y)*y", 4, seed=3, time_limit=3.0)
    assert r["found"] and fm.check_table_slow(r["table"], "x = (x*y)*y") == 0
    r = fm.sls("x = y*y", 3, seed=3, time_limit=0.3)           # implies x = y: no model of size 3
    assert not r["found"] and r["best_cost"] > 0
    assert fm.sls("x = (x*y)*y", 9, assign_cap=10)["skipped"]


def test_direct_product():
    p = fm.direct_product(XOR, LEFT3)
    assert len(p) == 6 and fm.check_table_slow(p, "x = (x*y)*y") == 0 and fm.check_table(p, "x = (x*y)*y")["model"]
    assert not fm.check_table(fm.direct_product(XOR, XOR), "x = x*y")["ok"]


def test_find_model_and_lean_text():
    m = fm.find_model("x = (x*y)*y", sls_secs=0.2)
    assert m and m["n"] == 2
    assert fm.find_model("x = y*y", sls_secs=0.2) is None
    src = fm.lean_certificate(XOR, "x = (x*y)*y")
    assert "def tbl : Nat := 6" in src and "∀ x y : Fin 2, x = (mul (mul x y) y)" in src
    assert "decide +kernel" in src and "sorry" not in src and "native_decide" not in src and "\nimport " not in src
    with pytest.raises(ValueError):
        fm.lean_certificate(XOR, "x = x*y")
    assert np.asarray(fm.affine_table(fm.ring_zn(2), 1, 1, 0)).tolist() == XOR
