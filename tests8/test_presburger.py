"""Tests of p8/presb.py (Presburger magmas).  Fast: no GPU, no Vampire; one Lean compile (skipped
when lean.exe is missing).  Uses only hand-written control laws, never a target."""
import os
import random
import shutil

import pytest

from p8 import presb as P
from protected.phase5 import terms5 as T

PARITY = (((("mod", 1, 0, 0, 2, 0),), (1, 0, 1, 1)), (None, (1, 0, -1, 1)))     # x+1 if x even else x-1
LEFT = ((None, (1, 0, 0, 1)),)                                                 # op(x, y) = x
OUT = os.path.join(P.LAB, "runs8", "agents", "presburger", "test_out")


def test_emitters_agree_python_z3():
    import z3
    rng = random.Random(1)
    ops = [op for fam in ("digit2", "digit3x", "two", "three", "digit3")
           for op in list(P.family(fam, seed=3, n_rand=40))[::97][:8]]
    assert len(ops) >= 20
    X, Y = z3.Ints("X Y")
    for op in ops:
        P.check_op(op)
        f, fz = P.op_fn(op), P.op_z3(op)
        for _ in range(12):
            a, b = rng.randint(-50, 50), rng.randint(-50, 50)
            got = z3.simplify(z3.substitute(fz(X, Y), (X, z3.IntVal(a)), (Y, z3.IntVal(b)))).as_long()
            assert got == f(a, b), (op, a, b)


def test_floor_division_negative():
    f = P.op_fn(((None, (1, 0, 0, 2)),))
    assert f(-3, 0) == -2 and f(3, 0) == 1 and f(-1, 7) == -1


def test_z3_valid_and_invalid():
    law = T.parse_law("x = (x*y)*z")
    assert P.z3_check(PARITY, law)["status"] == "valid"
    assert P.z3_check(LEFT, law)["status"] == "valid"
    bad = ((None, (1, 0, 1, 1)),)                                              # x + 1
    r = P.z3_check(bad, law)
    assert r["status"] == "invalid" and len(r["counterexample"]) == 3
    assert not P.pretest(P.op_fn(bad), P.law_fn(law), P.box_points(3))
    assert P.pretest(P.op_fn(PARITY), P.law_fn(law), P.box_points(3))


def test_pretest_is_only_bounded():
    # holds on the box [-12, 12] but not on Z: x if x <= 100 else x + 1, with the law x = x*x
    op = (((("le", 1, 0, -100),), (1, 0, 0, 1)), (None, (1, 0, 1, 1)))
    law = T.parse_law("x = x*x")
    assert P.pretest(P.op_fn(op), P.law_fn(law), P.box_points(1))
    assert P.z3_check(op, law)["status"] == "invalid"


def test_family_sizes_and_shapes():
    assert sum(1 for _ in P.family("digit2")) == 8 ** 4
    assert sum(1 for _ in P.family("digit3x")) == 10 ** 3
    assert sum(1 for _ in P.family("three", n_rand=50)) == 50
    assert list(P.family("digit3", seed=5, n_rand=5)) == list(P.family("digit3", seed=5, n_rand=5))
    assert not P.has_pop_or_order(PARITY)
    assert P.has_pop_or_order(((None, (1, 0, 0, 2)),))
    with pytest.raises(ValueError):
        P.check_op(((("le", 1, 0, 0),), (1, 0, 0, 1)))


def test_no_congruence_only_model_reduces():
    # the finite-quotient remark: a congruence-only op commutes with reduction mod N
    rng = random.Random(2)
    f = P.op_fn(PARITY)
    for _ in range(200):
        a, b = rng.randint(-99, 99), rng.randint(-99, 99)
        assert f(a, b) % 6 == f(a % 6, b % 6) % 6


def test_lean_body_passes_alps_scan():
    law = T.parse_law("x = (x*y)*z")
    body = P.lean_body(PARITY, law)
    hdr, src = P.problem_header(law)
    assert "def AustinGoal" in hdr and "∀ x y z : M" in hdr
    if src.startswith("ALPS"):
        import answer_spec
        assert answer_spec.scan_submission(body) == []


@pytest.mark.skipif(not os.path.exists(P.LEAN[0]), reason="lean.exe not found")
def test_lean_certificate_compiles():
    law = T.parse_law("x = (x*y)*z")
    shutil.rmtree(OUT, ignore_errors=True)
    r = P.certify(PARITY, law, OUT, "parity_control", variants=("direct",))
    assert r["ok"], r
    assert set(r["axioms"]) <= P.STD_AXIOMS
    # a wrong op must be rejected by the kernel
    bad = P.certify(((None, (1, 0, 1, 1)),), law, OUT, "bad_control", variants=("direct",))
    assert not bad["ok"]
