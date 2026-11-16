"""Tests for the effort calculus of lemma chains (agent effort-theory, phase 8).

CPU only; no model, no prover, no target law.  Run from lab/:
    python -m pytest tests8/test_effort_theory.py -q
"""
import hashlib
import importlib.util
import math
import os
from fractions import Fraction as F

LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGENT = os.path.join(LAB, "runs8", "agents", "effort-theory")
LEAN = os.path.join(LAB, "proofs", "phase8", "ChainEffort.lean")

_spec = importlib.util.spec_from_file_location("effort_calc", os.path.join(AGENT, "effort_calc.py"))
ec = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ec)


def test_lean_statements_hold_on_random_integer_instances():
    res = ec.check_lean_statements(seed=1, trials=25)
    assert res["violations"] == 0 and res["inequalities_checked"] > 1000


def test_M_and_N_mean_what_the_document_says():
    # exact-p chain: M / W^R -> m / p and N / W^R = binomial tail
    W, a0 = 10, 3
    a, b = (lambda j, R: a0), (lambda j, R: W - a0)
    p = F(a0, W)
    for m in (1, 2, 4):
        for R in (0, 1, 5, 30):
            assert F(ec.lean_N(a, b, m, R), W ** R) == ec.tail_exact(m, p, R)
            assert F(ec.lean_M(W, a, b, m, R), W ** R) <= F(m) / p
        # the truncated expectation converges to m / p from below
        gap = F(m) / p - F(ec.lean_M(W, a, b, m, 200), W ** 200)
        assert 0 <= gap < F(1, 10 ** 6)


def test_expected_rounds_closed_bound():
    for q in (F(1, 1000), F(1, 30), F(1, 3), F(1)):
        for k in (1, 2, 7, 64):
            assert 1 / ec.p_round(q, k) <= 1 + 1 / (k * q)
            assert 1 / ec.p_round(q, k) >= max(1, 1 / (k * q))


def test_tail_bounds_dominate_exact_tail():
    assert ec.table_tail_exact_fraction_check() == 4320


def test_union_budget_is_sufficient():
    for m in (1, 3, 8):
        for p in (0.05, 0.3, 0.9):
            for delta in (0.2, 0.01):
                R = ec.rounds_union(m, p, delta)
                assert ec.tail_exact(m, p, R) <= delta
                assert ec.rounds_exact(m, p, delta) <= R


def test_rank_threshold_exact_between_closed_forms():
    for q in ec.QS:
        for k in ec.KS:
            r = ec.rank_threshold_exact(q, k)
            assert 10 * max(k, 1 / q) - k < r + 1e-9 <= ec.rank_threshold_closed(q, k) + 2e-9
            p = ec.p_round(q, k)
            assert math.ceil(r / k) * p >= 10 - 1e-9          # ten times fewer rounds at rank r
            if r > 1:
                assert math.ceil((r - 1) / k) * p < 10 + 1e-9  # and not below it


def test_break_even():
    assert ec.break_even(100, 5, 5) == math.inf
    assert ec.break_even(100, 7, 5) == 50
    D, c, m = 1989.0, 5.0, 5
    for q in (0.01, 0.1, 0.3):
        for k in (1, 8, 32):
            for r in (50, 500, 5000):
                exact = ec.break_even(D, c * ec.enum_rounds(m, r, k), c * ec.exp_rounds(m, q, k))
                assert exact <= ec.chain_break_even_closed(D, c, m, q, k, r) * (1 + 1e-9)


def test_best_k_closed_bound():
    for row in ec.table_best_k():
        assert row["cost_per_lemma_s"] <= row["closed_bound_s"] * (1 + 1e-9)


def test_lean_file_matches_recorded_hash_and_axioms():
    rec = os.path.join(AGENT, "lean_sha256.txt")
    out = os.path.join(AGENT, "lean_compile.txt")
    assert os.path.exists(rec) and os.path.exists(out)
    with open(LEAN, "rb") as f:
        data = f.read()
    digest = hashlib.sha256(data).hexdigest().upper()
    with open(rec, encoding="utf-8-sig") as f:
        assert digest in f.read().upper()
    text = data.decode("utf-8")
    for bad in ("sorry", "admit", "native_decide", "import "):
        assert bad not in text
    with open(out, encoding="utf-8-sig", errors="replace") as f:
        lines = [ln.strip() for ln in f.read().replace("\x00", "").splitlines() if "depends on axioms" in ln]
    assert len(lines) == 11
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for ln in lines:
        names = ln.split("[", 1)[1].rstrip("]").split(",")
        assert {n.strip() for n in names} <= allowed


def test_document_names_the_compiled_file_and_every_theorem():
    """added at the 2026-11-16 takeover: research/PHASE8_EFFORT.md cites the sha256 of the file that compiled and
    lists every theorem whose axioms were printed (no claim without a compiled statement)."""
    doc = open(os.path.join(LAB, "research", "PHASE8_EFFORT.md"), encoding="utf-8").read()
    with open(LEAN, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest().upper()
    assert digest in doc
    with open(os.path.join(AGENT, "lean_compile.txt"), encoding="utf-8-sig", errors="replace") as f:
        names = [ln.split("'")[1].rsplit(".", 1)[1] for ln in f.read().splitlines() if "depends on axioms" in ln]
    assert len(names) == 11 and all(f"`{n}`" in doc for n in names)
