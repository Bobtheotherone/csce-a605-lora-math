"""Unit tests of the phase-7 validation library (src/ret7.py, tools/v7_certset.py) on small synthetic inputs, and
the stage-2 freeze check.  Run from lab/:  python -m pytest tests/test_ret7.py -q"""
import json
import math

import numpy as np
import pytest

from src import ret7 as R
from tools import v7_certset as CS

rng = np.random.default_rng(0)


def softmax(z):
    e = np.exp(z - z.max())
    return e / e.sum()


def test_osc_matches_brute_force():
    D = rng.normal(size=(50, R.N_LET))
    K = rng.integers(2, R.N_LET + 1, 50)
    KM = R.kmask(K)
    o = R.osc(D, KM)
    for i in range(50):
        assert abs(o[i] - (D[i, :K[i]].max() - D[i, :K[i]].min())) < 1e-12


def test_lemma_A1_on_random_shifts():
    """osc(D) <= w  =>  every event keeps its probability within e^{+-w}."""
    for _ in range(200):
        k = int(rng.integers(2, 12))
        z, D = rng.normal(size=k) * 3, rng.normal(size=k)
        w = D.max() - D.min()
        p, q = softmax(z), softmax(z + D)
        E = rng.random(k) < 0.5
        if E.any():
            assert math.exp(-w) * p[E].sum() <= q[E].sum() * (1 + 1e-12)
            assert q[E].sum() <= math.exp(w) * p[E].sum() * (1 + 1e-12)


def test_task_stats_mass_and_rank():
    tasks = [{"candidates": list(range(5)), "valid": [1, 3]}, {"candidates": list(range(4)), "valid": [0]}]
    Z = np.zeros((2, R.N_LET))
    Z[0, :5] = [0.0, 2.0, 1.0, 0.5, 3.0]
    Z[1, :4] = [1.0, 1.0, 0.0, 5.0]
    st = R.task_stats(Z, tasks)
    p0 = softmax(Z[0, :5])
    assert abs(st["Q"][0] - (p0[1] + p0[3])) < 1e-12
    assert st["lnrank"][0] == pytest.approx(math.log(2))          # one invalid option scores above the best valid one
    assert st["lnrank"][1] == pytest.approx(math.log(3))          # pessimistic ties: the tied invalid option counts


def test_L_change_matches_direct_computation():
    for _ in range(100):
        K = int(rng.integers(3, R.N_LET + 1))
        Z, D = rng.normal(size=(1, R.N_LET)) * 2, rng.normal(size=(1, R.N_LET))
        KM = R.kmask([K])
        VM = np.zeros((1, R.N_LET), dtype=bool)
        VM[0, rng.choice(K, size=int(rng.integers(1, K)), replace=False)] = True
        p, q = softmax(Z[0, :K]), softmax((Z + D)[0, :K])
        Q0, Q1 = p[VM[0, :K]].sum(), q[VM[0, :K]].sum()
        direct = (math.log(Q1) - math.log(1 - Q1)) - (math.log(Q0) - math.log(1 - Q0))
        assert CS.L_change(Z, D, KM, VM)[0] == pytest.approx(direct, abs=1e-9)


def test_cert_scale_is_certified():
    Z0 = rng.normal(size=(40, R.N_LET)) * 2
    DP = rng.normal(size=(40, R.N_LET))
    KM = R.kmask([R.N_LET] * 40)
    VM = np.zeros_like(KM)
    VM[np.arange(40), rng.integers(0, R.N_LET, 40)] = True
    s = CS.cert_scale(DP, Z0, KM, VM, 0.05)
    assert 0 < s <= 1
    assert CS.L_change(Z0, s * DP, KM, VM).min() >= -0.05


def test_two_level_boot_and_holm():
    d = rng.normal(0.2, 1.0, size=(3, 400))
    cl = np.repeat(np.arange(40), 10)
    b = R.two_level_boot(d, cl, n_boot=2000)
    assert b["p_le0"] < 0.05 and b["q025"] < b["mean"] < b["q975"]
    b0 = R.two_level_boot(rng.normal(0.0, 1.0, size=(3, 400)), cl, n_boot=2000)
    assert 0.01 < b0["p_le0"] < 0.99
    assert R.holm({"a": 0.01, "b": 0.02, "c": 0.5}) == {"a": True, "b": True, "c": False}
    assert R.holm({"a": 0.03, "b": 0.04, "c": 0.04}) == {"a": False, "b": False, "c": False}


def test_rho_ret_and_c2_bound_cover():
    N, k = 300, 6
    Z0, D = rng.normal(size=(N, k)) * 2, rng.normal(size=(N, k)) * 0.5
    VM = np.zeros((N, k), dtype=bool)
    VM[np.arange(N), rng.integers(0, k, N)] = True
    VM[np.arange(N), rng.integers(0, k, N)] = True
    lq0 = Z0 - np.log(np.exp(Z0).sum(1, keepdims=True))
    lq1 = (Z0 + D) - np.log(np.exp(Z0 + D).sum(1, keepdims=True))
    Q0, Q1 = np.where(VM, np.exp(lq0), 0).sum(1), np.where(VM, np.exp(lq1), 0).sum(1)
    assert R.rho_ret(Q0, Q1, 1) == pytest.approx(float((Q0 - Q1).mean()))
    target = max(R.rho_ret(Q0, Q1, B) for B in (1, 2, 4, 8, 16, 64))
    r = np.random.default_rng(1)
    U = [R.c2_bound(Q0, Q1, lq0, lq1, VM, N, 0.05, r) for _ in range(200)]
    assert np.mean(np.array(U) >= target) >= 0.95


def test_gauge_lp_duality_small():
    U, a = rng.normal(size=(12, 4)), rng.normal(size=4)
    r = R.gauge_lp(U, a)
    assert r["status"] == 0
    assert r["primal"] == pytest.approx(r["dual"], rel=1e-7)
    assert np.abs(U @ r["phi"]).max() <= 1 + 1e-12


def test_stage2_freeze_matches_files():
    if not R.FREEZE2.exists():
        pytest.skip("stage 2 not frozen yet")
    fz = json.loads(R.FREEZE2.read_text())
    for f, h in fz["sha256"].items():
        assert R.sha256_file(R.LAB / f) == h, f
