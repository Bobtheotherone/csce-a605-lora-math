"""Unit tests of the V7 library (src/ret7c.py) on small synthetic inputs; CPU only.
Run from lab/:  python -m pytest tests/test_ret7c.py -q"""
import math

import numpy as np
import pytest
import torch

from src import ret7 as R
from src import ret7c as C
from tools import v7_certset as CS

rng = np.random.default_rng(0)


def test_L_change_matches_certset_and_torch():
    N = 200
    K = rng.integers(20, R.N_LET + 1, N)
    KM = R.kmask(K)
    VM = np.zeros_like(KM)
    for i in range(N):
        VM[i, rng.choice(K[i], size=rng.integers(1, 5), replace=False)] = True
    Z0, D = rng.normal(size=(N, R.N_LET)) * 3, rng.normal(size=(N, R.N_LET))
    L = C.L_change(Z0, D, KM, VM)
    assert np.allclose(L, CS.L_change(Z0, D, KM, VM), atol=1e-12)
    t = lambda x, dt=None: torch.as_tensor(x, dtype=dt)
    Lt = C.lodds_t(t(Z0 + D), t(KM), t(VM)) - C.lodds_t(t(Z0), t(KM), t(VM))
    assert np.allclose(L, Lt.numpy(), atol=1e-10)


def test_project_span_is_the_orthogonal_projection():
    g = torch.Generator().manual_seed(1)
    G, d = torch.randn(6, 40, generator=g), torch.randn(40, generator=g)
    u = C.project_span(d, G)
    assert float((G @ u).abs().max()) < 1e-4                       # orthogonal to every retained gradient (T13.1a)
    assert float((C.project_span(u, G) - u).norm()) < 1e-4         # idempotent
    assert float(u.norm()) <= float(d.norm()) + 1e-6
    assert float(torch.dot(d, u)) == pytest.approx(float(u.norm() ** 2), rel=1e-4)


def test_project_cone_is_the_nearest_feasible_update():
    from scipy.optimize import minimize
    g = torch.Generator().manual_seed(2)
    for trial in range(20):
        G, d = torch.randn(5, 12, generator=g).double(), torch.randn(12, generator=g).double()
        u, na = C.project_cone(d, G)
        assert float((G @ u).min()) >= -1e-6                       # no retained log-odds falls to first order
        r = minimize(lambda x: 0.5 * ((x - d.numpy()) ** 2).sum(), d.numpy(), jac=lambda x: x - d.numpy(),
                     constraints=[{"type": "ineq", "fun": lambda x: G.numpy() @ x, "jac": lambda x: G.numpy()}], method="SLSQP")
        assert np.allclose(u.numpy(), r.x, atol=1e-5), trial
        if bool((G @ d >= 0).all()):
            assert na == 0 and torch.equal(u, d)
    Gp = torch.randn(3, 12, generator=g).double()
    dp = Gp.T @ torch.tensor([1.0, 2.0, 0.5], dtype=torch.float64)     # G d = M (1, 2, .5); make it feasible by symmetry
    if bool((Gp @ dp >= 0).all()):
        assert torch.equal(C.project_cone(dp, Gp)[0], dp)


def test_success_bound_from_certified_odds():
    """L >= -eps at a prompt  =>  the success probability of an i.i.d. sampler with budget B falls by at most
    tanh(eps/4) for B = 1 (tight) and by less than (e^eps - 1)/e for every B."""
    for eps in (0.01, 0.05, 0.1275, 0.5):
        a = 1 - math.exp(-eps)
        Q = np.linspace(1e-6, 1 - 1e-6, 200001)
        Qw = Q * math.exp(-eps) / (1 - Q + Q * math.exp(-eps))           # the lowest Q' allowed by the odds bound
        drop1 = Q - Qw
        assert drop1.max() <= math.tanh(eps / 4) + 1e-12
        assert drop1.max() >= math.tanh(eps / 4) - 1e-9                 # tight
        for B in (1, 2, 4, 8, 16, 64, 256, 4096):
            drop = (1 - Qw) ** B - (1 - Q) ** B
            assert drop.max() < (math.exp(eps) - 1) / math.e, (eps, B)
        assert a > 0
    N = 4000                                                             # the same on random logits and shifts
    KM = R.kmask(np.full(N, 20))
    VM = np.zeros_like(KM)
    VM[np.arange(N), rng.integers(0, 20, N)] = True
    VM[np.arange(N), rng.integers(0, 20, N)] = True
    Z0, D = rng.normal(size=(N, R.N_LET)) * 2, rng.normal(size=(N, R.N_LET)) * 0.3
    L = C.L_change(Z0, D, KM, VM)
    q = lambda Z: np.where(VM, np.exp(Z - CS.lse(Z, KM)[:, None]), 0).sum(1)
    Q0, Q1 = q(Z0), q(Z0 + D)
    e = np.maximum(-L, 0)
    assert np.all(Q0 - Q1 <= np.tanh(e / 4) + 1e-12)
    for B in (2, 8, 64):
        assert np.all((1 - Q1) ** B - (1 - Q0) ** B <= (np.exp(e) - 1) / math.e + 1e-12)


def test_hoeffding_half_matches_the_paper_sample_size():
    assert C.hoeffding_half(14023) == pytest.approx(0.025, abs=1e-5)       # paper C14.4 alone: n = 14,023 per law
    assert C.hoeffding_half(14022) > 0.025


def test_setting2_dev_split():
    S = C.setting2("dev")
    ca, cb = {t["cluster"] for t in S["Ga"]}, {t["cluster"] for t in S["Gb"]}
    assert ca and cb and not (ca & cb)
    assert len(S["Ga"]) + len(S["Gb"]) == len(S["new_train"])
    cc, cr = {t["cluster"] for t in S["cal"]}, {t["cluster"] for t in S["rep"]}
    assert cc and cr and not (cc & cr) and len(S["cal"]) + len(S["rep"]) == len(S["old_test"])
    assert S["P2"][:len(S["P"])] == S["P"] and len(S["P2"]) == len(S["P"]) + len(S["PG"])
    assert {t["id"] for t in S["PG"]} <= {t["id"] for t in S["Ga"]}
    tr = {t["cluster"] for t in S["P2"]} | cb
    assert not (tr & (cc | cr)) and not (tr & {t["cluster"] for t in S["new_test"]})       # nothing held-out is trained on
