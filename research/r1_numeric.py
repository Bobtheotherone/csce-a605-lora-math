"""R1 numerical checks for lab/research/PHASE7_R1_LORA_MATH.md (CPU only, numpy + scipy, a few seconds).
Run from lab/:  python research/r1_numeric.py  -> research/r1_numeric.json
These are tests of formulas on random instances. They are not certificates."""
import json, math, os
import numpy as np
from scipy.optimize import linprog, minimize

rng = np.random.default_rng(20261109)
out = {}

def softmax(z):
    z = z - z.max()
    e = np.exp(z)
    return e / e.sum()

def osc(v):
    return float(v.max() - v.min())

# ---- A. oscillation certificate: every event ratio within exp(+-osc); log-odds shift <= osc ----------------
worst_ratio_viol, worst_odds_viol, tight = 0.0, 0.0, 0.0
for _ in range(20000):
    m = int(rng.integers(2, 9))
    z = rng.normal(size=m) * rng.uniform(0.1, 4)
    d = rng.normal(size=m) * rng.uniform(0.01, 3)
    p, p2 = softmax(z), softmax(z + d)
    w = osc(d)
    E = rng.random(m) < 0.5
    if E.all() or (~E).all():
        E[0] = not E[0]
    r = math.log(p2[E].sum() / p[E].sum())
    lo = math.log(p2[E].sum() / p2[~E].sum()) - math.log(p[E].sum() / p[~E].sum())
    worst_ratio_viol = max(worst_ratio_viol, abs(r) - w)
    worst_odds_viol = max(worst_odds_viol, abs(lo) - w)
    tight = max(tight, abs(lo) / w)
out["A_osc"] = {"cases": 20000, "max(|ln ratio| - osc)": worst_ratio_viol, "max(|d logodds| - osc)": worst_odds_viol,
                "max |d logodds|/osc seen": tight}
# exact odds-effort law for an indicator shift
errs = []
for _ in range(2000):
    m = int(rng.integers(3, 9)); z = rng.normal(size=m) * 2; c = rng.normal() * 2
    E = np.zeros(m, bool); E[: int(rng.integers(1, m))] = True
    p, p2 = softmax(z), softmax(z + c * E)
    Q, Q2 = p[E].sum(), p2[E].sum()
    errs.append(abs((1 - Q2) / Q2 - math.exp(-c) * (1 - Q) / Q) / ((1 - Q) / Q))
out["A_odds_effort_exact_max_rel_err"] = max(errs)

# ---- B. gauge duality: sup osc(M a) s.t. osc(M u_j) <= eps_j  ==  min sum eps_j |lam_j| s.t. U lam = a -----
def gauge(U, eps, a):
    n, m = U.shape
    res = linprog(np.concatenate([eps, eps]), A_eq=np.hstack([U, -U]), b_eq=a, bounds=[(0, None)] * (2 * m), method="highs")
    return (res.fun if res.status == 0 else math.inf)

def primal(U, eps, a):
    n, m = U.shape
    A = np.vstack([U.T, -U.T]); b = np.concatenate([eps, eps])
    res = linprog(-a, A_ub=A, b_ub=b, bounds=[(None, None)] * n, method="highs")
    return ((-res.fun, res.x) if res.status == 0 else (math.inf, None))

gap, viol_random, attain_err, eff_err, n_cases = 0.0, 0.0, 0.0, 0.0, 0
for _ in range(300):
    n = int(rng.integers(3, 9)); m = int(rng.integers(n, 4 * n)); K = int(rng.integers(3, 7))
    U = rng.normal(size=(n, m)); eps = rng.uniform(0.01, 0.2, size=m); a = rng.normal(size=n)
    g = gauge(U, eps, a); pv, w = primal(U, eps, a)
    gap = max(gap, abs(g - pv) / g)
    # random feasible adapters of full rank never beat the gauge
    for _ in range(40):
        M = rng.normal(size=(K, n))
        s = max(osc(M @ U[:, j]) / eps[j] for j in range(m))
        viol_random = max(viol_random, osc((M / s) @ a) - g)
    # rank-one adapter 1_E w^T attains it and moves the excess effort by exactly exp(-gauge)
    E = np.zeros(K, bool); E[0] = True
    Mstar = np.outer(E.astype(float), w)
    assert max(osc(Mstar @ U[:, j]) - eps[j] for j in range(m)) < 1e-7
    attain_err = max(attain_err, abs(osc(Mstar @ a) - g) / g)
    z = rng.normal(size=K); p, p2 = softmax(z), softmax(z + Mstar @ a)
    Q, Q2 = p[E].sum(), p2[E].sum()
    eff_err = max(eff_err, abs(math.log(((1 - Q2) / Q2) / ((1 - Q) / Q)) + g) / g)
    n_cases += 1
out["B_duality"] = {"instances": n_cases, "max rel |LP primal - gauge|": gap, "max(osc(M a) - gauge) over 12000 random feasible M": viol_random,
                    "rank-one attainment rel err": attain_err, "ln(excess-effort ratio) + gauge, rel err": eff_err}
# exact retention (eps = 0): zero plasticity inside the span, unbounded outside
n, m = 6, 3
U = rng.normal(size=(n, m)); a_in = U @ rng.normal(size=m); a_out = rng.normal(size=n)
out["B_eps0"] = {"gauge(a in span)": gauge(U, np.zeros(m), a_in), "gauge(a outside span)": gauge(U, np.zeros(m), a_out)}

# ---- B'. norm-budgeted frontier: max w.a s.t. |w.u_j|<=eps_j, |w|_2<=rho  ==  min eps.|lam| + rho |a - U lam|_2 ----
def budget_primal(U, eps, a, rho):
    n, m = U.shape
    cons = [{"type": "ineq", "fun": lambda w, j=j: eps[j] - U[:, j] @ w} for j in range(m)]
    cons += [{"type": "ineq", "fun": lambda w, j=j: eps[j] + U[:, j] @ w} for j in range(m)]
    cons += [{"type": "ineq", "fun": lambda w: rho ** 2 - w @ w}]
    ah = a / np.linalg.norm(a)
    s0 = 0.9 * min(rho, min(eps[j] / max(abs(U[:, j] @ ah), 1e-12) for j in range(m)))   # strictly feasible start
    best = s0 * (a @ ah)
    for k in range(6):
        w0 = s0 * ah if k == 0 else s0 * ah * rng.uniform(0.2, 1.0)
        r = minimize(lambda w: -a @ w, w0, jac=lambda w: -a, constraints=cons, method="SLSQP", options={"maxiter": 2000, "ftol": 1e-14})
        w = r.x
        shrink = max(1.0, float(np.max(np.abs(U.T @ w) / eps)), float(np.linalg.norm(w) / rho))
        w = w / shrink                                   # exactly feasible, so a @ w is a valid lower bound
        best = max(best, a @ w)
    return best

def budget_dual(U, eps, a, rho):
    n, m = U.shape
    def f(x):
        lp, lm, t = x[:m], x[m:2 * m], x[-1]
        return eps @ (lp + lm) + rho * t
    cons = [{"type": "ineq", "fun": lambda x: x[-1] ** 2 - np.sum((a - U @ (x[:m] - x[m:2 * m])) ** 2)}]
    best = math.inf
    for _ in range(4):
        x0 = np.concatenate([np.abs(rng.normal(size=2 * m)) * 0.01, [np.linalg.norm(a) + 1]])
        r = minimize(f, x0, constraints=cons, bounds=[(0, None)] * (2 * m + 1), method="SLSQP", options={"maxiter": 1000, "ftol": 1e-12})
        if r.success:
            best = min(best, r.fun)
    return best

rel, weak_viol = [], 0.0
for _ in range(60):
    n = int(rng.integers(3, 6)); m = int(rng.integers(2, 9))
    U = rng.normal(size=(n, m)); eps = rng.uniform(0.02, 0.3, size=m); a = rng.normal(size=n); rho = rng.uniform(0.2, 3)
    pv, dv = budget_primal(U, eps, a, rho), budget_dual(U, eps, a, rho)
    dv = min(dv, gauge(U, eps, a))      # a zero-residual lam is dual-feasible, so the LP gauge is an upper bound too
    if math.isfinite(pv) and math.isfinite(dv):
        rel.append(abs(pv - dv) / max(dv, 1e-9))
        weak_viol = max(weak_viol, (pv - dv) / max(dv, 1e-9))       # weak duality says pv <= dv
U6 = rng.normal(size=(6, 3)); a6 = rng.normal(size=6)
P6 = np.eye(6) - U6 @ np.linalg.pinv(U6)
w6 = 1.7 * (P6 @ a6) / np.linalg.norm(P6 @ a6)                      # eps = 0: the optimal w is rho * a_perp/|a_perp|
out["Bprime_budget"] = {"instances solved": len(rel), "median rel gap": float(np.median(rel)), "max rel gap": float(np.max(rel)),
                        "share with rel gap < 1e-5": float(np.mean(np.array(rel) < 1e-5)),
                        "max (primal - dual)/dual (weak duality: must be <= ~0)": weak_viol,
                        "eps=0: |U^T w| max, w.a / (rho*dist(a, span U))": [float(np.max(np.abs(U6.T @ w6))), float(w6 @ a6 / (1.7 * np.linalg.norm(P6 @ a6)))]}

# ---- B''. how large is the gauge when the protected set spans everything? (iid Gaussian, illustration only) ----
tab = {}
for n in (32, 64):
    for ratio in (1, 2, 4, 16):
        m = n * ratio
        vals = []
        for _ in range(8):
            U = rng.normal(size=(n, m)); a = rng.normal(size=n)
            vals.append(gauge(U, np.ones(m), a))
        tab[f"n{n}_m{m}"] = round(float(np.median(vals)), 2)
out["Bpp_gauge_gaussian_median (eps=1)"] = tab

# ---- C/D. importance identity, Jensen gap, budget concavity, P13.5 under sampling ---------------------------
e1, e2, viol = 0.0, 0.0, 0.0
for _ in range(5000):
    K = int(rng.integers(3, 12))
    q, q2 = softmax(rng.normal(size=K) * 2), softmax(rng.normal(size=K) * 2)
    V = np.zeros(K, bool); V[: int(rng.integers(1, K))] = True
    Q, Q2 = q[V].sum(), q2[V].sum()
    qv, q2v = q[V] / Q, q2[V] / Q2
    e1 = max(e1, abs(Q2 / Q - np.sum(qv * q2[V] / q[V])))
    D = np.sum(qv * (np.log(q[V]) - np.log(q2[V]))); KLv = np.sum(qv * (np.log(qv) - np.log(q2v)))
    e2 = max(e2, abs(math.log(Q / Q2) - (D - KLv)))
    rho = min(1.0, Q2 / Q); nb = int(rng.integers(1, 40))
    viol = max(viol, rho * (1 - (1 - Q) ** nb) - (1 - (1 - rho * Q) ** nb))
out["CD"] = {"max |Q'/Q - E_{q|V}[q'/q]|": e1, "max |ln(Q/Q') - (D - KL_V)|": e2, "max violation of rho*p_B <= p'_B": viol}
qo, qn = np.array([0.6, 0.6]), np.array([0.99, 0.45])
out["P13_5_under_sampling"] = {"greedy acc old/new": [1.0, 0.5], "mean success prob old/new (1 draw)": [float(qo.mean()), float(qn.mean())],
                                "geo-mean success old/new": [float(np.exp(np.log(qo).mean())), float(np.exp(np.log(qn).mean()))],
                                "mean expected draws old/new": [float((1 / qo).mean()), float((1 / qn).mean())]}

qo2, qn2 = np.array([0.5, 0.5]), np.array([0.999, 0.26])
out["CE_down_mean_effort_up"] = {"mean CE old/new": [float(-np.log(qo2).mean()), float(-np.log(qn2).mean())],
                                 "mean expected draws old/new": [float((1 / qo2).mean()), float((1 / qn2).mean())]}

# ---- sample sizes for the verifier-free retention bound vs the paper's C14.4 test -------------------------
out["sample_sizes"] = {"paper C14.4 (range 2, w 0.025, alpha/4)": math.ceil(4 * math.log(80) / (2 * 0.025 ** 2)),
                       "truncated IS (range 1, one-sided, w 0.025, alpha/4)": math.ceil(math.log(80) / (2 * 0.025 ** 2)),
                       "truncated IS (range 1, one-sided, w 0.025, alpha 0.05)": math.ceil(math.log(20) / (2 * 0.025 ** 2))}

# ---- C6. Occam bound for a rank-8 LoRA on two square matrices per layer of Qwen3-0.6B, phase-1 data size ------
try:
    cfg = json.load(open(r"C:\Users\dimen\mdtools\models\Qwen3-0.6B\config.json", encoding="utf-8"))
    Lyr, dh = int(cfg["num_hidden_layers"]), int(cfg["hidden_size"])
    n_par = Lyr * 2 * (8 * dh * 2)
    n_tasks = 3056                                  # SESSION_REPORT.md section 2: certified training tasks
    out["C6_occam"] = {"layers": Lyr, "hidden": dh, "lora_r8_params": n_par,
                       "sqrt term at 1 bit/param, delta 0.05": math.sqrt((n_par * math.log(2) + math.log(20)) / (2 * n_tasks)),
                       "max bits for sqrt term 0.1": (2 * n_tasks * 0.1 ** 2 - math.log(20)) / math.log(2)}
except Exception as e:
    out["C6_occam"] = {"error": repr(e)[:200]}

p_out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "r1_numeric.json")
json.dump(out, open(p_out, "w", encoding="utf-8"), indent=1, default=float)
print(json.dumps(out, indent=1, default=float))
