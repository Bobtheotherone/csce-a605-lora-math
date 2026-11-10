"""Phase 7, mathematics session R2 ("protect only the certified set"): numerical checks on RANDOM instances only.
CPU, seconds to a few minutes. Run from lab/:  python research/r2_certset_numeric.py  -> research/r2_certset_numeric.json

Notation (research/PHASE7_R2_CERTSET.md): base law p on I, certified set V, shift D; LSE_S(D) = ln sum_{i in S} p_i e^{D_i};
L(D) = change of the log-odds of V. Certified-set retention at tolerance eps:  L(D) >= -eps.
  N1  free cone:        min_V D >= max_{V^c} D  =>  L(D) >= 0
  N2  one-sided family: D = t 1_W  =>  L is monotone in t with the sign of kappa = p(V & W) - p(V) p(W); the feasible
                        set of t is a half-line or the whole line, with the closed-form end point beta
  N3  one-sided gauge:  max{phi.a : s_j phi.u_j <= beta_j} = min{sum beta_j mu_j : mu >= 0, sum mu_j s_j u_j = a}
  N4  binary case:      with two options no linear adapter of any rank beats the one-sided gauge
  N5  MM algorithm:     every iterate is feasible for the true (non-convex) constraints, the true target gain never
                        decreases, and from M = 0 the first step already reaches eps * gamma(a) (the every-event optimum)"""
import json, os, time
import numpy as np
from scipy.optimize import linprog, minimize

T0 = time.time()
rng = np.random.default_rng(20261109)
out = {}


def lse(p, D, S):
    return np.log(np.sum(p[S] * np.exp(D[S])))


def L(p, D, V):
    """change of the log-odds of V under the shift D."""
    Vc = ~V
    return (lse(p, D, V) - lse(p, D, Vc)) - (np.log(p[V].sum()) - np.log(p[Vc].sum()))


def rand_law(k):
    p = rng.dirichlet(np.ones(k) * rng.choice([0.3, 1.0, 3.0]))
    return np.clip(p, 1e-9, None) / np.clip(p, 1e-9, None).sum()


def rand_set(k):
    while True:
        V = rng.random(k) < rng.uniform(0.15, 0.6)
        if 0 < V.sum() < k:
            return V


# ---------------------------------------------------------------- N1
bad, worst = 0, 0.0
for _ in range(20000):
    k = int(rng.integers(2, 12))
    p, V = rand_law(k), rand_set(k)
    th = rng.normal()
    D = np.where(V, th + rng.exponential(1.0, k), th - rng.exponential(1.0, k))
    v = L(p, D, V)
    worst = min(worst, v)
    bad += v < -1e-12
out["N1_free_cone"] = {"cases": 20000, "violations": int(bad), "min_L": float(worst)}


# ---------------------------------------------------------------- N2
def beta_interval(p, V, W, eps):
    """feasible t for D = t 1_W:  returns (lo, hi) with +-inf allowed; closed form."""
    a, b = p[V & W].sum(), p[V & ~W].sum()
    c, e = p[~V & W].sum(), p[~V & ~W].sum()
    kap = a * e - b * c
    q = np.exp(-eps)
    if abs(kap) < 1e-15:
        return -np.inf, np.inf, kap
    if kap > 0:                       # odds increase with t: only a lower end point
        num, den = q * e * (a + b) - b * (c + e), a * (c + e) - q * c * (a + b)
        return (np.log(num / den) if num > 0 else -np.inf), np.inf, kap
    num, den = b * (c + e) - q * e * (a + b), q * c * (a + b) - a * (c + e)          # kap < 0: only an upper end point
    return -np.inf, (np.log(num / den) if den > 0 else np.inf), kap


cnt = {"cases": 0, "two_sided": 0, "unconstrained": 0, "lower_only": 0, "upper_only": 0, "monotone_fail": 0,
       "endpoint_err_max": 0.0, "contains_eps_ball_fail": 0, "grid_fail": 0, "kappa_formula_err": 0.0}
for _ in range(20000):
    k = int(rng.integers(2, 12))
    p, V, W = rand_law(k), rand_set(k), rand_set(k)
    eps = float(rng.choice([0.01, 0.05, 0.2, 1.0]))
    lo, hi, kap = beta_interval(p, V, W, eps)
    cnt["cases"] += 1
    cnt["kappa_formula_err"] = max(cnt["kappa_formula_err"], abs(kap - (p[V & W].sum() - p[V].sum() * p[W].sum())))
    cnt["two_sided"] += np.isfinite(lo) and np.isfinite(hi)
    cnt["unconstrained"] += (not np.isfinite(lo)) and (not np.isfinite(hi))
    cnt["lower_only"] += np.isfinite(lo) and not np.isfinite(hi)
    cnt["upper_only"] += np.isfinite(hi) and not np.isfinite(lo)
    ts = np.linspace(-12, 12, 97)
    Ls = np.array([L(p, t * W, V) for t in ts])
    dif = np.diff(Ls)
    cnt["monotone_fail"] += not (np.all(dif >= -1e-10) if kap >= 0 else np.all(dif <= 1e-10))
    feas = Ls >= -eps - 1e-9
    pred = (ts >= lo - 1e-9) & (ts <= hi + 1e-9)
    cnt["grid_fail"] += int(np.any(feas != pred) and np.any(np.abs(Ls + eps) > 1e-6) and np.any(feas[np.abs(Ls + eps) > 1e-6] != pred[np.abs(Ls + eps) > 1e-6]))
    cnt["contains_eps_ball_fail"] += not (lo <= -eps + 1e-12 and hi >= eps - 1e-12)
    for end in (lo, hi):
        if np.isfinite(end):
            cnt["endpoint_err_max"] = max(cnt["endpoint_err_max"], abs(L(p, end * W, V) + eps))
out["N2_one_sided_family"] = {k: (float(v) if isinstance(v, float) else int(v)) for k, v in cnt.items()}


# ---------------------------------------------------------------- N3 / N4 (binary: exact frontier over all adapters)
def one_sided_data(U, laws, Vs, W, eps):
    """constraints s_j phi.u_j <= beta_j for the family phi(.) 1_W."""
    S, B = [], []
    for j in range(len(U)):
        lo, hi, _ = beta_interval(laws[j], Vs[j], W, eps)
        if np.isfinite(lo):
            S.append(-U[j]); B.append(-lo)
        if np.isfinite(hi):
            S.append(U[j]); B.append(hi)
    return np.array(S).reshape(-1, U.shape[1]), np.array(B)


res3 = {"instances": 0, "unbounded": 0, "max_gap": 0.0, "attain_err": 0.0, "random_feasible_exceed": 0, "random_tested": 0,
        "binary_random_exceed": 0, "binary_random_tested": 0, "ratio_to_two_sided_median": None}
ratios = []
for _ in range(300):
    n, m, k = 6, int(rng.integers(8, 30)), 2
    U = rng.normal(size=(m, n))
    a = rng.normal(size=n)
    laws = [rand_law(k) for _ in range(m)]
    Vs = [np.array([True, False]) if rng.random() < 0.5 else np.array([False, True]) for _ in range(m)]
    pa, Va = rand_law(k), np.array([True, False])
    eps = 0.1
    S, B = one_sided_data(U, laws, Vs, Va, eps)
    r = linprog(-a, A_ub=S, b_ub=B, bounds=[(None, None)] * n, method="highs") if len(S) else None
    res3["instances"] += 1
    if r is None or r.status == 3:
        res3["unbounded"] += 1
        continue
    d = linprog(B, A_eq=S.T, b_eq=a, bounds=[(0, None)] * len(B), method="highs")
    res3["max_gap"] = max(res3["max_gap"], abs(-r.fun - d.fun) / max(1e-12, abs(d.fun)))
    phi = r.x
    Da = (phi @ a) * Va
    res3["attain_err"] = max(res3["attain_err"], abs(L(pa, Da, Va) - phi @ a))
    two = linprog(-a, A_ub=np.vstack([U, -U]), b_ub=eps * np.ones(2 * m), bounds=[(None, None)] * n, method="highs")
    ratios.append((-r.fun) / (-two.fun))
    # N4: random linear adapters M (2 x n), scaled into the true feasible set, never beat the one-sided gauge
    for _ in range(40):
        M = rng.normal(size=(2, n)) * rng.choice([0.01, 0.1, 1.0])
        ok = all(L(laws[j], M @ U[j], Vs[j]) >= -eps for j in range(m))
        res3["binary_random_tested"] += ok
        if ok and L(pa, M @ a, Va) > -r.fun + 1e-8:
            res3["binary_random_exceed"] += 1
res3["ratio_to_two_sided_median"] = float(np.median(ratios)) if ratios else None
res3["ratio_to_two_sided_min"] = float(np.min(ratios)) if ratios else None
out["N3_N4_one_sided_gauge_binary"] = res3


# ---------------------------------------------------------------- N5 (MM / convex-concave procedure)
def tilt_cond(p, D, V):
    w = np.where(V, p * np.exp(D - D.max()), 0.0)
    return w / w.sum()


def mm_instance(n=5, k=5, m=12, eps=0.1, iters=6):
    U = rng.normal(size=(m, n))
    a = rng.normal(size=n)
    laws = [rand_law(k) for _ in range(m)]
    Vs = [rand_set(k) for _ in range(m)]
    pa, Va = rand_law(k), rand_set(k)
    two = linprog(-a, A_ub=np.vstack([U, -U]), b_ub=eps * np.ones(2 * m), bounds=[(None, None)] * n, method="highs")
    if two.status != 0:
        return None
    eg = -two.fun                                          # eps * gamma(a): the every-event optimum
    R = 1.5 * np.linalg.norm(two.x) * np.sqrt(Va.sum())    # Frobenius ball that contains the every-event optimum

    def true_gain(M):
        return L(pa, M @ a, Va)

    def true_slack(M):
        return min(L(laws[j], M @ U[j], Vs[j]) + eps for j in range(m))

    M = np.zeros((k, n))
    hist = [(true_gain(M), true_slack(M))]
    ok = True
    for _ in range(iters):
        pis = [tilt_cond(laws[j], M @ U[j], Vs[j]) for j in range(m)]
        pia = tilt_cond(pa, M @ a, Va)

        def lin_lse(p, pi, D, V):                          # variational lower bound of LSE_V(D); tight where pi is the tilted law
            sup = pi > 0
            return np.sum(pi[sup] * (np.log(p[sup]) + D[sup] - np.log(pi[sup])))

        def obj(x):
            Mx = x.reshape(k, n)
            D = Mx @ a
            return -(lin_lse(pa, pia, D, Va) - lse(pa, D, ~Va))

        cons = [{"type": "ineq", "fun": (lambda x, j=j: lin_lse(laws[j], pis[j], x.reshape(k, n) @ U[j], Vs[j])
                                         - lse(laws[j], x.reshape(k, n) @ U[j], ~Vs[j])
                                         - (np.log(laws[j][Vs[j]].sum()) - np.log(laws[j][~Vs[j]].sum())) + eps)} for j in range(m)]
        cons.append({"type": "ineq", "fun": lambda x: R * R - np.sum(x * x)})
        r = minimize(obj, M.ravel(), constraints=cons, method="SLSQP", options={"maxiter": 400, "ftol": 1e-12})
        Mn = r.x.reshape(k, n)
        if not r.success or true_slack(Mn) < -1e-7:
            ok = False
            break
        M = Mn
        hist.append((true_gain(M), true_slack(M)))
    return {"eg": eg, "hist": hist, "solver_ok": ok}


res5 = {"instances": 0, "solver_failures": 0, "feasibility_violations": 0, "monotone_violations": 0, "first_step_below_every_event": 0}
fin = []
for _ in range(60):
    r = mm_instance()
    if r is None:
        continue
    res5["instances"] += 1
    if not r["solver_ok"]:
        res5["solver_failures"] += 1
    g = [h[0] for h in r["hist"]]
    res5["feasibility_violations"] += any(h[1] < -1e-7 for h in r["hist"])
    res5["monotone_violations"] += any(g[i + 1] < g[i] - 1e-7 for i in range(len(g) - 1))
    if len(g) > 1:
        res5["first_step_below_every_event"] += g[1] < r["eg"] * (1 - 1e-5)
        fin.append(g[-1] / r["eg"])
res5["final_gain_over_every_event_optimum"] = {"median": float(np.median(fin)), "min": float(np.min(fin)), "max": float(np.max(fin)), "n": len(fin)}
out["N5_mm_algorithm"] = res5
out["seconds"] = round(time.time() - T0, 1)
_np = lambda o: o.item() if hasattr(o, "item") else str(o)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r2_certset_numeric.json"), "w"), indent=1, default=_np)
print(json.dumps(out, indent=1, default=_np))
