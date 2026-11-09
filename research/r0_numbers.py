"""R0 sanity numbers for lab/research/PHASE7_R0.md (pure stdlib, < 1 s CPU).
Run from lab/:  python research/r0_numbers.py   -> research/r0_numbers.json
Every derived number quoted in PHASE7_R0.md / PHASE7_PLAN.md comes from this file's output."""
import json, math, os
from math import comb, log, exp, sqrt

out = {}

def tail(n, w, p):  # P[Bin(n,p) >= w]
    return sum(comb(n, i) * p**i * (1 - p)**(n - i) for i in range(w, n + 1))

# 1. exact one-sided sign test, alpha 0.01, plus the charter's >= 60 % rule
sign = {}
for n in (30, 40, 50, 60, 80, 100):
    w = next(w for w in range(n + 1) if tail(n, w, 0.5) < 0.01)
    w = max(w, math.ceil(0.6 * n))
    sign[n] = {"min_wins": w, "p_at_min": tail(n, w, 0.5),
               "power": {str(pi): round(tail(n, w, pi), 3) for pi in (0.65, 0.70, 0.75, 0.80)}}
out["sign_test_alpha01"] = sign

# 2. reach ratio: L2 succeeds w.p. >= 1-eps at budget n=B/c draws; control succeeds w.p. <= delta at 10n draws
reach = {}
for eps, delta in ((0.5, 0.1), (0.5, 0.05), (0.37, 0.1), (0.2, 0.1)):
    ratio = 10 * log(1 / eps) / (-log(1 - delta))
    reach[f"eps{eps}_delta{delta}"] = {"mass_ratio": round(ratio, 1), "nats": round(log(ratio), 2)}
out["reach_mass_ratio_vs_10x"] = reach

# 3. ladder economics: T rounds of exact conditioning on nested elites of mass kappa, n_round draws per round
lad = {}
for q0 in (1e-4, 1e-5, 1e-6):
    for kappa, n_round in ((0.125, 256), (0.125, 512)):
        best = min(((T * n_round + (kappa**T) / q0, T) for T in range(0, 9) if (kappa**T) / q0 >= 1), key=lambda z: z[0])
        lad[f"q0_{q0:g}_k{kappa}_n{n_round}"] = {"no_learning_draws": round(1 / q0), "best_T": best[1],
                                                 "ladder_draws": round(best[0]), "speedup": round((1 / q0) / best[0], 1),
                                                 "nats_per_round_ideal": round(log(1 / kappa), 2)}
out["ladder_ideal"] = lad
# efficiency needed: rounds R, kappa, to gain G nats differential
out["ladder_efficiency_needed"] = {f"R{R}_k{k}": round(log(66) / (R * log(1 / k)), 2) for R in (3, 5, 6, 8) for k in (0.125, 0.25)}

# 4. Hoeffding radius (paper T10.1) for d in [-1,1]
out["hoeffding_radius"] = {f"n{n}_K{K}": round(2 * sqrt(log(K / 0.05) / (2 * n)), 3) for n in (60, 80, 120) for K in (6,)}

# 5. replication for per-discovery attribution: L2 r/r successes, control 0/r; one-sided Clopper-Pearson at alpha/2 each
rep = {}
for r in range(3, 11):
    lcb = (0.025) ** (1 / r); ucb = 1 - (0.025) ** (1 / r)
    rep[r] = round(lcb - ucb, 3)
out["replication_LCB_diff_alpha05"] = rep

# 6. distinct-hit objective F_n(q) = sum_a 1-(1-q_a)^n : uniform on M vs collapsed (phase-6 numbers: 207 vs 14.3 distinct at k=256)
def F_uniform(M, Q, n):
    return M * (1 - (1 - Q / M) ** n)
out["distinct_hit"] = {"uniform_M207_n256": round(F_uniform(207, 1.0, 256), 1), "uniform_M14_n256": round(F_uniform(14.3, 1.0, 256), 1),
                       "uniform_M1000_n256": round(F_uniform(1000, 1.0, 256), 1)}

# 7. phase-6 collapse mechanism: passes over the SFT set
out["phase6_passes"] = {"rows141_steps300_batch16": round(300 * 16 / 141, 1), "rows402_steps300_batch16": round(300 * 16 / 402, 1)}

# 8. KL anchor and rare events: KL(q0||q) <= e  =>  q(E) >= q0(E) * exp(-1 - e/q0(E))
out["kl_floor_factor"] = {f"p0_{p0:g}_eps{e:g}": exp(-1 - e / p0) for p0 in (1e-2, 1e-4, 1e-6) for e in (1e-3, 1e-2)}
# defensive mixture floor: q_mix(E) >= lam*q0(E)  -> effort factor <= 1/lam vs L0 and <= 1/(1-lam) vs pure LoRA
out["mixture_floor"] = {f"lam{lam}": {"vs_L0": round(1 / lam, 2), "vs_pure": round(1 / (1 - lam), 2)} for lam in (0.125, 0.25, 0.5)}
# logit-shift trust region: |dlogit|_inf <= d at every prefix, length L  =>  per-sequence factor within exp(+-2 d L)
out["logit_shift_nats"] = {f"d{d}_L{L}": round(2 * d * L, 2) for d in (0.01, 0.03, 0.05) for L in (40, 80)}

# 9. T9.3 break-even N > D/(mu0-mu_lambda), mu0-mu_lambda ~ B*dp/2 (linear gap)
be = {}
for D in (3600, 7200, 14400):
    for B in (300, 600):
        for dp in (0.1, 0.2, 0.4):
            be[f"D{D}_B{B}_dp{dp}"] = math.ceil(D / (B * dp / 2))
out["break_even_N"] = be

p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "r0_numbers.json")
with open(p, "w", encoding="utf-8") as f:
    json.dump(out, f, indent=1)
print(json.dumps({k: out[k] for k in ("reach_mass_ratio_vs_10x", "ladder_efficiency_needed", "replication_LCB_diff_alpha05",
                                      "distinct_hit", "phase6_passes", "hoeffding_radius", "mixture_floor")}, indent=0))
print({n: (v["min_wins"], round(v["p_at_min"], 4), v["power"]) for n, v in sign.items()})
print({k: (v["best_T"], v["ladder_draws"], v["speedup"]) for k, v in lad.items()})
print({k: v for k, v in be.items() if "D7200" in k})
