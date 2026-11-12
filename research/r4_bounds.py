"""Phase 7, V7 pre-registration section 2: numeric check of the success bound that follows from a per-prompt bound
on the certified log-odds (CPU, seconds).  Claim [D]: if the log-odds of the certified set at a prompt fall by at
most eps, then for an i.i.d. sampler with budget B the success probability 1-(1-Q)^B falls
  by at most tanh(eps/4) when B = 1 (attained), and by less than (e^eps - 1)/e for every B.
Worst case at given Q: Q' = Q e^-eps / (1 - Q + Q e^-eps).
Run from lab/:  python research/r4_bounds.py  -> research/r4_bounds.json"""
import json, math, os
import numpy as np

out = {"claim": "drop <= tanh(eps/4) for B=1; drop < (e^eps-1)/e for all B", "rows": []}
Q = np.concatenate([np.linspace(1e-9, 1e-3, 200001), np.linspace(1e-3, 1 - 1e-9, 2000001)])
for eps in (0.01, 0.05, 0.1, 0.1275, 0.2, 0.5, 1.0):
    Qw = Q * math.exp(-eps) / (1 - Q + Q * math.exp(-eps))
    worst = {}
    for B in (1, 2, 4, 8, 16, 64, 256, 1024, 4096, 65536):
        worst[B] = float(((1 - Qw) ** B - (1 - Q) ** B).max())
    row = {"eps": eps, "tanh_eps_over_4": math.tanh(eps / 4), "bound_all_B": (math.exp(eps) - 1) / math.e,
           "worst_drop_by_B": worst, "B1_tight": abs(worst[1] - math.tanh(eps / 4)) < 1e-9,
           "all_B_below_bound": all(v < (math.exp(eps) - 1) / math.e for v in worst.values())}
    out["rows"].append(row)
    print(f"eps {eps:<7g} B=1 worst {worst[1]:.6f} tanh(eps/4) {row['tanh_eps_over_4']:.6f} | max over B {max(worst.values()):.6f} "
          f"bound {(math.exp(eps) - 1) / math.e:.6f} | ok {row['B1_tight'] and row['all_B_below_bound']}")
out["largest_eps_with_bound_below_0.05"] = math.log(1 + 0.05 * math.e)
print("largest eps whose all-B bound is <= 0.05:", round(out["largest_eps_with_bound_below_0.05"], 4))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r4_bounds.json"), "w"), indent=1)
