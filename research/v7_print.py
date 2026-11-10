"""compact tables from research/v7_results_<setting>.json.  python research/v7_print.py confirm|dev"""
import json, os, sys

s = sys.argv[1] if len(sys.argv) > 1 else "confirm"
R = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"v7_results_{s}.json")))
f = lambda x, n=4: "nan" if x is None else f"{x:.{n}f}"
print("setting", R["setting"], R["time"], "choices", json.dumps(R["choices"]))
t0 = R["theta0"]
print(f"theta0: S0 gain {f(t0['S0_gain_nats'])} pass {t0['S0_pass']}; old held-out MLR base {f(t0['base_old_test']['MLR'])} -> theta0 {f(t0['theta0_old_test']['MLR'])}")
if "V2" in R:
    v = R["V2"]
    print("\nV2/V0 gauge (eps*gamma at eps=0.05):")
    for g in v["n"]:
        print(f"  {g:12s} n={v['n'][g]:3d} median {f(v['median_eps_gamma'][g], 3)} IQR [{f(v['q25_q75'][g][0], 3)}, {f(v['q25_q75'][g][1], 3)}] median |phi| {v['median_phi_norm'][g]:.0f}")
    print(f"  median far {f(v['median_far'], 3)} near {f(v['median_near'], 3)} ratio {f(v['median_far'] / v['median_near'], 3)} MW p {v['mannwhitney_p_far_gt_near']:.2e} max gap {v['max_duality_gap']:.1e} LP failures {v['lp_failures']}")
    if "verdict" in v:
        print(f"  tau_near {f(v['tau_near'], 3)} tau_far {f(v['tau_far'], 3)} formed {v['formed']} ordering {v['ordering_test_pass']} thresholds {v['threshold_test_pass']} VERDICT {v['verdict']}")
if "V1" in R:
    print("\nV1:", json.dumps(R["V1"]))
for key in ("V3_head", "V5_deep"):
    if key not in R:
        continue
    b = R[key]
    print(f"\n{key}: base new-test {json.dumps({k: round(v, 4) for k, v in b['base_new_test'].items()})}")
    for ek in ("eps0.05", "eps0.2"):
        if ek not in b:
            continue
        r = b[ek]
        print(f" {ek}:")
        for arm, a in r["arms"].items():
            oh = a.get("old_heldout", {})
            fr = a.get("frontier_ratio", {})
            print(f"  {arm:6s} seeds {a['n_seeds']} gain {f(a['gain'])} CI [{f(a['gain_ci95'][0])}, {f(a['gain_ci95'][1])}] p {a['gain_p']:.4f} "
                  f"s* {f(min(a['s_star']), 4)}..{f(max(a['s_star']), 4)} osc1max {f(max(a['osc_before_shrink_max']), 3)} "
                  f"dlnQ {f(a.get('mean_neg_lnQ_gain'))} logodds {f(a.get('log_odds_gain_mean'))} "
                  f"| old dMLR {f(oh.get('dMLR'))} rho1 {f((oh.get('rho_ret') or {}).get('B1'))} rho64 {f((oh.get('rho_ret') or {}).get('B64'))} gen {oh.get('generalises')} "
                  f"| frontier med {f(fr.get('median'))} max {f(fr.get('max'))}")
            print(f"         per seed {[round(x, 4) for x in a['gain_per_seed']]} by family {json.dumps({k: round(v, 4) for k, v in a['gain_by_family'].items()})} info {json.dumps(a.get('info', {}))}")
        for h in ("H_osc", "H_oscw"):
            if h in r:
                print(f"  {h}: VERDICT {r[h]['verdict']}")
                for c, x in r[h]["comparisons"].items():
                    print(f"     vs {c:5s} D {f(x['D'])} CI [{f(x['ci95'][0])}, {f(x['ci95'][1])}] p_test_better {x['p_test_better']:.4f} holm {x['holm_test_better']} | p_control_better {x['p_control_better']:.4f} holm {x['holm_control_better']} | seeds {x['seed_signs_test_better']}")
        if "oscw_minus_osc_gain" in r:
            print(f"  oscw - osc gain: {f(r['oscw_minus_osc_gain']['D'])} CI {[round(x, 4) for x in r['oscw_minus_osc_gain']['ci95']]}")
if "V4" in R:
    v = R["V4"]
    print(f"\nV4: n {v['n_tasks']} radius {f(v['radius'])} min coverage {f(v['min_coverage'], 3)} valid {v['valid']} useful {v['useful']} (n small-target {v['n_small_target']}) "
          f"false-accepts ok {v['false_accepts_ok']} (n big-target {v['n_big_target']}) median slack head {f(v['median_slack_head'])} deep {f(v['median_slack_deep'])}")
    for k, a in v["adapters"].items():
        print(f"  {k:34s} target {f(a['target_max_rho_ret'])} rho1 {f(a['rho_ret_B1'])} bound {f(a['median_bound'])} cov {f(a['coverage'], 3)} accept {f(a['accept_rate'], 3)}")
