"""Stage-2 freeze of the phase-7 validation, by the rules of the pre-registration (§3, §4, amendments A4-A7).
Checks the dev outputs, writes the values into §9.2 of the pre-registration, copies the dev selection files into
research/, and writes research/prereg/V7_FREEZE2.json (hashes of the pre-registration and of the frozen code).
Exits 0 only if the freeze was written. Nothing is chosen here: every value is read from the dev selection files.
    python -m tools.v7_stage2"""
from __future__ import annotations

import json
import math
import shutil
import sys
import time

from src import ret7 as R
from tools import v7

PLACE = "*To be filled from the dev outputs.*"


def main():
    sel = json.loads((R.RUNS / "dev" / "select.json").read_text())
    cs = json.loads((R.RUNS / "dev" / "certset_select.json").read_text())
    problems = []
    if not sel["theta0_dev"]["S0_pass"]:
        problems.append("dev sanity gate S0 failed")
    for kind in ("head", "deep"):
        k = sel.get(kind, {})
        for arm in v7.ARMS:
            if arm not in k.get("choice", {}):
                problems.append(f"{kind}: no selection for {arm}")
        if k.get("edge_extension_needed"):
            problems.append(f"{kind}: edge extension pending {k['edge_extension_needed']}")
        if not k.get("trainability_pass"):
            problems.append(f"{kind}: trainability gate not passed ({k.get('trainability_gain')})")
        for arm, rows in k.get("grid", {}).items():
            for kn, r in rows.items():
                if not math.isfinite(r["gain_shrunk"]):
                    problems.append(f"{kind}/{arm}/{kn}: non-finite gain")
    if sel.get("V0", {}).get("lp_failures", 1) != 0 or sum(sel["V0"]["n"].values()) != 120:
        problems.append("V0 gauge incomplete or with LP failures")
    if cs.get("edge_extension_needed") or cs["choice"].get("certw_delta") != sel.get("head", {}).get("choice", {}).get("oscw"):
        problems.append("certified-set selection incomplete or made with another delta")
    # ---- analysis V7 (its own pre-registration; frozen by the same manifest)
    f7 = R.RUNS / "dev" / "v7c_select.json"
    s7 = json.loads(f7.read_text()) if f7.exists() else {}
    if not s7:
        problems.append("V7: no dev selection file")
    else:
        if s7.get("edge_extension_needed"):
            problems.append(f"V7: edge extension pending {s7['edge_extension_needed']}")
        if "test_arm" not in s7:
            problems.append("V7: no test arm selected (a certified arm or a knob grid is incomplete)")
        if not s7.get("trainability_pass"):
            problems.append(f"V7: trainability gate not passed ({s7.get('trainability_gain')})")
        if "mean_floor_arm" not in s7:
            problems.append("V7: frontier curves incomplete (no mean-floor arm; run tools.v7c curve, then select)")
        for arm in ("plain", "null", "projagg", "proj", "kl", "klp", "cert", "projcert"):
            if not s7.get("grid", {}).get(arm):
                problems.append(f"V7: no dev run for {arm}")
    if problems:
        print("STAGE 2 NOT FROZEN:\n  " + "\n  ".join(problems))
        return 2
    pre = R.PREREG / "PHASE7_VALIDATION_PREREG.md"
    text = pre.read_text(encoding="utf-8")
    pre7 = R.PREREG / "PHASE7_V7_PREREG.md"
    text7 = pre7.read_text(encoding="utf-8")
    if PLACE not in text or PLACE not in text7:
        print("STAGE 2 NOT FROZEN: placeholder of section 9.2 (main) or section 10 (V7) not found")
        return 2
    kc, cc = s7["choice"]["kl"], s7["choice"]["cert"]
    row7 = lambda arm, k: s7["grid"][arm][format(k, "g")] if arm in ("kl", "klp", "cert", "projcert") else next(iter(s7["grid"][arm].values()))
    knob7 = {"plain": 0.0, "null": 1e-4, "projagg": 0.0, "proj": 0.0, "kl": kc, "klp": kc, "cert": cc, "projcert": cc}
    L7 = [f"Written by `tools/v7_stage2.py` at {time.strftime('%Y-%m-%d %H:%M:%S')} from `research/v7c_dev_select.json` (a copy of the dev",
          "selection file). Dev numbers are selection data, not evidence.",
          "",
          f"- **Round 1 (dev, seed 0).** Gain {s7['round1']['round1_gain']:.4f} nats on the new test set; largest oscillation on P "
          f"{s7['round1']['osc_max_P']:.5f}; free input dimensions by layer {s7['round1'].get('free_dims_by_layer_first6')}.",
          f"- **Trainability gate.** PLAIN unshrunk gains {s7['trainability_gain']:.4f} nats over theta_1 (gate 0.10): pass.",
          f"- **Selected knobs.** KL beta = {kc:g}; CERT lambda = {cc:g}. Edge extensions applied: "
          f"{json.dumps(json.loads((R.RUNS / 'dev' / 'v7c_ext.json').read_text()) if (R.RUNS / 'dev' / 'v7c_ext.json').exists() else {})}.",
          f"- **Test arm (rule of section 6).** **{s7['test_arm'].upper()}**.",
          "- **Dev table** (seed 0; gain over theta_1 on the dev test set; every grid point is in the JSON):",
          "",
          "  | arm | knob | s* | gain at s* | gain unshrunk | share of P2 below -eps unshrunk | REP prompts below -eps at s* |",
          "  |---|---|---|---|---|---|---|"]
    for arm in ("plain", "kl", "klp", "null", "projagg", "cert", "proj", "projcert"):
        r = row7(arm, knob7[arm])
        L7.append(f"  | {arm.upper()} | {knob7[arm]:g} | {r['s']:.4f} | {r['gain_s']:.4f} | {r.get('gain_1', float('nan')):.4f} | "
                  f"{r['share_P2_below_1']:.3f} | {r['rep_share_below_s']:.4f} |")
    L7 += ["",
           f"- **Mean floor (amendment V7-A2), dev.** Largest scale of {{1, 1/2, 1/4, 1/8, 1/16}} with rho_ret(1) and rho_ret(8) <= 0.025 on CAL, and the gain there: "
           + "; ".join(f"{arm.upper()} s = {row7(arm, knob7[arm]).get('s_rho', 0):g}, gain {row7(arm, knob7[arm]).get('gain_rho', 0):.4f}"
                       for arm in ("plain", "kl", "klp", "null", "projagg", "cert", "proj", "projcert")) + ".",
           f"  **Mean-floor arm: {s7['mean_floor_arm'].upper()}.**",
           "- **Confirmation runs (amendment V7-A1).** PLAIN, KL, NULL, PROJ-AGG and the test arm: seeds 0-2. The other arms: seed 0.",
           "- **Frozen code.** `src/ret7c.py` and `tools/v7c.py`, with the files of the V0-V6 pre-registration; sha256 values in",
           "  `V7_FREEZE2.json`. `tools/v7c_report.py` computes the statistics of section 7 from the stored arrays."]
    pre7.write_text(text7.replace(PLACE, "\n".join(L7)), encoding="utf-8")
    shutil.copyfile(f7, R.LAB / "research" / "v7c_dev_select.json")
    L = [f"Written by `tools/v7_stage2.py` at {time.strftime('%Y-%m-%d %H:%M:%S')} from `research/v7_dev_select.json` and",
         "`research/v7_dev_certset_select.json` (copies of the dev selection files). Dev numbers are selection data, not evidence.",
         "",
         f"- **θ₀ (dev).** Old held-out MLR {sel['theta0_dev']['base_old_test']['MLR']:.3f} → {sel['theta0_dev']['theta0_old_test']['MLR']:.3f}; "
         f"S0 gain {sel['theta0_dev']['S0_gain_nats']:.3f} nats (pass).",
         f"- **Trainability gate.** PLAIN unshrunk: head {sel['head']['trainability_gain']:.3f} nats (gate 0.05), "
         f"deep {sel['deep']['trainability_gain']:.3f} nats (gate 0.10). Both pass; no learning-rate amendment.",
         "- **Selected knob values** (gain after shrink on the dev test set, seed 0, ε = 0.05; all grid points in the JSON):",
         "",
         "  | arm | head: value | head: gain | deep: value | deep: gain |",
         "  |---|---|---|---|---|"]
    names = {"osc": "OSC λ", "kl": "KL β", "null": "NULL tol", "plain": "PLAIN step fraction", "oscw": "OSC-W δ"}
    for arm in v7.ARMS:
        row = []
        for kind in ("head", "deep"):
            c = sel[kind]["choice"][arm]
            row += [f"{c:g}", f"{sel[kind]['grid'][arm][f'{c:g}']['gain_shrunk']:.4f}"]
        L.append(f"  | {names[arm]} | " + " | ".join(row) + " |")
    L += ["",
          f"  OSC-W uses λ = {sel['head']['choice']['oscw_lambda']:g} (head) and λ = {sel['deep']['choice']['oscw_lambda']:g} (deep), the values selected for OSC.",
          f"  Edge extensions applied (A4): {json.dumps(v7._ext())}.",
          f"- **V6 (A7), head.** CERT λ = {cs['choice']['cert']:g} (dev gain at the certified-set floor "
          f"{cs['grid']['cert'][format(cs['choice']['cert'], 'g')]['gain']:.3f}); CERT-W λ = {cs['choice']['certw']:g}, δ = {cs['choice']['certw_delta']:g} "
          f"(dev gain {cs['grid']['certw'][format(cs['choice']['certw'], 'g')]['gain']:.3f}).",
          f"- **V0 gauge on dev** (εγ at ε = 0.05, medians): near {sel['V0']['median_eps_gamma']['near']:.3f}, new family "
          f"{sel['V0']['median_eps_gamma']['far_newfam']:.3f}, WORD8 {sel['V0']['median_eps_gamma']['far_word8']:.3f}; "
          f"far pooled {sel['V0']['median_far_pooled']:.3f}; ratio far/near {sel['V0']['ratio_far_near']:.3f}.",
          f"- **V2 thresholds by the rule of §4.** τ_near = {sel['V0']['tau_near']:.3f}, τ_far = {sel['V0']['tau_far']:.3f}; "
          f"threshold prediction formed: **{sel['V0']['threshold_prediction_formed']}**.",
          "- **Deep shrink.** Values above are after the log-scale re-shrink of amendment A8.",
          "- **Frozen code.** `src/ret7.py`, `tools/v7.py`, `tools/v7_certset.py`, `src/ret7c.py`, `tools/v7c.py`; sha256 values in `V7_FREEZE2.json`, checked by",
          "  `src.ret7.require_frozen()` before every confirmation step and by `tests/test_ret7.py`."]
    pre.write_text(text.replace(PLACE, "\n".join(L)), encoding="utf-8")
    shutil.copyfile(R.RUNS / "dev" / "select.json", R.LAB / "research" / "v7_dev_select.json")
    shutil.copyfile(R.RUNS / "dev" / "certset_select.json", R.LAB / "research" / "v7_dev_certset_select.json")
    v7.cmd_freeze2(None)
    print("STAGE 2 FROZEN")
    return 0


if __name__ == "__main__":
    sys.exit(main())
