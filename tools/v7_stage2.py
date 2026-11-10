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
    if problems:
        print("STAGE 2 NOT FROZEN:\n  " + "\n  ".join(problems))
        return 2
    pre = R.PREREG / "PHASE7_VALIDATION_PREREG.md"
    text = pre.read_text(encoding="utf-8")
    if PLACE not in text:
        print("STAGE 2 NOT FROZEN: placeholder of section 9.2 not found")
        return 2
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
          "- **Frozen code.** `src/ret7.py`, `tools/v7.py`, `tools/v7_certset.py`; sha256 values in `V7_FREEZE2.json`, checked by",
          "  `src.ret7.require_frozen()` before every confirmation step and by `tests/test_ret7.py`."]
    pre.write_text(text.replace(PLACE, "\n".join(L)), encoding="utf-8")
    shutil.copyfile(R.RUNS / "dev" / "select.json", R.LAB / "research" / "v7_dev_select.json")
    shutil.copyfile(R.RUNS / "dev" / "certset_select.json", R.LAB / "research" / "v7_dev_certset_select.json")
    v7.cmd_freeze2(None)
    print("STAGE 2 FROZEN")
    return 0


if __name__ == "__main__":
    sys.exit(main())
