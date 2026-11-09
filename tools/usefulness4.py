"""Usefulness numbers (v4) of the LoRA's free-split discoveries, straight from the stored certified records, plus the
Lean Tier-A status (runs3/analysis/lean_ext_p4_lora_free.json) and the independent re-check (runs4/vetting/pre_*.json).

    python -m tools.usefulness4        -> runs4/analysis/usefulness4.json + a markdown table on stdout
"""
from __future__ import annotations

import glob
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
SYSTEMS = ["S-4B-r32-L", "B-4B-uni-L", "S-4B-r32-L-o2", "B-4B-uni-L-o2", "M-4B-sb-L"]


def main():
    lean = json.loads((LAB / "runs3/analysis/lean_ext_p4_lora_free.json").read_text())
    rows, out = {}, {}
    for s in SYSTEMS:
        f = sorted(glob.glob(str(LAB / f"runs4/{s}/burst-*/certified_*.json")))[-1]
        for k, r in json.loads(Path(f).read_text()).items():
            u = r.get("useful4", {})
            if r["status"] == "certified" and u.get("useful"):
                cls, key = k.split("||")
                rec = rows.setdefault(key, {"class": cls, "systems": [], "explained": u["explained"], "n": u["n_targets"],
                                            "lcb": [], "m": [], "D": [], "horizon": [], "finders": 0,
                                            "lean_all_loops": lean.get(k, {}).get("lifted"), "examples": u["examples"]})
                rec["systems"].append(s)
                rec["lcb"].append(round(u["lcb"], 4))
                rec["m"].append(u.get("m_tests"))
                rec["D"].append(round(u["cost"], 1))
                rec["horizon"].append(round(u["breakeven_horizon"]))
                rec["finders"] = max(rec["finders"], len(r["finders"]))
    for key, r in rows.items():
        out[key] = r
    (LAB / "runs4/analysis/usefulness4.json").write_text(json.dumps(out, indent=1))
    print("| law (LOOP) | found by | newly explained (T-search) | LCB (alpha/m) | D | break-even horizon | Lean, all loops |")
    print("|---|---|---|---|---|---|---|")
    for key, r in sorted(out.items(), key=lambda x: (-x[1]["explained"], -len(x[1]["systems"]))):
        print(f"| {key} | {len(r['systems'])} systems | {r['explained']}/{r['n']} | {min(r['lcb'])}–{max(r['lcb'])} | "
              f"{min(r['D'])}–{max(r['D'])} | {min(r['horizon'])}–{max(r['horizon'])} | {r['lean_all_loops']} |")


if __name__ == "__main__":
    main()
