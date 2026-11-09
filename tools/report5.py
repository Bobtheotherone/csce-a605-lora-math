"""Phase 5 summary tables (descriptive): calibration ladder and exploration rounds.

python -m tools.report5  ->  runs5/analysis/summary5.json and a markdown table on stdout
"""
from __future__ import annotations

import json
from pathlib import Path


def load(p):
    return json.loads(Path(p).read_text())


def arm_table(files):
    rows = {}
    settled = {}
    for f in files:
        d = load(f)
        arm = d["spec"]["id"]
        r = rows.setdefault(arm, {"laws": 0, "solved": 0, "calls": 0, "secs": 0.0, "proposals": 0, "parse": []})
        r["laws"] += d["n_laws"]
        r["solved"] += d["solved"]
        r["calls"] += d["calls"]
        r["secs"] += d["secs_total"]
        r["proposals"] += sum(x["n_hints"] for x in d["laws"])
        if d.get("parse_rate") is not None:
            r["parse"].append(d["parse_rate"])
        for x in d["laws"]:
            if x["first"] is not None:
                settled.setdefault(arm, set()).add(x["key"])
    arms = sorted(rows)
    for a in arms:
        others = set().union(*[settled.get(b, set()) for b in arms if b != a]) if len(arms) > 1 else set()
        rows[a]["unique"] = len(settled.get(a, set()) - others)
        rows[a]["parse"] = round(sum(rows[a]["parse"]) / len(rows[a]["parse"]), 3) if rows[a]["parse"] else None
    return rows, {a: sorted(s) for a, s in settled.items()}


def md(rows, title):
    out = [f"### {title}", "", "| arm | laws | settled | unique | proposals | checker calls | parse rate | secs |",
           "|---|---|---|---|---|---|---|---|"]
    for a, r in sorted(rows.items()):
        out.append(f"| {a} | {r['laws']} | {r['solved']} | {r['unique']} | {r['proposals']} | {r['calls']} | "
                   f"{r['parse']} | {round(r['secs'])} |")
    return "\n".join(out)


def main():
    res = {}
    lad = sorted(Path("runs5/ladder").glob("*_calib32_k64.json"))
    if lad:
        rows, settled = arm_table(lad)
        res["ladder"] = {"rows": rows, "settled": settled}
        k1 = Path("runs5/ladder/k1.json")
        if k1.exists():
            res["ladder"]["K1"] = load(k1)["K1"]
        print(md(rows, "Calibration ladder (32 Trace-Tree laws, k = 64; hint settlements only, base step separate)"))
    ex = sorted(Path("runs5/explore").glob("*_r*.json"))
    if ex:
        rows, settled = arm_table(ex)
        res["explore"] = {"rows": rows, "settled": {a: len(s) for a, s in settled.items()}}
        print()
        print(md(rows, "Exploration rounds (fresh generator laws, HARD tier, k = 64)"))
    Path("runs5/analysis").mkdir(parents=True, exist_ok=True)
    Path("runs5/analysis/summary5.json").write_text(json.dumps(res, indent=1, default=list))


if __name__ == "__main__":
    main()
