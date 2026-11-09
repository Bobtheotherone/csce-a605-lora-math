"""Markdown table of the phase-4 free-split bursts from state.json["phase4"]["bursts"] (script-computed numbers)."""
from __future__ import annotations

import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]


def main():
    st = json.loads((LAB / "state.json").read_text(encoding="utf-8"))
    rows = ["| # | system | work tasks | proposals | parse | Y_iv (LOOP) | Y | best discovery (explained/600, finder clusters) |",
            "|---|---|---|---|---|---|---|---|"]
    for b in st["phase4"]["bursts"]:
        d = max(b["discoveries"], key=lambda x: (x["explained"], x["finder_clusters"]), default=None)
        best = f"{d['law']} ({d['explained']}, {d['finder_clusters']})" if d else "—"
        rows.append(f"| {b['burst']} | {b['spec']} | {b['work_tasks']} | {b['proposals']} | {b['parse_rate']} | "
                    f"{b['Y_iv_by_class'].get('LOOP', 0)} | {b['Y']} | {best} |")
    print("\n".join(rows))


if __name__ == "__main__":
    main()
