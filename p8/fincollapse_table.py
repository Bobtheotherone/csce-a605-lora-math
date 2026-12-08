"""p8/fincollapse_table.py -- role A1: result tables computed from the stored run files (runs8/swarm/A1/*.jsonl).

    python -m p8.fincollapse_table                 summary of every dev_*/tgt_* file and every lean_* file
    python -m p8.fincollapse_table --rows FILE     one line per row of one file
"""
from __future__ import annotations

import argparse
import json
import statistics
from collections import Counter
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A1"


def load(p: Path) -> list:
    return [json.loads(x) for x in p.read_text(encoding="utf-8").splitlines() if x.strip()]


def summary(p: Path) -> str:
    rows = load(p)
    lines = []
    for part, sel in (("all", lambda r: True), ("tune", lambda r: not r.get("held_out")),
                      ("held-out", lambda r: r.get("held_out"))):
        rs = [r for r in rows if sel(r)]
        if not rs:
            continue
        col = [r for r in rs if r["status"] == "collapse"]
        chk = [r for r in col if r.get("checked")]
        fin = [r for r in chk if r.get("uses_fininv")]
        dual = [r for r in chk if r.get("side") == "dual"]
        st = Counter(r["status"].split(":")[0] for r in rs)
        secs = [r["secs"] for r in chk]
        med = round(statistics.median(secs), 3) if secs else None
        cpu = round(sum(r.get("cpu_s", 0) for r in rs), 1)
        lines.append(f"  {part:9s} n={len(rs):4d}  collapse={len(col):4d}  checker-accepted={len(chk):4d}  "
                     f"uses FININV={len(fin):4d}  via dual={len(dual):3d}  median secs (proved)={med}  "
                     f"cpu_s total={cpu}  status={dict(st)}")
    return f"{p.name}\n" + "\n".join(lines)


def lean_summary(p: Path) -> str:
    rows = load(p)
    ok = sum(1 for r in rows if r.get("lean_ok"))
    files = sorted({(r["lean_file"], r["lean_sha256"], r["batch_final_ok"]) for r in rows})
    s = f"{p.name}: {ok} of {len(rows)} certificates kernel-accepted"
    for f, h, fo in files:
        s += f"\n    {f}  sha256 {h}  final file exit 0: {fo}"
    fails = Counter(r["reason"] for r in rows if not r.get("lean_ok"))
    if fails:
        s += f"\n    failures: {dict(fails)}"
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rows")
    a = ap.parse_args()
    if a.rows:
        for r in load(LAB / a.rows):
            print(r["id"], r["status"], r.get("side"), r.get("checked"), r.get("uses_fininv"), r.get("n_eqs"),
                  r.get("secs"), r.get("law"))
        return
    for p in sorted(OUT.glob("dev_*.jsonl")) + sorted(OUT.glob("tgt_*.jsonl")):
        print(summary(p))
    for p in sorted(OUT.glob("lean_*.jsonl")):
        print(lean_summary(p))


if __name__ == "__main__":
    main()
