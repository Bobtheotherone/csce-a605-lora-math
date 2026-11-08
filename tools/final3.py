"""Post-loop analyses of phase 3 (CPU): final paired comparison of every system on the burst subset, transport and
Lean lifting (frozen and corrected portfolios) of every certified law found on the search split.

    python -m tools.final3"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
PY = sys.executable


def burst_dir(sysdir):
    """latest burst directory of a system that contains a certified file."""
    ds = sorted(d for d in (LAB / "runs3" / sysdir).glob("burst-*") if any(d.glob("certified_*.json")))
    return ds[-1] if ds else None


def main():
    pairs = []
    order = [("C-base", "C-base-0.6B"), ("C-act", "C-act-0.6B"), ("C-tot", "C-tot-0.6B"), ("C-shuf", "C-shuf-0.6B"),
             ("B1", "B1-0.6B"), ("B1-uniform", "B1-uniform"), ("B1-dual", "B1-dual"), ("RL1", "RL1-0.6B"),
             ("S-1.7B", "S-1.7B-r16")]
    for name, sysdir in order:
        d = burst_dir(sysdir)
        if d is not None:
            pairs.append(f"{name}={d.relative_to(LAB).as_posix()}")
    for name in ("C-stat", "C-rand", "C-brute", "S-obstr"):
        d = LAB / "runs3" / name / "search-b10"
        if d.exists():
            pairs.append(f"{name}={d.relative_to(LAB).as_posix()}")
    print("compare:", pairs, flush=True)
    subprocess.run([PY, "-m", "tools.compare3", "final", *pairs], cwd=LAB, check=True, stdout=subprocess.DEVNULL)
    dirs = sorted({str(p.parent.relative_to(LAB)) for p in (LAB / "runs3").glob("*/search-*/certified_*.json")} |
                  {str(p.parent.relative_to(LAB)) for p in (LAB / "runs3").glob("*/burst-*/certified_*.json")})
    print("dirs:", len(dirs), flush=True)
    subprocess.run([PY, "-m", "tools.transport3", *dirs], cwd=LAB, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([PY, "-m", "tools.lean_search3", "all_search", *dirs], cwd=LAB, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([PY, "-m", "tools.lean_ext3", "all_search", *dirs], cwd=LAB, check=True, stdout=subprocess.DEVNULL)
    for f in ("lean_all_search.json", "lean_ext_all_search.json"):
        j = json.loads((LAB / "runs3" / "analysis" / f).read_text())
        n = sum(1 for k in j if k != "_meta")
        ok = sum(1 for k, v in j.items() if k != "_meta" and v.get("lifted"))
        print(f, ok, "/", n, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
