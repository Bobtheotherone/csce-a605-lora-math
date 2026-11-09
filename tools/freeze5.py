"""Freeze phase 5: SHA-256 of the protected layer, proposer code, specs, training data and trained artifacts.

python -m tools.freeze5            writes protected/phase5/MANIFEST5.sha256 (refuses to overwrite)
python -m tools.freeze5 --verify   checks every listed file
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
MAN = LAB / "protected/phase5/MANIFEST5.sha256"
FILES = sorted(
    [p for p in (LAB / "protected/phase5").glob("*.py")]
    + [LAB / x for x in ("src/discover5.py", "src/qwen5.py", "src/tiny5.py", "tools/burst5.py", "tools/ladder5.py",
                         "tools/screen5.py", "tools/sft5.py", "tools/train5.py", "tools/open5.py",
                         "tools/indep_check5.py", "tools/mkspecs5.py", "runs5/sft/sft5.json",
                         "artifacts/phase5/L2-r32/lora.pt", "artifacts/phase5/L1-tiny/tiny.pt",
                         "runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json")]
    + sorted((LAB / "specs5").glob("*.json")))


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    if "--verify" in sys.argv:
        bad = 0
        for line in MAN.read_text().splitlines():
            h, rel = line.split("  ", 1)
            p = LAB / rel
            if not p.exists() or sha(p) != h:
                bad += 1
                print("CHANGED", rel)
        print("manifest OK" if not bad else f"{bad} changed")
        sys.exit(1 if bad else 0)
    if MAN.exists():
        sys.exit("MANIFEST5 exists: refusing to overwrite")
    missing = [str(p) for p in FILES if not p.exists()]
    if missing:
        sys.exit(f"missing: {missing}")
    lines = [f"{sha(p)}  {p.relative_to(LAB).as_posix()}" for p in FILES]
    MAN.write_text("\n".join(lines) + "\n")
    print(f"wrote {MAN.name}: {len(lines)} files; manifest sha256 {sha(MAN)}")


if __name__ == "__main__":
    main()
