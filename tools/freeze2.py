"""Freeze the phase-2 protected layer: protected/MANIFEST2.sha256 over the phase-2 files (the phase-1 files keep
their own manifest and are not modified), and the initial phase-2 incumbents (P0) in protected/ledger2/."""
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
P = LAB / "protected"
FILES = ["families2.py", "data2.py", "ladder2.py", "gate2.py", "gate2_config.json", "confirm2.py", "make_sealed2.py",
         "test_protected2.py"]
lines = [f"{hashlib.sha256((P / f).read_bytes()).hexdigest()}  protected/{f}" for f in FILES]
(P / "MANIFEST2.sha256").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
L = P / "ledger2"
L.mkdir(exist_ok=True)
for tr in ["R2", "T2"]:
    f = L / f"incumbent_{tr}.json"
    if not f.exists():
        f.write_text(json.dumps({"id": "P0", "type": "t64_random", "seed": 0}, indent=1))
        print("wrote", f.name)
