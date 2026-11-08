"""Freeze the protected layer: write protected/MANIFEST.sha256 and the initial select incumbents (once)."""
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
P = LAB / "protected"
files = sorted(p for p in P.rglob("*") if p.is_file() and "ledger" not in p.parts and "__pycache__" not in p.parts
               and p.name != "MANIFEST.sha256")
lines = [f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(LAB).as_posix()}" for p in files]
(P / "MANIFEST.sha256").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
L = P / "ledger"
L.mkdir(exist_ok=True)
st = json.loads((LAB / "state.json").read_text())
for tr in ["R", "T", "F"]:
    f = L / f"incumbent_{tr}.json"
    if not f.exists():
        f.write_text(json.dumps(st["tracks"][tr]["incumbent"]["spec"], indent=1))
        print("wrote", f.name)
