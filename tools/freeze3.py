"""Freeze the phase-3 protected layer: protected/phase3/MANIFEST3.sha256 over every phase-3 protected file plus the
pre-registered part of PHASE3_PLAN.md (everything before '## Progress'), and the initial phase-3 incumbent
(C-base: the untrained Qwen3-0.6B with the p3v1 prompts) in protected/phase3/ledger3/ if absent.
Phases 1-2 manifests and ledgers are not touched."""
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
P = LAB / "protected" / "phase3"
FILES = sorted(f.name for f in P.glob("*.py")) + ["facts3.json"]
lines = [f"{hashlib.sha256((P / f).read_bytes()).hexdigest()}  protected/phase3/{f}" for f in FILES]
plan = (LAB / "PHASE3_PLAN.md").read_bytes().split(b"## Progress")[0]
lines.append(f"{hashlib.sha256(plan).hexdigest()}  PHASE3_PLAN.md")
(P / "MANIFEST3.sha256").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
L = P / "ledger3"
L.mkdir(exist_ok=True)
f = L / "incumbent_D3.json"
if not f.exists():
    f.write_text(json.dumps({"id": "C-base-0.6B", "type": "llm", "control": "base", "model": "Qwen3-0.6B",
                             "adapter": None, "prompt_version": "p3v1", "kinds": ["observe", "imply"],
                             "temperature": 0.9, "top_p": 0.95, "max_new_tokens": 40, "seed": 0}, indent=1))
    print("wrote", f.name)
