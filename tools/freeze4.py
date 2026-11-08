"""Freeze the phase-4 protected layer: protected/phase4/MANIFEST4.sha256 over every phase-4 protected file, the
pre-registered part of PHASE4_PLAN.md (everything before '## Progress') and the built target-pool cache (so the pools
are frozen too); and the initial phase-4 incumbent (C-base-4B: untrained Qwen3-4B, p3v1 prompts, fp16 accumulation)
in protected/phase4/ledger4/ if absent.  Phases 1-3 manifests and ledgers are not touched."""
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
P = LAB / "protected" / "phase4"
FILES = sorted(f.name for f in P.glob("*.py"))
lines = [f"{hashlib.sha256((P / f).read_bytes()).hexdigest()}  protected/phase4/{f}" for f in FILES]
plan = (LAB / "PHASE4_PLAN.md").read_bytes().split(b"## Progress")[0]
lines.append(f"{hashlib.sha256(plan).hexdigest()}  PHASE4_PLAN.md")
caches = sorted((LAB / "cache" / "phase3").glob("targets4-*.json"))
assert len(caches) == 1, f"expected exactly one built target cache, found {len(caches)}"
lines.append(f"{hashlib.sha256(caches[0].read_bytes()).hexdigest()}  cache/phase3/{caches[0].name}")
(P / "MANIFEST4.sha256").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
Ld = P / "ledger4"
Ld.mkdir(exist_ok=True)
f = Ld / "incumbent_D4.json"
if not f.exists():
    f.write_text(json.dumps({"id": "C-base-4B", "type": "llm", "control": "base", "model": "Qwen3-4B",
                             "adapter": None, "prompt_version": "p3v1", "kinds": ["observe", "imply"],
                             "temperature": 0.9, "top_p": 0.95, "max_new_tokens": 40, "seed": 0,
                             "precision": "fp16acc"}, indent=1))
    print("wrote", f.name)
