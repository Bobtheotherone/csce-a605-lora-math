"""PROTECTED (phase 2). Acceptance-ladder state, fixing the phase-1 ordering bug (erratum 2026-11-08 00:35).

Phase 1: the gate promoted a candidate to incumbent on select PASS, before fresh confirmation.
Phase 2: select PASS only records a PENDING candidate; protected.confirm2 compares it with the unchanged incumbent on
a fresh set and promotes it only if CONFIRMED.  Pure functions over a ledger directory (unit-tested)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


def spec_sha(spec: dict) -> str:
    return hashlib.sha256(json.dumps(spec, sort_keys=True).encode()).hexdigest()[:16]


def incumbent(ledger: Path, track: str) -> dict:
    return json.loads((ledger / f"incumbent_{track}.json").read_text())


def set_pending(ledger: Path, track: str, spec: dict, when: str) -> None:
    (ledger / f"pending_{track}.json").write_text(json.dumps({"spec": spec, "sha": spec_sha(spec), "select_pass": when},
                                                              indent=1))


def pending_matches(ledger: Path, track: str, spec: dict) -> bool:
    p = ledger / f"pending_{track}.json"
    return p.exists() and json.loads(p.read_text())["sha"] == spec_sha(spec)


def promote(ledger: Path, track: str, spec: dict) -> None:
    (ledger / f"incumbent_{track}.json").write_text(json.dumps(spec, indent=1))
    p = ledger / f"pending_{track}.json"
    if p.exists():
        p.unlink()
