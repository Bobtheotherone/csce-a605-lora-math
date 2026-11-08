"""PROTECTED (phase 2). Data access for the phase-2 benchmark (families2.py), with the same discipline as data.py.

  free   : 'search' (in-family BOOL3/SET12/MAT2F3/PERM5; folds A/B by cluster hash) and 't-search' (held-out
           TERN5/PART16; for EVALUATION only — phase-2 training code must never fit on t-search)
  gated  : 'select' / 't-select'   -> only protected.gate2 (token-guarded, ledgered, budgeted)
  fresh  : 'fresh' (4 sets) / 't-fresh' (2 larger sets) -> only protected.confirm2 (single use, ledgered)
  sealed : 'sealed' / 't-sealed'   -> never read by this repository (protected/make_sealed2.py is for the human)
Phase-1 pools are untouched; phase-1 SEARCH data stays available through protected.data.load_repair.
Tasks come from the frozen phase-1 generator (repair_tasks.enumerate_tasks); pools are re-assigned here with a new
salt, so phase-2 splits are independent of phase 1.
"""
from __future__ import annotations

import functools
import hashlib
import json
import time
from pathlib import Path

from .data import CACHE, LAB, fold_of, public_view  # noqa: F401  (public_view re-exported)
from .families2 import TRANSFER2, build_families2
from .repair_tasks import enumerate_tasks

LEDGER2 = LAB / "protected" / "ledger2"
SALT2 = "md-lab-v2|"
N_FRESH = {"fresh": 4, "t-fresh": 2}
FREE = {"search", "t-search"}

_GATE2_TOKEN = object()


def pool2_of(cluster: str, family: str) -> str:
    b = int(hashlib.sha256((SALT2 + cluster).encode()).hexdigest(), 16) % 100
    pool = "search" if b < 40 else "select" if b < 60 else "sealed" if b < 80 else "fresh"
    return ("t-" + pool) if family in TRANSFER2 else pool


def fresh2_set_of(cluster: str, pool: str) -> int:
    return int(hashlib.sha256(("md-lab-v2-freshset|" + cluster).encode()).hexdigest(), 16) % N_FRESH[pool]


def _code_hash() -> str:
    h = hashlib.sha256()
    for f in ["families.py", "families2.py", "repair_tasks.py", "data2.py"]:
        h.update((Path(__file__).parent / f).read_bytes())
    return h.hexdigest()[:12]


@functools.lru_cache(maxsize=1)
def _all2():
    ts = enumerate_tasks(build_families2())
    for t in ts:
        t["pool"] = pool2_of(t["cluster"], t["family"])
        t["fold"] = fold_of(t["cluster"])
        t["phase"] = 2
    return ts


def load_repair2(pool: str = "search", fold: str | None = None) -> list:
    if pool not in FREE:
        raise PermissionError(f"phase-2 pool {pool!r} is not free: select only via protected.gate2, fresh only via "
                              f"protected.confirm2, sealed never")
    CACHE.mkdir(parents=True, exist_ok=True)
    p = CACHE / f"repair2-{pool}-{_code_hash()}.json"
    if p.exists():
        ts = json.loads(p.read_text())
    else:
        ts = [t for t in _all2() if t["pool"] == pool]
        p.write_text(json.dumps(ts))
    return [t for t in ts if fold is None or t["fold"] == fold]


def _gated_load2(pool: str, token) -> list:
    if token is not _GATE2_TOKEN:
        raise PermissionError("phase-2 gated pools are only readable by protected.gate2 / protected.confirm2")
    if pool not in {"select", "t-select"}:
        raise PermissionError("not a phase-2 select pool")
    return [dict(t) for t in _all2() if t["pool"] == pool]


def fresh_use2(pool: str, set_id: int, purpose: str, candidate: str, token) -> list:
    if token is not _GATE2_TOKEN:
        raise PermissionError("phase-2 fresh sets are only readable by protected.confirm2")
    if pool not in N_FRESH or not 0 <= set_id < N_FRESH[pool]:
        raise PermissionError("not a phase-2 fresh set")
    LEDGER2.mkdir(parents=True, exist_ok=True)
    led = LEDGER2 / "fresh_uses.jsonl"
    used = [json.loads(l) for l in led.read_text().splitlines()] if led.exists() else []
    if any(u["pool"] == pool and u["set_id"] == set_id for u in used):
        raise PermissionError(f"phase-2 fresh set {pool}/{set_id} already used; fresh sets are never reused")
    with led.open("a") as f:
        f.write(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "pool": pool, "set_id": set_id,
                            "purpose": purpose, "candidate": candidate}) + "\n")
    return [dict(t) for t in _all2() if t["pool"] == pool and fresh2_set_of(t["cluster"], pool) == set_id]
