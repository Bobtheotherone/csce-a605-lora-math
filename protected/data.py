"""PROTECTED. The only data-access path; it enforces the split discipline.

  free   : repair 'search' (folds A/B by cluster hash), transfer 't-search', FDE 'search' (folds by id hash)
  gated  : 'select' / 't-select' / FDE 'select'  -> only protected.gate (token-guarded, ledgered, budgeted)
  fresh  : 'fresh' / 't-fresh' / FDE 'fresh'     -> only protected.confirm via fresh_use() (each set used once, ledgered)
  sealed : 'sealed' / 't-sealed' / FDE 'sealed'  -> never loaded by this repository (make_sealed.py is for the human)

Free pools are cached on disk, keyed by a hash of the generator code (cache invalidates when generators change).
"""
from __future__ import annotations

import functools
import hashlib
import json
import time
from pathlib import Path

from . import fde
from .families import build_families
from .repair_tasks import enumerate_tasks

LAB = Path(__file__).resolve().parents[1]
LEDGER = LAB / "protected" / "ledger"
CACHE = LAB / "cache"

FREE_REPAIR = {"search", "t-search"}
FREE_FDE = {"search"}
N_FRESH_SETS = 4

PUBLIC_REPAIR = ["id", "family", "axiom", "universe", "axiom_text", "P", "Q", "candidates", "P_text", "Q_text",
                 "cand_text", "countermodel", "cm_profile", "prop_text", "cluster"]
PUBLIC_FDE = ["id", "kind", "atoms", "reports", "formula", "premises", "conclusion", "depth"]

_GATE_TOKEN = object()      # only protected.gate / protected.confirm may pass this


def _code_hash() -> str:
    h = hashlib.sha256()
    for f in ["families.py", "repair_tasks.py", "fde.py", "data.py"]:
        h.update((Path(__file__).parent / f).read_bytes())
    return h.hexdigest()[:12]


def fold_of(key: str) -> str:
    return "A" if int(hashlib.sha256(("md-lab-fold|" + key).encode()).hexdigest(), 16) % 2 == 0 else "B"


def fresh_set_of(key: str) -> int:
    return int(hashlib.sha256(("md-lab-freshset|" + key).encode()).hexdigest(), 16) % N_FRESH_SETS


def public_view(task: dict) -> dict:
    keys = PUBLIC_REPAIR if "candidates" in task else PUBLIC_FDE
    return {k: task[k] for k in keys if k in task}


@functools.lru_cache(maxsize=1)
def _repair_all():
    ts = enumerate_tasks(build_families())
    for t in ts:
        t["fold"] = fold_of(t["cluster"])
    return ts


@functools.lru_cache(maxsize=1)
def _fde_stream():
    return fde.stream()


def _cached(name: str, build):
    CACHE.mkdir(parents=True, exist_ok=True)
    p = CACHE / f"{name}-{_code_hash()}.json"
    if p.exists():
        return json.loads(p.read_text())
    out = build()
    p.write_text(json.dumps(out))
    return out


def load_repair(pool: str = "search", fold: str | None = None) -> list:
    if pool not in FREE_REPAIR:
        raise PermissionError(f"pool {pool!r} is not free: select only via protected.gate, fresh only via "
                              f"protected.confirm, sealed never")
    ts = _cached(f"repair-{pool}", lambda: [t for t in _repair_all() if t["pool"] == pool])
    return [t for t in ts if fold is None or t["fold"] == fold]


def load_fde(pool: str = "search", fold: str | None = None) -> list:
    if pool not in FREE_FDE:
        raise PermissionError(f"FDE pool {pool!r} is not free")

    def build():
        out = []
        for r in _fde_stream():
            if r["pool"] == pool:
                r = fde.label(dict(r))
                r["fold"] = fold_of(r["id"])
                out.append(r)
        return out
    rs = _cached(f"fde-{pool}", build)
    return [r for r in rs if fold is None or r["fold"] == fold]


# ------------------------------------------------------------------ gated / fresh access (protected callers only)
def _gated_load(kind: str, pool: str, token) -> list:
    if token is not _GATE_TOKEN:
        raise PermissionError("gated pools are only readable by protected.gate / protected.confirm")
    if kind == "repair":
        return [dict(t) for t in _repair_all() if t["pool"] == pool]
    out = []
    for r in _fde_stream():
        if r["pool"] == pool:
            out.append(fde.label(dict(r)))
    return out


def fresh_use(kind: str, pool: str, set_id: int, purpose: str, candidate: str, token) -> list:
    """returns fresh set `set_id` of `pool` and burns it (a set is never reused); every use is ledgered."""
    if token is not _GATE_TOKEN:
        raise PermissionError("fresh sets are only readable by protected.confirm")
    if pool not in {"fresh", "t-fresh"}:
        raise PermissionError("not a fresh pool")
    LEDGER.mkdir(parents=True, exist_ok=True)
    led = LEDGER / "fresh_uses.jsonl"
    used = [json.loads(l) for l in led.read_text().splitlines()] if led.exists() else []
    if any(u["kind"] == kind and u["pool"] == pool and u["set_id"] == set_id for u in used):
        raise PermissionError(f"fresh set {kind}/{pool}/{set_id} already used; fresh sets are never reused")
    with led.open("a") as f:
        f.write(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": kind, "pool": pool,
                            "set_id": set_id, "purpose": purpose, "candidate": candidate}) + "\n")
    if kind == "repair":
        return [dict(t) for t in _repair_all() if t["pool"] == pool and fresh_set_of(t["cluster"]) == set_id]
    fpool = "fresh"
    return [fde.label(dict(r)) for r in _fde_stream() if r["pool"] == fpool and fresh_set_of(r["id"]) == set_id]
