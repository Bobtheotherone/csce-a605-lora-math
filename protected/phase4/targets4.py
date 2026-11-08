"""PROTECTED (phase 4). Theorem (target) pools for the lemma-usefulness criterion (v4) — PHASE4_PLAN §1.

Target theorems of class K: canonical G3 laws outside POOL3 from WORKERS fixed seeded streams of laws3.random_law
(kind EQ/IMP 1:1; EQ total operations 4-6, IMP 3-6, uniform), kept iff valid in K at every enumerated size,
non-vacuous, irreducible and nontrivial.  Law space split by salted hashes of the canonical key: half_of(key) == 0
TARGET-ELIGIBLE, == 1 RESERVED (discoveries must be reserved: no target of any pool); target-eligible laws go to
pools T-search / T-select / T1 / T2 / T-sealed (40/15/15/15/15 %).  Sealed-pool laws are skipped BEFORE any check
(never materialised).  Streams are merged round-robin in worker order and pool quotas filled in that order.
Access: load_targets(K, "T-search") is free; T-select / T1 / T2 only through _gated4 with the module token.
"""
from __future__ import annotations

import functools
import hashlib
import json
import random
from pathlib import Path

from ..phase3 import laws3 as L
from ..phase3.algebra3 import CACHE
from ..phase3.tasks3 import pool_keys

SALT4 = "md-lab-v4|"
CLASSES4 = ["LOOP", "AFF"]
POOLS4 = [("T-search", 0, 80), ("T-select", 80, 110), ("T1", 110, 140), ("T2", 140, 170), ("T-sealed", 170, 200)]
QUOTA = {"LOOP": {"T-search": 600, "T-select": 300, "T1": 300, "T2": 300},
         "AFF": {"T-search": 200, "T-select": 100, "T1": 100, "T2": 100}}
WORKERS = 8
DRAWS_PER_WORKER = {"LOOP": 1_200_000, "AFF": 6_000_000}      # raised 13:05 (pre-freeze): quotas unmet at 0.6M/1.5M
FREE4 = {"T-search"}
GATED4 = {"T-select", "T1", "T2"}
_TOKEN4 = object()


def _h(s: str) -> int:
    return int(hashlib.sha256((SALT4 + s).encode()).hexdigest(), 16)


def half_of(key: str) -> int:
    return _h("half|" + key) % 2


def pool_of4(key: str) -> str:
    b = _h("pool|" + key) % 200
    for name, lo, hi in POOLS4:
        if lo <= b < hi:
            return name
    raise AssertionError


def reserved(key: str) -> bool:
    return half_of(key) == 1


def _worker(args):
    cls, w = args
    from ..phase3.run3 import checker
    ck = checker()
    pk = pool_keys()
    rng = random.Random(f"targets4|{cls}|{w}")
    need = {p: -(-q // WORKERS) * 2 for p, q in QUOTA[cls].items()}       # generous per-worker share
    got = {p: [] for p in QUOTA[cls]}
    seen = set()
    for _ in range(DRAWS_PER_WORKER[cls]):
        kind = "EQ" if rng.random() < 0.5 else "IMP"
        size = rng.randint(4, 6) if kind == "EQ" else rng.randint(3, 6)
        law = L.random_law(rng, kind, size)
        if law is None:
            continue
        key = L.show(law)
        if key in seen or key in pk:
            continue
        seen.add(key)
        if reserved(key):
            continue
        pool = pool_of4(key)
        if pool == "T-sealed" or len(got[pool]) >= need[pool]:
            continue                                                     # sealed: never checked or stored
        v = ck.valid(law, cls)
        if not (v["valid"] and v["nonvacuous"] and not v["reduces_to"]):
            continue
        if not ck.nontrivial(law)["nontrivial"]:
            continue
        got[pool].append(key)
        if all(len(got[p]) >= need[p] for p in got):
            break
    return got


def _code_hash():
    h = hashlib.sha256()
    for f in ["targets4.py"]:
        h.update((Path(__file__).parent / f).read_bytes())
    for f in ["laws3.py", "algebra3.py", "check3.py", "tasks3.py"]:
        h.update((Path(__file__).parent.parent / "phase3" / f).read_bytes())
    return h.hexdigest()[:12]


@functools.lru_cache(maxsize=1)
def _all_targets() -> dict:
    p = CACHE / f"targets4-{_code_hash()}.json"
    if p.exists():
        return json.loads(p.read_text())
    from concurrent.futures import ProcessPoolExecutor
    out = {}
    for cls in CLASSES4:
        with ProcessPoolExecutor(max_workers=WORKERS) as ex:
            parts = list(ex.map(_worker, [(cls, w) for w in range(WORKERS)]))
        pools = {q: [] for q in QUOTA[cls]}
        seen = set()
        depth = max(len(v) for part in parts for v in part.values()) if parts else 0
        for pool in pools:
            for i in range(depth):
                for part in parts:
                    lst = part[pool]
                    if i < len(lst) and lst[i] not in seen and len(pools[pool]) < QUOTA[cls][pool]:
                        seen.add(lst[i])
                        pools[pool].append(lst[i])
        out[cls] = pools
    assert not any("T-sealed" in v for v in out.values())
    p.write_text(json.dumps(out))
    return out


def load_targets(cls: str, pool: str) -> list:
    if pool not in FREE4:
        raise PermissionError(f"phase-4 target pool {pool!r} is not free (gated: gate4/confirm4; sealed: never)")
    return list(_all_targets()[cls][pool])


def _gated4(cls: str, pool: str, token) -> list:
    if token is not _TOKEN4 or pool not in GATED4:
        raise PermissionError("phase-4 gated/fresh target pools are only readable by protected.phase4 gate4/confirm4")
    return list(_all_targets()[cls][pool])


def counts() -> dict:
    return {c: {p: len(v) for p, v in d.items()} for c, d in _all_targets().items()}


if __name__ == "__main__":
    import time
    t0 = time.time()
    print(counts(), f"{time.time() - t0:.0f}s")
