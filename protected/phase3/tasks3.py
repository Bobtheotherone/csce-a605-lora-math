"""PROTECTED (phase 3). Law pool, exact truth tables, frozen training corpus, held-out repair tasks, splits, guards.

POOL3 = canonical EQ laws with <= 3 operations  U  canonical IMP laws with <= 2 operations (987 laws).  Every task
premise P, goal Q and menu item is a POOL3 law, so criterion (i) "unrequested" excludes all of POOL3: a discovery
lies outside the pool (EQ >= 4 operations, IMP >= 3 operations).
Training corpus (training classes, free): observation targets = POOL3 laws valid in the class at every enumerated
size, non-vacuous, irreducible and nontrivial; repair tasks (K, P, Q) on structures of size <= 4 with certified
repairs H in POOL3 (R1 sufficiency, R2 non-vacuity on a structure of size >= 2, R3 nontriviality).
Held-out tasks (LOOP, QND, AFF, all enumerated sizes): same construction; cluster = (class, P); pools by cluster hash
(salt md-lab-v3) — W-search / U-search free; W-select / U-select gated (gate3); W1 / U1 / W2 / U2 fresh, single use
(confirm3); sealed clusters are skipped before any task is built (make_sealed3, human only, is the one caller that
materialises them).  Erratum 05:30: the first pre-freeze builds materialised sealed tasks into cache files; those
files were deleted unread and the generator now skips sealed clusters (non-sealed tasks unchanged).
"""
from __future__ import annotations

import functools
import hashlib
import json
from pathlib import Path

import numpy as np

from . import laws3 as L
from .algebra3 import CACHE, HOLD3, SIZES, TRAIN3, TRAIN_TASK_MAX_N, build_all

SALT3 = "md-lab-v3|"
POOL_BUCKETS = [("W-search", 0, 40), ("U-search", 40, 80), ("W-select", 80, 95), ("U-select", 95, 110),
                ("W1", 110, 125), ("U1", 125, 140), ("W2", 140, 155), ("U2", 155, 170), ("sealed", 170, 200)]
FREE = {"W-search", "U-search"}
GATED = {"W-select", "U-select"}
FRESH = {"W1", "U1", "W2", "U2"}
MENU = 20
N_PREMISES = {"train": 300, "held": 1000}
Q_PER_P = {"train": 6, "held": 8}
_TOKEN3 = object()


def _h(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def pool_of3(cluster: str) -> str:
    b = int(_h(SALT3 + cluster), 16) % 200
    for name, lo, hi in POOL_BUCKETS:
        if lo <= b < hi:
            return name
    raise AssertionError


@functools.lru_cache(maxsize=1)
def pool():
    return L.enumerate_eq(3) + L.enumerate_imp(2)


@functools.lru_cache(maxsize=1)
def pool_keys() -> frozenset:
    return frozenset(L.show(l) for l in pool())


def _code_hash():
    h = hashlib.sha256()
    for f in ["algebra3.py", "laws3.py", "tasks3.py"]:
        h.update((Path(__file__).parent / f).read_bytes())
    return h.hexdigest()[:12]


@functools.lru_cache(maxsize=1)
def truth_tables() -> dict:
    """{class: {n: bool [S_n, |POOL3|]}} — exact truth of every pool law in every enumerated structure."""
    CACHE.mkdir(parents=True, exist_ok=True)
    p = CACHE / f"tt3-{_code_hash()}.npz"
    if p.exists():
        z = np.load(p)
        out = {}
        for k in z.files:
            c, n = k.split("_")
            out.setdefault(c, {})[int(n)] = z[k]
        return out
    cl = build_all()
    laws = pool()
    out = {}
    for c in TRAIN3 + HOLD3:
        out[c] = {}
        for n in SIZES[c]:
            T = cl[c][n]
            out[c][n] = np.stack([L.evaluate(l, T)[0] for l in laws], axis=1) if len(T) else np.zeros((0, len(laws)), bool)
    np.savez_compressed(p, **{f"{c}_{n}": a for c in out for n, a in out[c].items()})
    return out


def _stack(c, max_n=None):
    tt = truth_tables()
    cl = build_all()
    ns = [n for n in SIZES[c] if max_n is None or n <= max_n]
    TT = np.concatenate([tt[c][n] for n in ns], axis=0)
    sizes = np.concatenate([np.full(len(tt[c][n]), n) for n in ns])
    tables = [(n, i) for n in ns for i in range(len(cl[c][n]))]
    return TT, sizes, tables


def _nonvacuous_mask(c):
    """IMP pool laws whose antecedent is satisfied in some structure of size >= 2 (EQ laws: True)."""
    cl = build_all()
    laws = pool()
    ok = np.zeros(len(laws), dtype=bool)
    for j, l in enumerate(laws):
        if l[0] == "EQ":
            ok[j] = True
            continue
        for n in SIZES[c]:
            if n >= 2 and len(cl[c][n]) and L.evaluate(l, cl[c][n])[1].any():
                ok[j] = True
                break
    return ok


def mining_grammar():
    """the corpus-mining slice M3 (training classes only): EQ <= 4 operations  U  IMP <= 3 operations."""
    return L.enumerate_eq(4) + L.enumerate_imp(3)


@functools.lru_cache(maxsize=1)
def corpus() -> dict:
    """{training class: [canonical laws]} — the frozen corpus K of criterion (iv): every law of the mining slice M3
    certified valid in the training class at every enumerated size, non-vacuous, irreducible and nontrivial
    (violated by some magma of size <= 3).  Mined exhaustively on the (free) training classes."""
    p = CACHE / f"corpus3-{_code_hash()}.json"
    if p.exists():
        d = json.loads(p.read_text())
        return {c: [L.parse_canonical(s) for s in v] for c, v in d.items()}
    from .check3 import small_magmas
    mags = small_magmas()
    cl = build_all()
    cand = mining_grammar()
    out = {}
    for c in TRAIN3:
        alive = list(cand)
        for n in SIZES[c]:                                     # fast rejection, smallest sizes first
            T = cl[c][n]
            if len(T):
                alive = [l for l in alive if L.evaluate(l, T)[0].all()]
        keep = []
        valid_keys = {L.show(l) for l in alive}
        for l in alive:
            if l[0] == "IMP":
                nonvac = any(L.evaluate(l, cl[c][n])[1].any() for n in SIZES[c] if n >= 2 and len(cl[c][n]))
                cons = L.canonical(("EQ", l[2]))
                if not nonvac or (cons is not None and L.show(cons) in valid_keys) or \
                        (cons is not None and all(L.evaluate(cons, cl[c][n])[0].all() for n in SIZES[c] if len(cl[c][n]))):
                    continue                                   # vacuous or reducible
            if all(L.evaluate(l, T)[0].all() for T in mags.values()):
                continue                                       # trivial (holds in every magma of size <= 3)
            keep.append(L.show(l))
        out[c] = keep
    p.write_text(json.dumps(out, indent=0))
    return {c: [L.parse_canonical(s) for s in v] for c, v in out.items()}


def _tasks_for(c: str, kind: str, include_sealed: bool = False):
    """deterministic repair tasks for class c (kind 'train': sizes <= 4; 'held': all enumerated sizes).
    Held-out clusters hashed to the sealed pool are SKIPPED (never materialised) unless include_sealed, which only
    make_sealed3 (human only) passes; the non-sealed tasks are identical either way."""
    laws = pool()
    keys = [L.show(l) for l in laws]
    cl = build_all()
    TT, sizes, tables = _stack(c, TRAIN_TASK_MAX_N if kind == "train" else None)
    big = sizes >= 2
    order = sorted(range(len(laws)), key=lambda j: _h(f"{c}|P|{keys[j]}"))
    prem = [None]
    for j in order:
        col = TT[:, j]
        if (col & big).any() and not col.all():                # satisfiable non-trivially and not already valid
            prem.append(j)
        if len(prem) > N_PREMISES[kind]:
            break
    tasks = []
    for pj in prem:
        if kind == "held" and not include_sealed and pool_of3(f"{c}|{keys[pj] if pj is not None else '-'}") == "sealed":
            continue
        Pm = np.ones(len(TT), dtype=bool) if pj is None else TT[:, pj].copy()
        R2base = Pm & big
        qorder = sorted(range(len(laws)), key=lambda j: _h(f"{c}|Q|{keys[pj] if pj is not None else '-'}|{keys[j]}"))
        nq = 0
        for qj in qorder:
            if qj == pj:
                continue
            Qm = TT[:, qj]
            bad = Pm & ~Qm & big
            if not bad.any():
                continue
            R1 = ~(TT & bad[:, None]).any(0)
            R2 = (TT & R2base[:, None]).any(0)
            R3 = (TT & ~Qm[:, None]).any(0)
            V = R1 & R2 & R3
            V[qj] = False
            if pj is not None:
                V[pj] = False
            if not V.any():
                continue
            cm = int(np.flatnonzero(bad)[0])
            n, i = tables[cm]
            vidx = [int(j) for j in sorted(np.flatnonzero(V), key=lambda j: _h(f"v|{keys[qj]}|{keys[j]}"))]
            inval = [int(j) for j in sorted(np.flatnonzero(~V), key=lambda j: _h(f"d|{keys[qj]}|{keys[j]}"))
                     if j != qj and j != pj]
            menu_v = vidx[:3]
            menu = sorted(menu_v + inval[:MENU - len(menu_v)], key=lambda j: _h(f"m|{keys[qj]}|{keys[j]}"))
            cluster = f"{c}|{keys[pj] if pj is not None else '-'}"
            t = {"id": _h(f"{c}|{cluster}|{keys[qj]}")[:16], "class": c, "cluster": cluster,
                 "P": keys[pj] if pj is not None else None, "Q": keys[qj],
                 "countermodel": {"n": int(n), "table": cl[c][n][i].tolist()},
                 "menu": [keys[j] for j in menu], "valid": [menu.index(j) for j in menu_v],
                 "n_certified_in_pool": int(V.sum())}
            t["pool"] = "train" if kind == "train" else pool_of3(cluster)
            tasks.append(t)
            nq += 1
            if nq >= Q_PER_P[kind]:
                break
    return tasks


@functools.lru_cache(maxsize=1)
def _all_tasks():
    p = CACHE / f"tasks3-{_code_hash()}.json"
    if p.exists():
        return json.loads(p.read_text())
    out = {"train": [t for c in TRAIN3 for t in _tasks_for(c, "train")],
           "held": [t for c in HOLD3 for t in _tasks_for(c, "held")]}
    assert not any(t["pool"] == "sealed" for t in out["held"]), "sealed tasks must never be materialised"
    p.write_text(json.dumps(out))
    return out


@functools.lru_cache(maxsize=1)
def pool_index() -> dict:
    return {L.show(l): j for j, l in enumerate(pool())}


@functools.lru_cache(maxsize=16)
def _tt_stack(c: str):
    return _stack(c)[0]


def implies_mask(task: dict) -> np.ndarray:
    """menu items H with K |=_n (H -> Q) at every enumerated size of the task's class (exact truth tables).
    Every such H violates R3; rules3 uses this only as a necessary condition for a sound refutation."""
    TT = _tt_stack(task["class"])
    pi = pool_index()
    q = TT[:, pi[task["Q"]]]
    return np.array([not bool((TT[:, pi[k]] & ~q).any()) for k in task["menu"]])


PUBLIC = ["id", "class", "cluster", "P", "Q", "countermodel", "menu"]


def public_view(t: dict) -> dict:
    return {k: t[k] for k in PUBLIC if k in t}


def load_train3() -> list:
    return [dict(t) for t in _all_tasks()["train"]]


def load_held3(pool_name: str) -> list:
    if pool_name not in FREE:
        raise PermissionError(f"phase-3 pool {pool_name!r} is not free (gated: gate3; fresh: confirm3; sealed: never)")
    return [dict(t) for t in _all_tasks()["held"] if t["pool"] == pool_name]


def _gated3(pool_name: str, token) -> list:
    if token is not _TOKEN3 or pool_name not in GATED | FRESH:
        raise PermissionError("phase-3 gated/fresh pools are only readable by protected.phase3 gate3/confirm3")
    return [dict(t) for t in _all_tasks()["held"] if t["pool"] == pool_name]


if __name__ == "__main__":
    import collections
    import time
    t0 = time.time()
    tt = truth_tables()
    print("truth tables", f"{time.time() - t0:.1f}s", flush=True)
    t0 = time.time()
    cp = corpus()
    print("corpus", {c: len(v) for c, v in cp.items()}, f"{time.time() - t0:.1f}s", flush=True)
    t0 = time.time()
    a = _all_tasks()
    print("train tasks", collections.Counter(t["class"] for t in a["train"]), flush=True)
    print("held tasks", collections.Counter((t["class"], t["pool"]) for t in a["held"]), f"{time.time() - t0:.1f}s")
    print("held clusters", collections.Counter((t["class"], t["pool"]) for t in {t["cluster"]: t for t in a["held"]}.values()))
