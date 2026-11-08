"""PROTECTED (phase 4). Run a discovery system on work tasks and evaluate it with (i)-(iv) and (v4).

Systems are candidate-side code: src.discover3.propose(spec, public_tasks, k) -> proposals.  Brute-force mining
(spec type "brute") is not task-driven: its yield enters bootstraps as a fixed count (as in phase 3)."""
from __future__ import annotations

import importlib
import json
from pathlib import Path

import numpy as np

from ..phase3.pipeline3 import harvest
from ..phase3.run3 import checker
from ..phase3.tasks3 import public_view
from .pipeline4 import certify4, discoveries4, evaluate_v4
from .targets4 import reserved

K_SLOTS4 = 64


def run_system4(spec: dict, work: list, targets_by_class: dict, out_dir: Path, tag: str, k: int = K_SLOTS4) -> dict:
    propose = importlib.import_module("src.discover3").propose
    props = propose(spec, [public_view(t) for t in work], k)
    hv = harvest(props, work, k, out_dir / f"provenance_{spec['id']}.jsonl")
    ck = checker()
    cert = certify4(hv, ck)
    slots = {}
    for t in work:
        slots[t["class"]] = slots.get(t["class"], 0) + k
    cert = evaluate_v4(cert, targets_by_class, slots, ck, tag)
    ds = discoveries4(cert)
    counts = {}
    for r in cert.values():
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    summary = {"system": spec["id"], "type": spec.get("type"), "control": spec.get("control"),
               "model": spec.get("model"), "proposals": len(hv), "parsed": sum(1 for p in hv if p["key"]),
               "reserved_parsed": sum(1 for p in hv if p["key"] and reserved(p["key"])),
               "certified_i_iv": sum(1 for r in cert.values() if r["status"] == "certified"),
               "discoveries": [list(d) for d in ds], "yield": len(ds), "status_counts": counts,
               "best": sorted(([rk[0], rk[1], r["useful4"].get("explained", 0), round(r["useful4"].get("lcb", 0), 4)]
                               for rk, r in cert.items() if r.get("useful4", {}).get("n_targets")),
                              key=lambda x: -x[2])[:10]}
    serial = {f"{c}||{key}": r for (c, key), r in cert.items()}
    (out_dir / f"certified_{spec['id']}.json").write_text(json.dumps(serial, default=str))
    (out_dir / f"summary_{spec['id']}.json").write_text(json.dumps(summary, indent=1))
    return {"summary": summary, "certified": cert}


def yield_bootstrap4(sys_records: dict, work_tasks: list, n_boot: int = 2000, seed: int = 0, fixed: dict | None = None):
    """paired cluster bootstrap of discovery counts over work clusters (a discovery counts in a resample iff one of
    its finder tasks is in a resampled cluster)."""
    clusters = sorted({t["cluster"] for t in work_tasks})
    cidx = {c: i for i, c in enumerate(clusters)}
    tclu = {t["id"]: cidx[t["cluster"]] for t in work_tasks}
    rng = np.random.default_rng(seed)
    draws = rng.integers(0, len(clusters), size=(n_boot, len(clusters)))
    counts = np.stack([np.bincount(d, minlength=len(clusters)) for d in draws])
    out = {}
    for name, recs in sys_records.items():
        ds = discoveries4(recs)
        if not ds:
            out[name] = np.zeros(n_boot)
            continue
        inc = np.zeros((len(ds), len(clusters)), dtype=bool)
        for i, ck in enumerate(ds):
            for tid in recs[ck]["finders"]:
                if tid in tclu:
                    inc[i, tclu[tid]] = True
        out[name] = ((counts[:, None, :] > 0) & inc[None]).any(2).sum(1).astype(float)
    for name, v in (fixed or {}).items():
        out[name] = np.full(n_boot, float(v))
    return out
