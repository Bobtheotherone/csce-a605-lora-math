"""PROTECTED (phase 3). Run candidate systems on WORK tasks (public views only) and evaluate them with the
protected pipeline.  Systems are produced by candidate-side code: src.discover3.propose(spec, public_tasks, k)
returns proposals [{"task_id", "slot", "kind", "text", "generator"}].  Brute-force mining (spec type "brute") is
not task-driven: its yield enters the bootstrap as a fixed count (pre-registered)."""
from __future__ import annotations

import importlib
import json
from pathlib import Path

from .algebra3 import build_all
from .check3 import Checker
from .pipeline3 import certify_all, discoveries, evaluate_utility, harvest
from .tasks3 import corpus, public_view

K_SLOTS = 16
ALPHA = 0.05


_CHECKER = {}


def checker() -> Checker:
    if "c" not in _CHECKER:
        _CHECKER["c"] = Checker(build_all(), corpus())
    return _CHECKER["c"]


def run_system(spec: dict, work: list, util: list, out_dir: Path, k: int = K_SLOTS) -> dict:
    propose = importlib.import_module("src.discover3").propose
    props = propose(spec, [public_view(t) for t in work], k)
    hv = harvest(props, work, k, out_dir / f"provenance_{spec['id']}.jsonl")
    cert = certify_all(hv, checker())
    slots = {}
    for t in work:
        slots[t["class"]] = slots.get(t["class"], 0) + k
    cert = evaluate_utility(cert, util, slots, ALPHA)
    ds = discoveries(cert)
    from . import laws3 as L
    from .rules3 import utility
    rules = {}
    for (c, key), r in cert.items():
        if r["status"] == "certified":
            rules.setdefault(c, []).append(L.parse_canonical(key))
    rs_util = utility(util, rules, alpha=ALPHA) if util else None       # P3: the whole (i)-(iv) rule set
    summary = {"system": spec["id"], "type": spec.get("type"), "control": spec.get("control"),
               "model": spec.get("model"), "proposals": len(hv), "parsed": sum(1 for p in hv if p["key"]),
               "certified_i_iv": sum(1 for r in cert.values() if r["status"] == "certified"),
               "discoveries": [list(d) for d in ds], "yield": len(ds),
               "status_counts": _counts(cert), "ruleset_utility": rs_util,
               "ruleset_size": {c: len(v) for c, v in rules.items()}}
    serial = {f"{c}||{key}": r for (c, key), r in cert.items()}
    (out_dir / f"certified_{spec['id']}.json").write_text(json.dumps(serial, default=str))
    (out_dir / f"summary_{spec['id']}.json").write_text(json.dumps(summary, indent=1))
    return {"summary": summary, "certified": cert}


def _counts(cert):
    out = {}
    for r in cert.values():
        out[r["status"]] = out.get(r["status"], 0) + 1
    return out
