"""PROTECTED (phase 3). Discovery pipeline: provenance-logged proposals -> (i)-(iv) -> (v) -> discoveries, yields.

Proposal = {"task_id", "slot", "kind", "text", "generator"} produced by a candidate system on WORK tasks (public views
only).  Budget: the first k slots per task count (unparseable outputs waste their slot).  Provenance is written to
disk BEFORE any check.  Each (class, law) is certified once; the first finder (task order, then slot) is credited.
(i)   unrequested: canonical law not in POOL3 (every task goal, premise and menu item is a POOL3 law);
(ii)-(iv) check3.Checker.certify in the class of the task where the law was proposed;
cross-domain: every (i)-(iv) law is also certified in the other held-out classes;
(v)   T9.3 net value of the single rule on the UTILITY tasks U_K of each class K it is certified in:
      V = sum_t (rank_P0(t) - rank_{P0+rule}(t)) - D  (kernel checks; rules3: sound R3 refutation, never hurts),
      D = (verifier slots the system spent on class K) / (number of its (i)-(iv) records in K) + 2 (certification);
      useful iff the one-sided cluster-bootstrap LCB of V at level alpha / m is > 0 (m = number of (class, law)
      records tested in this evaluation: simultaneous Bonferroni bounds).
A discovery is a (class, law) pair meeting (i)-(v).  Yield Y = number of distinct discoveries.
Records also carry `corpus_classes` (training classes whose frozen corpus contains the law: a transfer of known
material, reported as such) for the report.
"""
from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np

from . import laws3 as L
from .algebra3 import HOLD3
from .rules3 import utility
from .tasks3 import pool_keys


def harvest(proposals: list, work_tasks: list, k: int, log_path: Path | None = None) -> list:
    """budgeted, ordered proposal records with canonical keys; provenance logged first."""
    order = {t["id"]: i for i, t in enumerate(work_tasks)}
    cls = {t["id"]: t["class"] for t in work_tasks}
    clu = {t["id"]: t["cluster"] for t in work_tasks}
    recs = [p for p in proposals if p["task_id"] in order and 0 <= int(p["slot"]) < k]
    recs.sort(key=lambda p: (order[p["task_id"]], int(p["slot"])))
    if log_path is not None:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        with log_path.open("w", encoding="utf-8") as f:
            for p in recs:
                f.write(json.dumps({**p, "logged": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
    out = []
    for p in recs:
        law = L.parse_canonical(p.get("text", ""))
        out.append({**p, "class": cls[p["task_id"]], "cluster": clu[p["task_id"]],
                    "key": None if law is None else L.show(law)})
    return out


def certify_all(harvested: list, checker, other_classes=HOLD3) -> dict:
    """{(class, key): record} for every parsed, unrequested proposal; first finder credited."""
    pk = pool_keys()
    ckeys = {c: {L.show(l) for l in laws} for c, laws in checker.corpus.items()}
    res = {}
    for p in harvested:
        if p["key"] is None or p["key"] in pk:
            continue
        ck = (p["class"], p["key"])
        if ck in res:
            res[ck]["finders"].append(p["task_id"])
            continue
        law = L.parse_canonical(p["key"])
        rec = checker.certify(law, p["class"])
        rec["provenance"] = {k: p[k] for k in ("task_id", "slot", "kind", "generator") if k in p}
        rec["finders"] = [p["task_id"]]
        rec["found_in"] = p["class"]
        rec["corpus_classes"] = sorted(c for c, ks in ckeys.items() if p["key"] in ks)
        res[ck] = rec
    for ck, rec in list(res.items()):                         # cross-domain certification of (i)-(iv) laws
        if rec["status"] != "certified":
            continue
        for c in other_classes:
            if c == ck[0] or (c, ck[1]) in res:
                continue
            r2 = checker.certify(L.parse_canonical(ck[1]), c)
            r2.update(provenance=rec["provenance"], finders=list(rec["finders"]), found_in=ck[0], cross_domain=True,
                      corpus_classes=rec["corpus_classes"])
            res[(c, ck[1])] = r2
    return res


def evaluate_utility(certified: dict, utility_tasks: list, slots_by_class: dict, alpha: float = 0.05) -> dict:
    """adds criterion (v) to every certified (i)-(iv) record; returns the records."""
    cands = [(ck, r) for ck, r in certified.items() if r["status"] == "certified"]
    m = max(1, len(cands))
    by_class, tasks_by_class = {}, {}
    for ck, _ in cands:
        by_class[ck[0]] = by_class.get(ck[0], 0) + 1
    for t in utility_tasks:
        tasks_by_class.setdefault(t["class"], []).append(t)
    for ck, r in cands:
        c, key = ck
        tasks = tasks_by_class.get(c, [])
        if not tasks:
            r["useful"] = {"useful": False, "reason": "no utility tasks in class"}
            continue
        D = slots_by_class.get(c, 0) / max(1, by_class[c]) + 2.0
        u = utility(tasks, {c: [L.parse_canonical(key)]}, alpha=alpha / m, cost=D)
        u["useful"] = bool(u["value_lcb"] > 0)
        u["m_tests"] = m
        r["useful"] = u
    return certified


def discoveries(certified: dict) -> list:
    return sorted([ck for ck, r in certified.items() if r.get("status") == "certified" and r.get("useful", {}).get("useful")])


def yield_bootstrap(sys_records: dict, work_tasks: list, n_boot: int = 2000, seed: int = 0, fixed: dict | None = None) -> dict:
    """paired cluster bootstrap of yields.  sys_records: {system: certified dict}; a discovery counts in a resample
    iff one of its finder tasks is in a resampled cluster.  fixed: {system: count} for non-task-driven systems."""
    clusters = sorted({t["cluster"] for t in work_tasks})
    cidx = {c: i for i, c in enumerate(clusters)}
    tclu = {t["id"]: cidx[t["cluster"]] for t in work_tasks}
    rng = np.random.default_rng(seed)
    draws = rng.integers(0, len(clusters), size=(n_boot, len(clusters)))
    counts = np.stack([np.bincount(d, minlength=len(clusters)) for d in draws])      # [B, C] multiplicities
    out = {}
    for name, recs in sys_records.items():
        ds = discoveries(recs)
        if not ds:
            out[name] = np.zeros(n_boot)
            continue
        inc = np.zeros((len(ds), len(clusters)), dtype=bool)
        for i, ck in enumerate(ds):
            for tid in recs[ck]["finders"]:
                if tid in tclu:
                    inc[i, tclu[tid]] = True
        present = (counts[:, None, :] > 0) & inc[None]
        out[name] = present.any(2).sum(1).astype(float)
    for name, v in (fixed or {}).items():
        out[name] = np.full(n_boot, float(v))
    return out
