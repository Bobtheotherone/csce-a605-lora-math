"""PROTECTED (phase 4). Discovery pipeline: provenance-logged proposals -> (i)-(iv) [phase-3 checkers] -> (v4).

(i) phase 4: canonical law not in POOL3 AND in the RESERVED half of the law space (targets4.reserved), so it is no
    task law and no target of any pool; produced on work tasks; provenance written before any check (pipeline3.harvest).
(ii)-(iv): protected.phase3 Checker.certify in the class of the finder task; cross-domain certification in the other
    held-out classes (pipeline3.certify_all).
(v4): utility4.lemma_utility on the target pool of the record's class (LOOP, AFF; QND has no targets).
A discovery is a (class, law) record meeting (i)-(iv) and (v4).
"""
from __future__ import annotations

from ..phase3 import laws3 as L
from ..phase3.pipeline3 import certify_all
from .targets4 import CLASSES4, reserved
from .utility4 import ALPHA, baseline, lemma_utility


def certify4(harvested: list, checker) -> dict:
    keep = [p for p in harvested if p["key"] is None or reserved(p["key"])]     # (i): reserved half only
    rec = certify_all(keep, checker)
    for r in rec.values():
        r["unrequested_reserved_half"] = True
    return rec


def evaluate_v4(cert: dict, targets_by_class: dict, slots_by_class: dict, checker, tag: str, alpha: float = ALPHA):
    cands = [(ck, r) for ck, r in cert.items() if r["status"] == "certified"]
    m = max(1, len(cands))
    by_class = {}
    for ck, _ in cands:
        by_class[ck[0]] = by_class.get(ck[0], 0) + 1
    for ck, r in cands:
        c, key = ck
        if c not in CLASSES4 or not targets_by_class.get(c):
            r["useful4"] = {"useful": False, "reason": "no target pool for this class"}
            continue
        kb = list(checker.kb(c)[0])
        targets = targets_by_class[c]
        base = baseline(kb, targets, f"{tag}|{c}")
        D = slots_by_class.get(c, 0) / max(1, by_class[c]) + 2.0
        u = lemma_utility(L.parse_canonical(key), kb, targets, base, alpha / m, D)
        u["m_tests"] = m
        r["useful4"] = u
    return cert


def discoveries4(cert: dict) -> list:
    return sorted(ck for ck, r in cert.items() if r.get("status") == "certified" and r.get("useful4", {}).get("useful"))
