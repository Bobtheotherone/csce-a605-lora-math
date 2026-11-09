"""Phase 5 acceptance: proposals in, certified settlements out.  Proposers only propose; this module accepts.

A proposal for a target law L (x = T) is a list of extra equations H (possibly empty).  The engine runs completion
on {L} u H under each frozen ordering (fixed order, deterministic limits).  Settlements:
  MODEL   completion CONVERGENT, the system re-checked by check_convergent, and L joinable: certified nontrivial model
          of L (normal forms; infinite whenever L has only trivial finite models).
  TRIVIAL completion of {L} ALONE (H empty) derived a collapsing equation: L forces triviality (equational proof).
          A collapse with H nonempty only shows that H is too strong (no settlement).
Every certified model is checked against the observation set (observe5) before anything else sees it; the result is
returned SEALED (record["sealed"]) for the parent process to append to the ledger.
"""
from __future__ import annotations

from .rewrite5 import complete, check_convergent, joinable
from .observe5 import check_trs, check_table, seal, record_hits

ORDERINGS = ("kbo_lr", "kbo_rl", "lpo_lr", "lpo_rl")
# 02:33 (dev, search split): the tighter limits keep both dev settlements (steps 11, 15) at 3x lower cost; the 14
# published completion models need <= 121 steps and <= 9 rules
LIMITS = dict(max_rules=40, max_steps=400, max_size=40, max_matches=200_000, max_consts=4)


def run_proposal(law, hints, provenance: dict, orderings=ORDERINGS, limits=None):
    """Returns (status, record).  status in {MODEL, TRIVIAL, TOO_STRONG, NONE}.  One checker call per ordering tried."""
    try:
        return _run_proposal(law, hints, provenance, orderings, limits)
    except RecursionError:
        return "NONE", {"calls": len(orderings), "error": "recursion"}


def _run_proposal(law, hints, provenance, orderings, limits):
    lim = dict(LIMITS if limits is None else limits)
    calls = 0
    strong = False
    for o in orderings:
        calls += 1
        res = complete([law] + list(hints), o, **lim)
        if res.status == "CONVERGENT":
            ok, _ = check_convergent(res.rules, res.eqs, o)
            if ok and joinable(res.rules, res.eqs, law, o):
                sealed = seal(check_trs(res.rules, res.eqs, o), dict(provenance, order=o, kind="trs"))
                return "MODEL", {"order": o, "rules": res.rules, "eqs": res.eqs, "nconst": res.nconst,
                                 "steps": res.steps, "calls": calls, "sealed": sealed}
        elif res.status == "TRIVIAL":
            if not hints:
                return "TRIVIAL", {"order": o, "witness": res.witness, "steps": res.steps, "calls": calls}
            strong = True
            break  # {L} u H derives a collapse: a consequence, so H is too strong under every ordering
    return ("TOO_STRONG" if strong else "NONE"), {"calls": calls}


def observe_table(table, provenance: dict):
    record_hits(check_table(table), dict(provenance, kind="table"))


def seal_table(table, provenance: dict):
    return seal(check_table(table), dict(provenance, kind="table"))
