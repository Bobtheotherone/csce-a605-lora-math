"""PROTECTED. Certified hypothesis-repair tasks (paper Sec. 6: Def. 6.3, Thm. 6.4, Lemma 6.6) over the
finite universes of families.py.

A task: theory Theta = (family universe, optional axiom), premise P (1-2 literals), conclusion Q (a literal)
with Theta, P |/= Q (a countermodel exists).  A candidate hypothesis H (a literal) is a CERTIFIED REPAIR iff
  (R1) every structure of Theta satisfying H and P satisfies Q        (exhaustive check, exact)
  (R2) some structure of Theta satisfies H and P                      (non-vacuity)
  (R3) some structure of Theta satisfies H and not Q                  (H alone does not give Q: nontrivial)
Certificates are exhaustive model checks over the stated finite universe: entailment |=_U for that universe
only (paper Thm. 2.5), status [E].
"""
from __future__ import annotations

import hashlib
import itertools
import json
from typing import Dict, List, Tuple

import numpy as np

from .families import Family, build_families, TRAIN_FAMILIES, TRANSFER_FAMILIES

SPLIT_SALT = "md-lab-v1|"
MIN_VALID, MAX_VALID = 1, 4


def lit_text(fam: Family, lit) -> str:
    key, sign = lit
    p = {q.key: q for q in fam.props}[key]
    return p.text if sign else "not " + p.text


def _bucket(cluster: str) -> int:
    return int(hashlib.sha256((SPLIT_SALT + cluster).encode()).hexdigest(), 16) % 100


def pool_of(cluster: str, family: str) -> str:
    """search 40% / select 20% / sealed 20% / fresh 20% by cluster hash; the held-out transfer family gets the
    same split under a 't-' prefix (t-search is free for bursts; t-select gated; t-sealed human-only)."""
    b = _bucket(cluster)
    pool = "search" if b < 40 else "select" if b < 60 else "sealed" if b < 80 else "fresh"
    return ("t-" + pool) if family in TRANSFER_FAMILIES else pool


def certified_repairs(T: np.ndarray, theory: np.ndarray, P: List[Tuple[int, bool]], Q: Tuple[int, bool],
                      cands: List[Tuple[int, bool]]):
    """Exact repair set. T: structures x props truth table; theory: structure mask."""
    def m(lit):
        i, s = lit
        return T[:, i] if s else ~T[:, i]
    Pm = theory.copy()
    for lit in P:
        Pm &= m(lit)
    Qm = m(Q)
    bad = Pm & ~Qm
    valid = []
    for j, H in enumerate(cands):
        Hm = m(H)
        if (Hm & bad).any():
            continue                      # (R1) fails: a countermodel satisfies H
        if not (Hm & Pm).any():
            continue                      # (R2) vacuous
        if not (Hm & theory & ~Qm).any():
            continue                      # (R3) H alone implies Q inside Theta
        valid.append(j)
    return valid, Pm, bad


def enumerate_tasks(fams: Dict[str, Family]) -> List[dict]:
    tasks = []
    for fname, fam in fams.items():
        T = fam.truth_table()
        k = len(fam.props)
        keys = [p.key for p in fam.props]
        axioms = [None] + sorted(fam.axioms)
        lits = [(i, s) for i in range(k) for s in (True, False)]
        premises = [[l] for l in lits] + [[a, b] for a, b in itertools.combinations(lits, 2) if a[0] != b[0]]
        for ax in axioms:
            th = fam.axiom_mask(ax)
            for P in premises:
                pk = {i for i, _ in P}
                Pm = th.copy()
                for (i, s) in P:
                    Pm &= T[:, i] if s else ~T[:, i]
                if not Pm.any():
                    continue
                for qi in range(k):
                    if qi in pk:
                        continue
                    for qs in (True, False):
                        Q = (qi, qs)
                        cands = [l for l in lits if l[0] not in pk and l[0] != qi]
                        valid, _, bad = certified_repairs(T, th, P, Q, cands)
                        if not bad.any() or not (MIN_VALID <= len(valid) <= MAX_VALID):
                            continue
                        cm_idx = int(np.flatnonzero(bad)[0])          # deterministic countermodel
                        cm = fam.structures[cm_idx]
                        Pk = [[keys[i], s] for i, s in P]
                        Qk = [keys[qi], qs]
                        ck = [[keys[i], s] for i, s in cands]
                        cluster = f"{fname}|" + "&".join(f"{'' if s else '~'}{k_}" for k_, s in Pk)
                        tid = hashlib.sha1(json.dumps([fname, ax, Pk, Qk]).encode()).hexdigest()[:16]
                        tasks.append({
                            "id": tid, "family": fname, "axiom": ax,
                            "universe": fam.universe_text,
                            "axiom_text": fam.axioms[ax][0] if ax else None,
                            "P": Pk, "Q": Qk, "candidates": ck, "valid": valid,
                            "P_text": [lit_text(fam, (k_, s)) for k_, s in Pk],
                            "Q_text": lit_text(fam, tuple(Qk)),
                            "cand_text": [lit_text(fam, (k_, s)) for k_, s in ck],
                            "countermodel": fam.render(cm),
                            "cm_profile": {keys[i]: bool(T[cm_idx, i]) for i in range(k)},
                            "prop_text": {p.key: p.text for p in fam.props},
                            "cluster": cluster,
                            "pool": pool_of(cluster, fname),
                        })
    # counterfactual partners: same (family, P, Q), different axiom, different certified repair sets.
    # cf_disjoint: partners whose certified repair sets are DISJOINT (the setting of paper T12.4, where a
    # prediction that does not change can be correct on at most one side of the pair).
    by = {}
    for t in tasks:
        by.setdefault((t["family"], json.dumps(t["P"]), json.dumps(t["Q"])), []).append(t)
    for grp in by.values():
        for a in grp:
            for b in grp:
                if a is not b and a["axiom"] != b["axiom"]:
                    va = {tuple(a["candidates"][j]) for j in a["valid"]}
                    vb = {tuple(b["candidates"][j]) for j in b["valid"]}
                    if va != vb:
                        a.setdefault("cf_partners", []).append(b["id"])
                    if not (va & vb):
                        a.setdefault("cf_disjoint", []).append(b["id"])
    return tasks


def verify_candidate(fam: Family, task: dict, H) -> bool:
    """Independent re-verification of one candidate (used by tests and the gate)."""
    T = fam.truth_table()
    keys = [p.key for p in fam.props]
    ix = {k: i for i, k in enumerate(keys)}
    th = fam.axiom_mask(task["axiom"])
    P = [(ix[k], s) for k, s in task["P"]]
    Q = (ix[task["Q"][0]], task["Q"][1])
    valid, _, _ = certified_repairs(T, th, P, Q, [(ix[H[0]], H[1])])
    return bool(valid)
