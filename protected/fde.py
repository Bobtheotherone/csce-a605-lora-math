"""PROTECTED. Belnap-Dunn first-degree entailment (paper Def. 5.1, Thm. 5.2) and exact task generation for the
paraconsistent track.

Values are pairs (told_true, told_false): T=(1,0), F=(0,1), B=(1,1), N=(0,0).
  not(a,b) = (b,a);  (a,b) and (c,d) = (a&c, b|d);  (a,b) or (c,d) = (a|c, b&d);  designated iff first component.
Two task kinds, both with exact labels:
  eval   : evidence (signed reports about atoms) -> value of a formula in {T,F,B,N}
  entail : premises |=_4 conclusion ?  (designation preserved under ALL 4^k valuations of the k used atoms) -> yes/no
Generation is split from labelling: items are generated (cheap) with an id that does not depend on the label;
pools are assigned from the id; labels are computed only for the pools that are requested.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
from typing import List

import numpy as np

ATOMS = ["p", "q", "r", "s", "t", "u"]
VAL = {"T": (1, 0), "F": (0, 1), "B": (1, 1), "N": (0, 0)}
NAME = {v: k for k, v in VAL.items()}
EVAL_LABELS = ["T", "F", "B", "N"]
ENTAIL_LABELS = ["yes", "no"]


# ------------------------------------------------------------------ semantics
def ev(f, v):
    """scalar evaluation; f is a nested list/tuple AST, v maps atom -> (a, b)."""
    op = f[0]
    if op == "atom":
        return tuple(v[f[1]])
    if op == "not":
        a, b = ev(f[1], v)
        return (b, a)
    (a, b), (c, d) = ev(f[1], v), ev(f[2], v)
    if op == "and":
        return (a & c, b | d)
    if op == "or":
        return (a | c, b & d)
    raise ValueError(op)


def ev_vec(f, V):
    """vectorised evaluation over many valuations at once; V maps atom -> (bool array, bool array)."""
    op = f[0]
    if op == "atom":
        return V[f[1]]
    if op == "not":
        a, b = ev_vec(f[1], V)
        return (b, a)
    (a, b), (c, d) = ev_vec(f[1], V), ev_vec(f[2], V)
    if op == "and":
        return (a & c, b | d)
    if op == "or":
        return (a | c, b & d)
    raise ValueError(op)


def _valuations(atoms, values):
    combos = np.array(list(itertools.product(range(len(values)), repeat=len(atoms))), dtype=np.int64)
    va = np.array([x[0] for x in values], dtype=bool)
    vb = np.array([x[1] for x in values], dtype=bool)
    if len(atoms) == 0:
        return {}
    return {a: (va[combos[:, i]], vb[combos[:, i]]) for i, a in enumerate(atoms)}


def entails(premises, concl, atoms, four_valued: bool = True) -> bool:
    values = list(VAL.values()) if four_valued else [(1, 0), (0, 1)]
    V = _valuations(atoms, values)
    n = len(values) ** len(atoms)
    prem = np.ones(n, dtype=bool)
    for p in premises:
        prem &= ev_vec(p, V)[0]
    return not bool(np.any(prem & ~ev_vec(concl, V)[0]))


def entails_scalar(premises, concl, atoms, four_valued: bool = True) -> bool:
    """independent scalar re-implementation (used by the protected tests)."""
    values = list(VAL.values()) if four_valued else [(1, 0), (0, 1)]
    for combo in itertools.product(values, repeat=len(atoms)):
        v = dict(zip(atoms, combo))
        if all(ev(p, v)[0] == 1 for p in premises) and ev(concl, v)[0] == 0:
            return False
    return True


# ------------------------------------------------------------------ syntax
def show(f) -> str:
    op = f[0]
    if op == "atom":
        return f[1]
    if op == "not":
        return "not " + show(f[1]) if f[1][0] == "atom" else "not (" + show(f[1]) + ")"
    return "(" + show(f[1]) + f" {op} " + show(f[2]) + ")"


def depth(f) -> int:
    return 0 if f[0] == "atom" else 1 + max(depth(g) for g in f[1:])


def atoms_of(f) -> set:
    return {f[1]} if f[0] == "atom" else set().union(*(atoms_of(g) for g in f[1:]))


def rand_formula(rng: random.Random, d: int, atoms: List[str]):
    if d == 0:
        return ["atom", rng.choice(atoms)]
    r = rng.random()
    if r < 0.25:
        return ["not", rand_formula(rng, d - 1, atoms)]
    op = "and" if r < 0.625 else "or"
    a = rand_formula(rng, d - 1, atoms)
    b = rand_formula(rng, rng.randint(0, d - 1), atoms)
    return [op, a, b] if rng.random() < 0.5 else [op, b, a]


def _tid(obj) -> str:
    return hashlib.sha1(json.dumps(obj).encode()).hexdigest()[:16]


# ------------------------------------------------------------------ generation (unlabelled) and labelling
def gen_eval(rng: random.Random, d: int, n_atoms: int) -> dict:
    atoms = ATOMS[:n_atoms]
    reports, val = [], {}
    for a in atoms:
        x = rng.choice("TFBN")
        val[a] = x
        if x in "TB":
            reports.append([a, "+"])
        if x in "FB":
            reports.append([a, "-"])
    rng.shuffle(reports)
    f = rand_formula(rng, d, atoms)
    rec = {"kind": "eval", "atoms": atoms, "reports": reports, "ast": f, "formula": show(f), "depth": depth(f),
           "classical_input": all(val[a] in "TF" for a in atoms)}
    rec["id"] = _tid(["eval", reports, atoms, rec["formula"]])
    return rec


def gen_entail(rng: random.Random, d: int, n_atoms: int, explosion: bool = False) -> dict:
    atoms = ATOMS[:n_atoms]
    if explosion:
        a = rng.choice(atoms)
        prem = [["atom", a], ["not", ["atom", a]]]
        concl = rand_formula(rng, rng.randint(0, d), [x for x in atoms if x != a] or atoms)
    else:
        prem = [rand_formula(rng, rng.randint(0, d), atoms) for _ in range(rng.randint(1, 3))]
        concl = rand_formula(rng, rng.randint(0, d), atoms)
    rec = {"kind": "entail", "prem_ast": prem, "concl_ast": concl, "premises": [show(p) for p in prem],
           "conclusion": show(concl), "depth": max(depth(p) for p in prem + [concl]), "explosion_probe": explosion}
    rec["id"] = _tid(["entail", rec["premises"], rec["conclusion"]])
    return rec


def label(rec: dict) -> dict:
    """adds exact labels in place and returns rec."""
    if rec["kind"] == "eval":
        v = {}
        for a in rec["atoms"]:
            plus = [a, "+"] in rec["reports"]
            minus = [a, "-"] in rec["reports"]
            v[a] = (int(plus), int(minus))
        rec["label"] = NAME[ev(rec["ast"], v)]
    else:
        used = sorted(set().union(*(atoms_of(p) for p in rec["prem_ast"]), atoms_of(rec["concl_ast"])))
        rec["label"] = "yes" if entails(rec["prem_ast"], rec["concl_ast"], used, True) else "no"
        rec["classical_label"] = "yes" if entails(rec["prem_ast"], rec["concl_ast"], used, False) else "no"
    return rec


def pool_of_fde(rec_id: str) -> str:
    b = int(hashlib.sha256(("md-lab-fde-v1|" + rec_id).encode()).hexdigest(), 16) % 100
    return "search" if b < 40 else "select" if b < 60 else "sealed" if b < 80 else "fresh"


FDE_STREAM = {"seed": 20261107, "n_eval": 30000, "n_entail": 20000,
              "eval_depths": [1, 1, 2, 2, 3, 4], "entail_depth_max": 3, "explosion_rate": 0.2}


def stream() -> List[dict]:
    """the full deterministic unlabelled stream (deduplicated by id)."""
    s = FDE_STREAM
    rng = random.Random(s["seed"])
    out, seen = [], set()
    for _ in range(s["n_eval"]):
        r = gen_eval(rng, rng.choice(s["eval_depths"]), rng.randint(2, 4))
        if r["id"] not in seen:
            seen.add(r["id"])
            out.append(r)
    for _ in range(s["n_entail"]):
        r = gen_entail(rng, rng.randint(1, s["entail_depth_max"]), rng.randint(2, 4),
                       explosion=rng.random() < s["explosion_rate"])
        if r["id"] not in seen:
            seen.add(r["id"])
            out.append(r)
    for r in out:
        r["pool"] = pool_of_fde(r["id"])
    return out
