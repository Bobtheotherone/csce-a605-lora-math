"""PROTECTED (phase 3). Exact checkers with certificates for criteria (ii)-(iv) of the pre-registered definition.

(ii)  valid(law, K): K_n |= law for every enumerated size n of K (labelled |=_n, never entailment), exhaustive over
      all structures and all assignments; IMP laws must be non-vacuous (antecedent satisfied in some K-structure of
      size >= 2) and are REDUCIBLE when their consequent alone is valid in K (then only the EQ consequent counts).
(iii) nontrivial(law): a checked countermodel in the base abstraction (all magmas): exhaustive over every magma of
      size 2 and 3, then Z3 at size 4.
(iv)  novel(law, K): a checked countermodel M (a magma of size 2-4) with M |= KB_K and M |/= law, where
      KB_K = applicable frozen corpus laws (certified valid for training classes K' that contain K) together with
      the frozen fact-list laws valid in K.  No countermodel within the bounds => NOT novel (conservative).
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np

from . import laws3 as L
from .algebra3 import SIZES, has_identity, is_assoc, is_comm, is_idem, is_latin, is_quandle

HERE = Path(__file__).parent


def facts() -> list:
    d = json.loads((HERE / "facts3.json").read_text(encoding="utf-8"))
    return [(name, L.parse_canonical(text)) for name, text in d["facts"]]


MEMBERSHIP = {
    "SG": lambda T: is_assoc(T),
    "CSG": lambda T: is_assoc(T) & is_comm(T),
    "MON": lambda T: is_assoc(T) & has_identity(T),
    "BAND": lambda T: is_assoc(T) & is_idem(T),
    "QG": lambda T: is_latin(T),
    "LOOP": lambda T: is_latin(T) & has_identity(T),
    "QND": lambda T: is_quandle(T),
}


def small_magmas():
    """every magma of size 2 and 3 (16 + 19683 tables)."""
    out = {}
    for m in (2, 3):
        out[m] = np.array(list(itertools.product(range(m), repeat=m * m)), dtype=np.int8).reshape(-1, m, m)
    return out


class Checker:
    def __init__(self, classes: dict, corpus: dict | None = None):
        """classes: algebra3.build_all(); corpus: {training class: [canonical laws certified valid there]}."""
        self.cl = classes
        self.corpus = corpus or {}
        self.mag = small_magmas()
        self.facts = facts()
        self._kb_cache = {}
        self._valid_cache = {}

    # ---------------------------------------------------------- (ii) validity
    def valid(self, law, cls: str) -> dict:
        k = (L.show(law), cls)
        if k in self._valid_cache:
            return self._valid_cache[k]
        sizes, nonvac = {}, False
        res = {"valid": True, "sizes": sizes, "nonvacuous": True, "reduces_to": None, "counterexample": None}
        for n in SIZES[cls]:
            T = self.cl[cls][n]
            if len(T) == 0:
                continue
            holds, ante = L.evaluate(law, T)
            sizes[n] = int(len(T))
            if n >= 2 and ante.any():
                nonvac = True
            if not holds.all():
                s, a = L.violation(law, T)
                res.update(valid=False, counterexample={"n": n, "table": T[s].tolist(), "assignment": a})
                break
        if res["valid"] and law[0] == "IMP":
            res["nonvacuous"] = nonvac
            cons = L.canonical(("EQ", law[2]))
            if cons is not None and self.valid(cons, cls)["valid"]:
                res["reduces_to"] = L.show(cons)
        self._valid_cache[k] = res
        return res

    # ---------------------------------------------------------- (iii) nontriviality
    def nontrivial(self, law, z3_timeout_ms: int = 20000) -> dict:
        for m, T in self.mag.items():
            v = L.violation(law, T)
            if v is not None:
                return {"nontrivial": True, "method": f"exhaustive magmas of size {m}",
                        "countermodel": {"table": T[v[0]].tolist(), "assignment": v[1]}}
        cm = z3_countermodel(law, 4, [], z3_timeout_ms)
        if cm is not None:
            return {"nontrivial": True, "method": "z3 size 4", "countermodel": cm}
        return {"nontrivial": False, "method": "no magma countermodel of size <= 4", "countermodel": None}

    # ---------------------------------------------------------- (iv) novelty
    def applicable_corpus(self, cls: str) -> list:
        """corpus laws certified for training classes K' with K subset of K' (inclusion checked on all K-structures)."""
        out = []
        for kp, laws in self.corpus.items():
            if kp == cls:
                out += laws
                continue
            if kp in MEMBERSHIP and all(bool(MEMBERSHIP[kp](T).all()) for T in self.cl[cls].values() if len(T)):
                out += laws
        return out

    def kb(self, cls: str):
        if cls not in self._kb_cache:
            laws = list(self.applicable_corpus(cls))
            fact_laws = [f for _, f in self.facts if f is not None and self.valid(f, cls)["valid"]]
            laws += fact_laws
            masks = {}
            for m, T in self.mag.items():
                ok = np.ones(len(T), dtype=bool)
                for law in laws:
                    ok &= L.evaluate(law, T)[0]
                masks[m] = ok
            self._kb_cache[cls] = (laws, masks, len(fact_laws))
        return self._kb_cache[cls]

    def novel(self, law, cls: str, z3_timeout_ms: int = 30000) -> dict:
        laws, masks, nf = self.kb(cls)
        for m, T in self.mag.items():
            sat = T[masks[m]]
            if len(sat):
                v = L.violation(law, sat)
                if v is not None:
                    return {"novel": True, "method": f"exhaustive magmas of size {m} satisfying KB", "kb_laws": len(laws),
                            "kb_facts": nf, "countermodel": {"table": sat[v[0]].tolist(), "assignment": v[1]}}
        cm = z3_countermodel(law, 4, laws, z3_timeout_ms)
        if cm is not None:
            return {"novel": True, "method": "z3 size 4 satisfying KB", "kb_laws": len(laws), "kb_facts": nf,
                    "countermodel": cm}
        return {"novel": False, "method": "no KB countermodel of size <= 4 (bounded)", "kb_laws": len(laws),
                "kb_facts": nf, "countermodel": None}

    # ---------------------------------------------------------- combined
    def certify(self, law, cls: str) -> dict:
        """(ii)-(iv) with certificates; stops at the first failed criterion."""
        rec = {"law": L.show(law), "class": cls, "ops": L.law_ops(law), "kind": law[0]}
        v = self.valid(law, cls)
        rec["valid"] = v
        if not v["valid"] or not v["nonvacuous"] or v["reduces_to"]:
            rec["status"] = "invalid" if not v["valid"] else ("vacuous" if not v["nonvacuous"] else "reducible")
            return rec
        nt = self.nontrivial(law)
        rec["nontrivial"] = nt
        if not nt["nontrivial"]:
            rec["status"] = "trivial"
            return rec
        nv = self.novel(law, cls)
        rec["novel"] = nv
        rec["status"] = "certified" if nv["novel"] else "not_novel"
        return rec


def z3_countermodel(law, m: int, kb_laws: list, timeout_ms: int):
    """a magma of size m satisfying every law of kb_laws and violating `law`, or None (Z3, bounded)."""
    import z3
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    f = z3.Function("f", z3.IntSort(), z3.IntSort(), z3.IntSort())
    for i in range(m):
        for j in range(m):
            s.add(f(i, j) >= 0, f(i, j) < m)

    def term(t, env):
        if t[0] == "v":
            return env[t[1]]
        return f(term(t[1], env), term(t[2], env))
    for kl in kb_laws:
        k = max(L.nvars(kl), 1)
        for asg in itertools.product(range(m), repeat=k):
            env = list(asg)
            if kl[0] == "EQ":
                s.add(term(kl[1][0], env) == term(kl[1][1], env))
            else:
                s.add(z3.Implies(term(kl[1][0], env) == term(kl[1][1], env), term(kl[2][0], env) == term(kl[2][1], env)))
    k = max(L.nvars(law), 1)
    ev = [z3.Int(f"e{i}") for i in range(k)]
    for e in ev:
        s.add(e >= 0, e < m)
    if law[0] == "EQ":
        s.add(term(law[1][0], ev) != term(law[1][1], ev))
    else:
        s.add(term(law[1][0], ev) == term(law[1][1], ev), term(law[2][0], ev) != term(law[2][1], ev))
    if s.check() != z3.sat:
        return None
    mod = s.model()
    table = [[mod.eval(f(i, j)).as_long() for j in range(m)] for i in range(m)]
    asg = tuple(mod.eval(e).as_long() for e in ev)
    T = np.array([table], dtype=np.int8)                       # re-check the witness exactly (trust only the checker)
    if L.violation(law, T) is None or any(not L.evaluate(kl, T)[0][0] for kl in kb_laws):
        return None
    return {"table": table, "assignment": asg}
