"""Phase 8, night of 2026-11-16: the other provers (Twee 2.6.1, Prover9 2009-11A; downloads approved by the user).

  twee_job(id, law, cuts, goal, timeout)                 a job for p8.tptp.run_batch (TPTP input)
  p9_job(id, law, cuts, goal, hints, timeout)            a Prover9 job; `hints` are candidate equations that only steer
                                                         the search (a hint is never assumed: soundness does not depend on it)
  twee_lemmas(proof_text), p9_equations(proof_text)      the Skolem-free equations of a proof, in proof order: they are
                                                         offered to the Vampire chain engine as candidates, and the chain
                                                         that Vampire re-proves is what compiles to Lean (p8.lean_cert)
Human-written machinery.  A proof found by Twee or Prover9 is "checker-accepted" only after the Vampire chain is
complete, and "verified" only with the Lean certificate.
"""
from __future__ import annotations

import re

from protected.phase5.terms5 import canon
from p8 import tptp as T

EXT = "/mnt/d/Claude/Project_LoRA/lab/external"
TWEE = f"{EXT}/twee/twee-2.6.1-linux-amd64/twee"
P9 = f"{EXT}/prover9/usr/bin/prover9"
P9_LIB = f"{EXT}/prover9/usr/lib/x86_64-linux-gnu"
PROVED = ("Theorem", "Unsatisfiable", "ContradictoryAxioms")


def twee_job(jid, law, cuts=(), goal=None, timeout=5.0, args=("--tstp", "--no-colour")) -> dict:
    return {"id": jid, "prover": "twee", "bin": TWEE, "args": list(args), "tptp": T.problem(law, cuts, goal),
            "timeout": timeout}


def p9_term(t, names) -> str:
    if isinstance(t, int):
        return names[t]
    return f"m({p9_term(t[0], names)},{p9_term(t[1], names)})"


def p9_eq(eq) -> str:
    names = [f"V{i}" for i in range(64)]
    return f"{p9_term(eq[0], names)} = {p9_term(eq[1], names)}"


def p9_input(law, cuts=(), goal=None, hints=(), timeout=10.0, extra=()) -> str:
    out = ["set(prolog_style_variables).", f"assign(max_seconds, {max(1, int(timeout))}).", "clear(print_initial_clauses).",
           "clear(print_kept).", "clear(print_given)."] + list(extra)
    out += ["formulas(assumptions)."] + [f"  {p9_eq(e)}." for e in [law] + list(cuts)] + ["end_of_list."]
    out += ["formulas(goals).", f"  {p9_eq(goal) if goal is not None else 'V0 = V1'}.", "end_of_list."]
    if hints:
        out += ["formulas(hints)."] + [f"  {p9_eq(e)}." for e in hints] + ["end_of_list."]
    return "\n".join(out) + "\n"


def p9_job(jid, law, cuts=(), goal=None, hints=(), timeout=10.0, extra=()) -> dict:
    return {"id": jid, "prover": "prover9", "bin": P9, "lib": P9_LIB, "tptp": p9_input(law, cuts, goal, hints, timeout, extra),
            "timeout": timeout}


# ------------------------------------------------------------------ equations of a foreign proof
def _side(s: str, i: int, names: dict):
    """parses 'm(X,m(Y,Z))' (upper-case variables) from s[i]; returns (term, next index)."""
    if s.startswith("m(", i):
        a, i = _side(s, i + 2, names)
        if s[i] != ",":
            raise ValueError(s)
        b, i = _side(s, i + 1, names)
        if s[i] != ")":
            raise ValueError(s)
        return (a, b), i + 1
    j = i
    while j < len(s) and (s[j].isalnum() or s[j] == "_"):
        j += 1
    name = s[i:j]
    if not name or not name[0].isupper():
        raise ValueError("not a variable: " + name)
    return names.setdefault(name, len(names)), j


def _eq_of(text: str):
    """an equation 'lhs = rhs' over m and upper-case variables -> canonical equation, or None (constants, other symbols)."""
    s = text.replace(" ", "")
    if s.count("=") != 1:
        return None
    k = s.index("=")
    names = {}
    try:
        x, i = _side(s, 0, names)
        if i != k:
            return None
        y, j = _side(s, k + 1, names)
        if j != len(s):
            return None
    except (ValueError, IndexError):
        return None
    if x == y:
        return None
    return canon(x, y)


def twee_lemmas(proof_text: str) -> list:
    """the lemmas of a Twee proof, in order ('Lemma n: lhs = rhs.')."""
    out = []
    for m in re.finditer(r"^Lemma \d+: (.+?)\.\s*$", proof_text, re.M):
        e = _eq_of(m.group(1))
        if e is not None:
            out.append(e)
    return out


def p9_equations(proof_text: str) -> list:
    """the positive unit equations without constants of a Prover9 proof, in order."""
    out = []
    for m in re.finditer(r"^\d+ (.+?)\.\s+\[", proof_text, re.M):
        cl = m.group(1).strip()
        if "!=" in cl or "|" in cl or "#" in cl:
            cl = cl.split("#")[0].strip()
            if "!=" in cl or "|" in cl:
                continue
        e = _eq_of(cl)
        if e is not None:
            out.append(e)
    return out
