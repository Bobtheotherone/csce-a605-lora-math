"""Phase 6 clause-program proposer arm (LLM).  PROPOSES ONLY: protected.phase6.clause6.check_law accepts.

Prompt p6clause-v1 (generic; frozen): explains the clause-model format, shows in-context examples taken only from
certified programs of NON-open laws (the system's own archive), then the target law.  The model writes one program
line; a token mask keeps it to the DSL's characters.
"""
from __future__ import annotations

import json
import time
from pathlib import Path

from protected.phase5.terms5 import show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D

DSL_CHARS = set("SC()<>,;&=> xyzwuvh0123456789")

HEAD = ("Clause models of a magma law.  Elements are finite binary trees built from atoms with a pairing "
        "constructor <a,b>.  A program is a list of clauses separated by ' ; '.  A clause "
        "'S(p1,q1,h1) & S(p2,q2,h2) => C(a,b,c)' says: whenever each h_i is a value of p_i*q_i, the product a*b is "
        "the element c.  Every product not given by a clause is the free pair <a,b>.  The program must define a "
        "function (no two clauses give different values to the same product) in which the law holds for all "
        "trees.\n")


def prompt_clause(law_text: str, shots) -> str:
    ex = "".join(f"Law: {a}\nProgram: {b}\n" for a, b in shots)
    return HEAD + ex + f"Law: {law_text}\nProgram:"


def propose_and_check(model, laws: dict, shots, k: int, T=1.0, top_p=0.95, seed=0, max_new=96, budget=20000,
                      log=print):
    """laws: {name: law}.  Samples k programs per law, checks each distinct parsed program.
    Returns {name: {"samples", "parsed", "distinct", "certified": [program text, ...]}}."""
    from src import qwen5
    names = list(laws)
    prompts = [prompt_clause(show_law(laws[n]), shots) for n in names]
    t0 = time.time()
    outs = qwen5.generate(model, prompts, k, T=T, top_p=top_p, max_new=max_new, seed=seed, alphabet=DSL_CHARS,
                          budget=budget)
    res = {}
    for n, texts in zip(names, outs):
        law = laws[n]
        nv = D.nvars(law)
        seen, parsed, cert = set(), 0, []
        for tx in texts:
            try:
                prog = D.parse_program(tx, nv)
            except (D.ParseError, IndexError, RecursionError):
                continue
            parsed += 1
            key = D.show_program(prog, nv)
            if key in seen:
                continue
            seen.add(key)
            ok, _ = C.check_law(law, prog, max_branches=3000)
            if ok:
                cert.append(key)
                log(f"CERTIFIED {n}: {key}")
        res[n] = {"samples": len(texts), "parsed": parsed, "distinct": len(seen), "certified": cert}
    log(f"proposal+check {time.time() - t0:.0f}s")
    return res
