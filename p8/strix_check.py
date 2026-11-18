"""Exact acceptance of a proposed rule set, without torch and without a prover (a copy of the logic of
p8.tm9.exact_try, limits 'std'), so that CPU worker processes on another machine can import it cheaply.
A proposal E for a law L is accepted when the completion of E (or of E with L) ends and L has equal normal forms."""
from __future__ import annotations

import time

from protected.phase5.terms5 import parse_law
from p8 import kb9

KW = dict(max_rules=8, max_steps=200, time_limit=1.0, nf_cap=5000)
ALPHABET = set("xyzwuvabcdef*()= ;")
HEAD = "Write rewrite rules that prove the magma law and have a model with two elements.\n"


def prompt(arm: str, law: str, obst: list) -> str:
    s = HEAD + f"Law: {law}\n"
    if obst and arm in ("act", "unrel", "frozen"):
        s += "Critical pair that does not join: " + " ; ".join(obst) + "\n"
    return s + "Rules:"


def parse_rules(text: str):
    eqs = []
    for part in text.strip().split("\n")[0].split(";"):
        part = part.strip()
        if not part:
            continue
        try:
            e = parse_law(part)
        except Exception:
            break
        eqs.append(e)
    return eqs[:5] or None


def exact_text(args):
    """(key, proposal text, law text) -> (key, how, seconds); how '' when not accepted"""
    key, text, law = args
    t0 = time.perf_counter()
    how = ""
    try:
        E = parse_rules(text)
        L = parse_law(law)
        if E:
            def alone(Es):
                c = kb9.complete(list(Es), **KW)
                if not (c["ok"] and c["rules"]):
                    return False
                try:
                    return kb9.normalise(L[0], c["rules"], 5000) == kb9.normalise(L[1], c["rules"], 5000)
                except kb9.Budget:
                    return False

            def with_law(Es):
                c = kb9.complete(list(Es) + [L], **KW)
                return bool(c["ok"] and c["rules"])
            if alone(E):
                how = "alone"
            elif with_law(E):
                how = "with_law"
            elif len(E) > 1:
                if alone(E[:1]):
                    how = "first"
                elif with_law(E[:1]):
                    how = "first_with_law"
    except RecursionError:
        how = ""
    return key, how, time.perf_counter() - t0
