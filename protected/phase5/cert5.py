"""Phase 5 certificate export (JSON) for independent re-checking (tools/indep_check5.py, written separately)."""
from __future__ import annotations

import json

VARNAMES = "xyzwuvabdefghijklmnopqrst"   # no 'c': constants are c0, c1, ...


def _show(t, names, top=True):
    if isinstance(t, int):
        if t not in names:
            names[t] = VARNAMES[len(names)] if len(names) < len(VARNAMES) else f"v{len(names)}"
        return names[t]
    if isinstance(t, str):
        return t
    s = f"{_show(t[0], names, False)}*{_show(t[1], names, False)}"
    return s if top else f"({s})"


def eq_text(a, b) -> str:
    names: dict = {}
    return f"{_show(a, names)} = {_show(b, names)}"


def export(rules, eqs, order: str, law, extra_laws=()) -> dict:
    def pair(a, b):
        names: dict = {}
        return [_show(a, names), _show(b, names)]
    return {"order": order, "rules": [pair(l, r) for l, r in rules], "eqs": [pair(s, t) for s, t in eqs],
            "law": eq_text(*law), "extra_laws": [eq_text(*x) for x in extra_laws]}


def dump(path, cert: dict):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=1)
