"""Phase 8: lemma chains for the collapse channel.

A chain for a law L is a list of proved lemmas W1, ..., Wk (each proved by Vampire from L and the earlier lemmas)
followed by a proof of x = y from L, W1..Wk.  Proposers (a LoRA, an untrained model, a symbolic generator) only
supply candidate equations; one prover call per "leg" decides, with the conjecture
        W_c1 | W_c2 | ... | (x = y)
(p8.tptp.multi_problem): the prover stops at the first disjunct it can prove.  Legs run for many laws at once.

State of one law: {"law", "cuts": [eq], "proofs": [(eq or None, proof text)], "secs", "legs", "solved"}.
"""
from __future__ import annotations

import json
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import tptp as T

CASC = ["--mode", "casc"]


def _key(e) -> str:
    """an equation up to renaming of the variables and a swap of the sides (same as p8.arm8b.eq_key); B1, 2026-11-16."""
    return min(show_law(canon(e[0], e[1])), show_law(canon(e[1], e[0])))


def new_state(law_text) -> dict:
    return {"law": law_text, "cuts": [], "proofs": [], "secs": 0.0, "legs": 0, "solved": False, "tried": 0}


def norm_eq(text: str):
    """canonical equation from a proposer's text, or None (unparsable, trivial, or x = y itself)."""
    try:
        eq = parse_law(text)
    except Exception:
        return None
    if eq[0] == eq[1]:
        return None
    if isinstance(eq[0], int) and isinstance(eq[1], int):
        return None
    return eq


def legs(states: dict, cands: dict, b: float, out_dir: Path, tag: str, workers: int = 6, max_rounds: int = 8,
         budget: float = 1e9, strategies=("D10", "LRS")) -> None:
    """states: {id: state}; cands: {id: [canonical equations]} (fresh candidates for this call).  Repeats legs
    while some law proves a new lemma: a law's leg uses its remaining candidates; a proved lemma becomes a cut.
    Stops for a law when x = y is proved, when a leg proves nothing within b, or when its time budget is spent."""
    out_dir.mkdir(parents=True, exist_ok=True)
    live = {}                                   # B1: candidates and cuts compared up to renaming AND side swap,
    for i, cs in cands.items():                 # duplicates dropped, so that no two offered goals are one equation
        if states[i]["solved"]:
            continue
        seen = {_key(x) for x in states[i]["cuts"]}
        live[i] = []
        for c in cs:
            if _key(c) not in seen:
                seen.add(_key(c))
                live[i].append(c)
    for rnd in range(max_rounds):
        probs = {}
        for i, cs in live.items():
            s = states[i]
            if s["solved"] or s["secs"] >= budget:
                continue
            probs[i] = T.multi_problem(parse_law(s["law"]), s["cuts"], cs)
        if not probs:
            return
        res = T.prove_many(probs, out_dir / f"{tag}_r{rnd}.jsonl", b, strategies, workers, K.log)
        nxt = {}
        for i in probs:
            s = states[i]
            r = res.get(i, {})
            s["secs"] = round(s["secs"] + r.get("secs", b * len(strategies)), 2)
            s["legs"] += 1
            s["tried"] += len(live[i])
            if r.get("status") != "Theorem":
                continue
            g = T.proved_goal(r["proof"], live[i])
            if g is None:
                continue
            if g == -1:
                s["solved"] = True
                s["proofs"].append((None, r["proof"]))
                continue
            w = live[i][g]
            s["cuts"].append(w)
            s["proofs"].append((w, r["proof"]))
            rest = [c for k, c in enumerate(live[i]) if k != g and _key(c) != _key(w)]     # B1
            nxt[i] = rest                                           # try the remaining candidates (and x = y) again
        live = nxt
        if not live:
            return


def dump_states(states: dict, path: Path):
    out = {}
    for i, s in states.items():
        d = dict(s)
        d["cuts"] = [show_law(c) for c in s["cuts"]]
        d["proofs"] = [[None if g is None else show_law(g), p] for g, p in s["proofs"]]
        out[i] = d
    Path(path).write_text(json.dumps(out))


def load_states(path: Path) -> dict:
    out = {}
    for i, d in json.loads(Path(path).read_text()).items():
        d["cuts"] = [parse_law(c) for c in d["cuts"]]
        d["proofs"] = [(None if g is None else parse_law(g), p) for g, p in d["proofs"]]
        out[i] = d
    return out
