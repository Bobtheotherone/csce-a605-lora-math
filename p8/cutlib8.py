"""Phase 8: the static 'universal cut library' (collapse channel), the simplest retrieval control of INVARIANTS A7.

A fixed, law-independent list of candidate lemmas: the equations that occur in the clean Vampire proofs of the most
NON-TARGET trivial laws of the training split (runs8/data/proof_rows.json, rows with p8.steps8.is_dev false; the
held-out laws never enter the counts).  Lemmas are counted up to renaming and side swap (canon_swap), each law
counts once, the law itself and x = y are not lemmas.  candidates(law_text, k) returns the top-k lemmas as canonical
equations in the form p8.chain.legs expects; the list does not depend on the law (only a candidate equal to the law
itself is dropped).

Human-written machinery, to be credited next to any result it produces: this file, the rule 'rank by number of
laws', and the Vampire proofs behind the counts.

  python -m p8.cutlib8 build [--top 200] [--out runs8/agents/collapse-anatomy/cutlib.json]
  python -m p8.cutlib8 show [--k 30]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law, size, variables

LAB = Path(__file__).resolve().parents[1]
ROWS = LAB / "runs8" / "data" / "proof_rows.json"
LIB = Path(os.environ.get("P8_CUTLIB", str(LAB / "runs8" / "agents" / "collapse-anatomy" / "cutlib.json")))


def canon_swap(eq):
    """the canonical form of an equation up to renaming and side swap: the orientation whose text is shorter, then
    smaller.  canon_swap(canon_swap(e)) == canon_swap(e)."""
    a, b = canon(eq[0], eq[1]), canon(eq[1], eq[0])
    ka, kb = show_law(a), show_law(b)
    return a if (len(ka), ka) <= (len(kb), kb) else b


def key(eq) -> str:
    return show_law(canon_swap(eq))


def is_collapse(eq) -> bool:
    return isinstance(eq[0], int) and isinstance(eq[1], int) and eq[0] != eq[1]


# Named small equations.  The name is the property of the magma (several texts can state the same property).
_NAMED_TEXT = {
    "x*x = x": "idempotence",
    "x*y = x": "left projection",
    "x*y = y": "right projection",
    "x*y = z*w": "constant",
    "x*x = y*z": "constant",
    "x*y = y*z": "constant",
    "x*y = z*x": "constant",
    "x*x = y*y": "constant squares",
    "x*y = x*z": "left-determined",
    "x*y = x*x": "left-determined",
    "x*y = z*y": "right-determined",
    "x*y = y*y": "right-determined",
    "x*y = y*x": "commutativity",
}
NAMED = {key(parse_law(t)): n for t, n in _NAMED_TEXT.items()}
MIRROR_NAME = {"left projection": "right projection", "right projection": "left projection",
               "left-determined": "right-determined", "right-determined": "left-determined",
               "S*a = S*b regular": "a*S = b*S regular", "a*S = b*S regular": "S*a = S*b regular",
               "S*a = S*b erasing": "a*S = b*S erasing", "a*S = b*S erasing": "S*a = S*b erasing"}
MILESTONES = set(NAMED.values()) | {"x = T without x"}


def shape(eq) -> str:
    """a coarse class of an equation: a named small form, or a generic class.
    'x = T without x' forces x = y in one more step; 'erasing' means the two sides have different variable sets;
    'S*a = S*b' (shared left factor) and 'a*S = b*S' (shared right factor) are the cancellation-like forms."""
    l, r = eq
    if isinstance(l, int) and isinstance(r, int):
        return "x = y" if l != r else "x = x"
    k = key(eq)
    if k in NAMED:
        return NAMED[k]
    if isinstance(r, int):
        l, r = r, l
    if isinstance(l, int):
        vs = variables(r)
        if l not in vs:
            return "x = T without x"
        return "x = T(x)" if len(vs) == 1 else "x = T(x, others)"
    reg = " regular" if variables(l) == variables(r) else " erasing"
    if l[0] == r[0]:
        return "S*a = S*b" + reg
    if l[1] == r[1]:
        return "a*S = b*S" + reg
    return "T = T'" + reg


def law_lemmas(row) -> list:
    """[(key, raw text, index in the proof's lemma list)] of one proof row: first occurrences only, without x = y,
    without x = x and without the law itself."""
    lk = key(parse_law(row["law"]))
    seen, out = set(), []
    for i, w in enumerate(row["lemmas"]):
        eq = parse_law(w)
        if isinstance(eq[0], int) and isinstance(eq[1], int):
            continue
        k = key(eq)
        if k == lk or k in seen:
            continue
        seen.add(k)
        out.append((k, w, i))
    return out


def build(rows: list, top: int = 200) -> dict:
    """the library from proof rows; rows of held-out laws (p8.steps8.is_dev) are skipped here, whatever is passed."""
    from p8.steps8 import is_dev
    cnt, disp, pos, pen = Counter(), defaultdict(Counter), defaultdict(list), Counter()
    n_train = n_dev = 0
    for r in rows:
        if is_dev(r["law"]):
            n_dev += 1
            continue
        n_train += 1
        ll = law_lemmas(r)
        m = len(r["lemmas"])
        for k, w, i in ll:
            cnt[k] += 1
            disp[k][w] += 1
            pos[k].append(i / max(1, m - 1))
        if ll and r["lemmas"] and r["lemmas"][-1] == "x = y" and ll[-1][2] == m - 2:
            pen[ll[-1][0]] += 1
    order = sorted(cnt, key=lambda k: (-cnt[k], len(k), k))
    lem = []
    for rank, k in enumerate(order[:top], 1):
        text = sorted(disp[k].items(), key=lambda kv: (-kv[1], kv[0]))[0][0]     # the orientation seen most often
        eq = parse_law(text)
        lem.append({"rank": rank, "eq": text, "key": k, "laws": cnt[k], "share": round(cnt[k] / max(1, n_train), 4),
                    "shape": shape(eq), "size": size(eq[0]) + size(eq[1]),
                    "mean_pos": round(sum(pos[k]) / len(pos[k]), 3), "penultimate": pen[k]})
    return {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "what": "lemmas of clean Vampire proofs of non-target "
            "trivial laws (training split only), ranked by the number of laws whose proof contains them; counted up "
            "to renaming and side swap", "train_laws": n_train, "held_out_laws_skipped": n_dev,
            "distinct_lemmas": len(cnt), "top": top, "lemmas": lem}


@lru_cache(maxsize=8)
def _load(path: str) -> tuple:
    d = json.loads(Path(path).read_text())
    return tuple((parse_law(e["eq"]), e["key"], shape(parse_law(e["eq"]))) for e in d["lemmas"])


def candidates(law_text: str, k: int = 30, path=None, skip_collapse_like: bool = False) -> list:
    """the top-k library lemmas as canonical equations (terms5 pairs), best first.  Static: the same list for every
    law, except that an entry equal to the law itself (up to renaming and side swap) is skipped.
    skip_collapse_like=True leaves out the entries of shape 'x = T without x' (each of them is equivalent to x = y,
    which a leg of p8.chain.legs asks for anyway), so that all k slots go to genuine intermediate lemmas."""
    try:
        lk = key(parse_law(law_text))
    except Exception:
        lk = None
    out = []
    for eq, ek, sh in _load(str(path or LIB)):
        if len(out) >= k:
            break
        if ek != lk and not (skip_collapse_like and sh == "x = T without x"):
            out.append(eq)
    return out


def next_candidates(law_text: str, k: int, state: dict = None, path=None, skip_collapse_like: bool = False) -> list:
    """the next k library lemmas for a law, from a cursor kept in `state` ("ctl_lib_offset", a plain int that
    p8.chain.dump_states preserves): successive calls give consecutive, disjoint slices of the static list, skipping
    the law itself and the cuts already proved.  Used by p8.controls8.control_texts for the arm 'cutlib'."""
    state = {} if state is None else state
    try:
        lk = key(parse_law(law_text))
    except Exception:
        lk = None
    known = {lk}
    for c in state.get("cuts", []):
        known.add(key(parse_law(c) if isinstance(c, str) else c))
    lib = _load(str(path or LIB))
    off, out = int(state.get("ctl_lib_offset", 0)), []
    while off < len(lib) and len(out) < k:
        eq, ek, sh = lib[off]
        off += 1
        if ek in known or (skip_collapse_like and sh == "x = T without x"):
            continue
        out.append(eq)
    state["ctl_lib_offset"] = off
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "show"])
    ap.add_argument("--top", type=int, default=200)
    ap.add_argument("--k", type=int, default=30)
    ap.add_argument("--out", default=str(LIB))
    a = ap.parse_args(argv)
    if a.cmd == "build":
        lib = build(json.loads(ROWS.read_text()), a.top)
        lib["source"] = "runs8/data/proof_rows.json"
        lib["source_sha256"] = hashlib.sha256(ROWS.read_bytes()).hexdigest()
        Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        Path(a.out).write_text(json.dumps(lib, indent=1))
        print(f"cutlib: {len(lib['lemmas'])} lemmas from {lib['train_laws']} training laws "
              f"({lib['held_out_laws_skipped']} held-out laws skipped, {lib['distinct_lemmas']} distinct lemmas) -> {a.out}")
    for i, eq in enumerate(candidates("", a.k, a.out), 1):
        print(i, show_law(eq))


if __name__ == "__main__":
    main()
