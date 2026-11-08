"""Prompt builders.  Every switch defaults to the incumbent behaviour (off-switch == incumbent, bit-for-bit;
tested in tests/test_src.py).  Builders read PUBLIC task fields only (protected.data.public_view)."""
from __future__ import annotations

import hashlib
import random

LETTERS = [chr(ord("A") + i) for i in range(26)]

SUBJECT = {"REL": "R", "FUN": "f", "GRAPH": "the graph", "ENDO": "the map", "WORD": "w",
           # phase 2 (new entries only; phase-1 prompts are unchanged bit-for-bit)
           "BOOL": "f", "SET": "S", "MAT2F": "A", "PERM": "p", "TERN": "w", "PART": "the partition"}

DEFAULT_REPAIR = {
    "countermodel": True,     # show the checked countermodel (part of the repair input, paper D6.3)
    "cm_profile": False,      # list the countermodel's property values (paper T6.4 guidance)
    "shuffle": False,         # deterministic per-task option shuffle (position-bias control / augmentation)
    "shuffle_seed": 0,
}

DEFAULT_FDE = {"explain": True}


def _fam_prefix(fam: str) -> str:
    return fam.rstrip("0123456789")


def lit(t: dict, key: str, sign: bool) -> str:
    txt = t["prop_text"][key]
    return txt if sign else "NOT " + txt


def repair_order(t: dict, c: dict) -> list:
    order = list(range(len(t["candidates"])))
    if c["shuffle"]:
        h = hashlib.sha256(f"shuf|{t['id']}|{c['shuffle_seed']}".encode()).hexdigest()
        random.Random(int(h, 16)).shuffle(order)
    return order


def repair_prompt(t: dict, cfg: dict | None = None):
    """returns (prompt, order): letter k shows canonical candidate order[k]."""
    c = {**DEFAULT_REPAIR, **(cfg or {})}
    subj = SUBJECT[_fam_prefix(t["family"])]
    order = repair_order(t, c)
    L = [f"Setting: {t['universe']}."]
    if t.get("axiom_text"):
        L.append(f"Theory: {t['axiom_text']}.")
    L.append(f"Hypotheses about {subj}: " + " and ".join(f"({lit(t, k, s)})" for k, s in t["P"]) + ".")
    L.append(f"Goal: ({lit(t, t['Q'][0], t['Q'][1])}).")
    L.append("The hypotheses do not imply the goal.")
    if c["countermodel"]:
        L.append(f"Countermodel: {t['countermodel']}.")
    if c["cm_profile"]:
        L.append("Countermodel properties: " + "; ".join(
            f"{t['prop_text'][k]}: {'yes' if v else 'no'}" for k, v in t["cm_profile"].items()) + ".")
    L.append("Which single extra hypothesis H makes the hypotheses imply the goal, while H is consistent with "
             "the hypotheses and H alone does not imply the goal?")
    for k, j in enumerate(order):
        key, sign = t["candidates"][j]
        L.append(f"{LETTERS[k]}. {lit(t, key, sign)}")
    L.append("Answer:")
    return "\n".join(L), order


FDE_HEADER = ("Four-valued logic (Belnap-Dunn): every atom is told true, told false, both, or neither; "
              "an atom with no report is neither. not swaps told-true and told-false; (A and B) is told true iff "
              "both are, told false iff either is; (A or B) is told true iff either is, told false iff both are.")


def fde_prompt(r: dict, cfg: dict | None = None):
    """returns (prompt, n_options); options are in canonical label order (protected.fde.EVAL/ENTAIL_LABELS)."""
    c = {**DEFAULT_FDE, **(cfg or {})}
    L = [FDE_HEADER] if c["explain"] else []
    if r["kind"] == "eval":
        rep = [f"{a} is told {'true' if s == '+' else 'false'}" for a, s in r["reports"]]
        L.append("Reports: " + ("; ".join(rep) if rep else "none") + ".")
        L.append(f"Formula: {r['formula']}")
        L.append("Value of the formula?")
        L += ["A. true (told true only)", "B. false (told false only)", "C. both", "D. neither"]
        n = 4
    else:
        L.append("Premises: " + " ; ".join(r["premises"]))
        L.append(f"Conclusion: {r['conclusion']}")
        L.append("Does the conclusion follow, i.e. is it told true in every valuation where all premises are "
                 "told true?")
        L += ["A. yes", "B. no"]
        n = 2
    L.append("Answer:")
    return "\n".join(L), n
