"""Phase 8: the lemma proposer's prompt (generic, frozen before any target is touched) and its training rows.

Training rows come only from certified proofs of NON-TARGET laws (runs8/data/proof_rows.json, p8.provedata): a
target is always an equation a sound prover derived from the law, and the same proof compiles to a Lean certificate.
A row asks for a later lemma of the proof given the law and up to three earlier lemmas (a random thinning of the
proof, so that the "known" lines look like the cuts a chain accumulates at run time).
  python -m p8.steps8 rows            -> runs8/data/step_rows.json (train) and step_rows_dev.json (held-out laws)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random

from protected.phase5.terms5 import parse_law, size
from p8 import common as K

PROMPT_ID = "p8step-v1"
HEAD = ("A magma law that forces x = y. Equations derived from the law, in the order of a proof that ends with "
        "x = y.\n")
ALPHABET = set("xyzwuvabcdefgh*()= ")
OUT = K.LAB / "runs8" / "data"


def prompt(law_text: str, known: list) -> str:
    s = HEAD + f"Law: {law_text}\n"
    for w in known[-3:]:
        s += f"Derived: {w}\n"
    return s + "Derived:"


def eq_size(text: str) -> int:
    e = parse_law(text)
    return size(e[0]) + size(e[1])


def is_dev(law_text: str) -> bool:
    return int(hashlib.sha256(("p8dev|" + K.key(parse_law(law_text))).encode()).hexdigest(), 16) % 10 == 0


def build(rows, seed=0, per_law=8, keep_p=0.4, max_factor=2.0):
    rng = random.Random(seed)
    out = []
    for r in rows:
        lim = max_factor * eq_size(r["law"])
        lem = [w for w in r["lemmas"] if w != "x = y" and eq_size(w) <= lim]
        if not lem:
            continue
        ex = []
        for _ in range(4):                                          # several random thinnings of the proof
            kept = [w for w in lem if rng.random() < keep_p] or [rng.choice(lem)]
            for j, w in enumerate(kept):
                ex.append({"prompt": prompt(r["law"], kept[:j]), "target": w, "law": r["law"]})
        rng.shuffle(ex)
        seen, n = set(), 0
        for e in ex:
            k = (e["prompt"], e["target"])
            if k in seen:
                continue
            seen.add(k)
            out.append(e)
            n += 1
            if n >= per_law:
                break
    return out


def pool_keys() -> set:
    """duality classes of the phase-5 HARD development pool, p8.common.dev_laws('train', ('HARD',)): it contains every
    law of runs8/sets/dev.json, on which the arms are compared.  8 laws of proof_rows.json (source alps:TRIVIAL) share a
    class with it, 7 of them dev.json laws below L0300 (takeover review 2026-11-16, runs8/agents/data-v2/leak_detail.json)."""
    return {K.key(parse_law(t)) for _, t in K.dev_laws("train", ("HARD",))}


def row_equations(e) -> list:
    """the law, the target and the 'Derived:' lines shown in the prompt of a row."""
    known = [ln[len("Derived: "):] for ln in e["prompt"].split("\n") if ln.startswith("Derived: ")]
    return [e["law"], e["target"]] + known


def clean(rows, bad, pool) -> list:
    """the rows none of whose equations is in a firewall class (those classes never appear in training data, also not
    as a lemma: p8.check8 check 2b) or in a class of the development pool (train/dev leak).  build() is unchanged, so
    the kept rows are exactly the rows the unfiltered build made (integration 2026-11-16)."""
    drop = set(bad) | set(pool)
    return [e for e in rows if not any(K.key(parse_law(t)) in drop for t in row_equations(e))]


def cmd_rows(a):
    rows = json.loads((OUT / "proof_rows.json").read_text())
    bad = K.firewall_keys()
    for r in rows:
        assert K.key(parse_law(r["law"])) not in bad, "target or calibration law in the training material"
    pool = pool_keys()
    tr = [r for r in rows if not is_dev(r["law"])]
    dv = [r for r in rows if is_dev(r["law"])]
    raw_tr, raw_dv = build(tr, 0), build(dv, 1)
    ex_tr, ex_dv = clean(raw_tr, bad, pool), clean(raw_dv, bad, pool)
    (OUT / "step_rows.json").write_text(json.dumps(ex_tr, indent=0))
    (OUT / "step_rows_dev.json").write_text(json.dumps(ex_dv, indent=0))
    info = {"prompt": PROMPT_ID, "time": K.now(), "train_laws": len(tr), "dev_laws": len(dv), "train_rows": len(ex_tr),
            "dev_rows": len(ex_dv), "dropped_train_rows": len(raw_tr) - len(ex_tr),
            "dropped_dev_rows": len(raw_dv) - len(ex_dv), "proof_rows_sha256": K.sha_file(OUT / "proof_rows.json"),
            "step_rows_sha256": K.sha_file(OUT / "step_rows.json"),
            "step_rows_dev_sha256": K.sha_file(OUT / "step_rows_dev.json"),
            "firewall": "asserted: no law of the frozen open list, the listed order-five laws or the ladder units; "
            "rows dropped when the law, the target or a known line is in a firewall class or in a class of the "
            "phase-5 HARD development pool (2026-11-16)"}
    (OUT / "step_rows_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    print("example prompt:\n" + ex_tr[0]["prompt"] + " " + ex_tr[0]["target"])


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["rows"])
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
