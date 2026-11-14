"""Phase 8: certified training material for the lemma proposer (collapse channel), from NON-TARGET laws only.

Sources (law texts only): ALPS's screened laws with public status TRIVIAL (runs8/alps_status.json, written by
p8/alps_extract8.py) and the lab's phase-5 development pools (train split).  Every law passes the firewall
(p8.common.firewall_keys: nothing from the frozen open list, the listed order-five laws or the ladder's units).
For each law Vampire (--mode casc) looks for a refutation of law & not (x = y); the Skolem-free unit equations of
the refutation, in proof order, are consequences of the law (each derived by a sound inference; the same proof
compiles to a Lean certificate with p8.lean_cert).  Output rows: {law, secs, lemmas, source}.
  python -m p8.provedata prove --timeout 10 --workers 6       resumable
  python -m p8.provedata stats
"""
from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import common as K
from p8 import tptp as T

OUT = K.LAB / "runs8" / "data"


def source_laws() -> list:
    bad = K.firewall_keys()
    out, seen = [], set()

    def add(src, text):
        try:
            law = parse_law(text.replace("◇", "*"))
        except Exception:
            return
        if not (isinstance(law[0], int) and not isinstance(law[1], int)):
            return
        k = K.key(law)
        if k in bad or k in seen:
            return
        seen.add(k)
        out.append((src, show_law(law)))
    for r in json.loads((K.LAB / "runs8" / "alps_status.json").read_text())["rows"]:
        if r["status"] == "TRIVIAL":
            add("alps:TRIVIAL", r["law"])
    # the pools' HARD laws are NOT used here: they are the held-out development set of the arms (p8.arm8, set "dev")
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads((K.LAB / p).read_text())["laws"]:
            if r["split"] == "train" and r["status"] == "TRIVIAL":
                add(f"{Path(p).stem}:train:{r['status']}", r["law"])
    return out


def cmd_prove(a):
    OUT.mkdir(parents=True, exist_ok=True)
    laws = source_laws()
    if a.limit:
        laws = laws[:a.limit]
    import hashlib
    ids = {t: "P" + hashlib.sha1(t.encode()).hexdigest()[:12] for _, t in laws}
    probs = {ids[t]: T.problem(parse_law(t)) for _, t in laws}
    K.log(f"provedata: {len(probs)} non-target laws (firewall applied), clean strategies {a.strategies}, timeout {a.timeout}s each")
    t0 = time.time()
    res = T.prove_many(probs, OUT / f"prove_clean_t{a.timeout}.jsonl", a.timeout, tuple(a.strategies.split(",")), a.workers, K.log)
    rows = []
    for src, t in laws:
        r = res.get(ids[t])
        if not r or r["status"] != "Theorem":
            continue
        lem = [show_law(e) for e, _, _ in T.proof_lemmas(r["proof"])]
        rows.append({"law": t, "source": src, "secs": r["first_secs"], "strategy": r["strategy"], "lemmas": lem})
    (OUT / "proof_rows.json").write_text(json.dumps(rows, indent=0))
    K.log(f"proved {len(rows)} of {len(probs)} laws trivial; rows -> runs8/data/proof_rows.json; {time.time() - t0:.0f}s wall")


def cmd_stats(a):
    rows = json.loads((OUT / "proof_rows.json").read_text())
    n = [len(r["lemmas"]) for r in rows]
    secs = sorted(r["secs"] for r in rows)
    print("rows", len(rows), "| lemmas per proof: min/median/max", min(n), sorted(n)[len(n) // 2], max(n),
          "| total lemmas", sum(n), "| proof secs median/max", secs[len(secs) // 2], secs[-1])
    by = {}
    for r in rows:
        by[r["source"]] = by.get(r["source"], 0) + 1
    print("by source:", by)
    r = rows[0]
    print("example:", r["law"], "->", r["lemmas"][:6], "...", r["lemmas"][-3:])


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["prove", "stats"])
    ap.add_argument("--timeout", type=int, default=10)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--strategies", default="D10,LRS")
    a = ap.parse_args(argv)
    K.low_priority()
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
