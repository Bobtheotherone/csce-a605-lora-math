"""p8/fincollapse_rows.py -- role A1 (swarm 2026-11-20): certified training rows from finite-collapse proofs.

INVARIANTS A3: training targets must be certified.  A row is written only for a DEVELOPMENT law whose proof was
accepted by the independent checker AND whose Lean certificate compiled (lean_*.jsonl, lean_ok true).  Target
files (tgt_*) are never read here.  Each row: the law, the held-out flag of the swarm rule, the lemmas of the
proof in order (every proved equation except the law itself, as 'lhs = rhs' with variables x y z w u v ...), the
FININV steps (parent lemma index, the subterm f, the conclusion) and the Lean file with its sha256.
A lemma proposer (LoRA) can be trained on the rows that are not held out and evaluated on the held-out ones, with
p8.fincollapse_prover.prove(..., hints=...) as the verifier: hints are used only after the engine proves them.
    python -m p8.fincollapse_rows        -> runs8/swarm/A1/rows_fincollapse.jsonl
"""
from __future__ import annotations

import json
from pathlib import Path

from p8 import fincollapse_check as CHK

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A1"
NAMES = "xyzwuvpqrstabcdefghijklmno"


def pretty(text: str, ren: dict) -> str:
    t = CHK.parse_term(text)

    def go(u, top=False):
        if isinstance(u, str):
            if u not in ren:
                ren[u] = NAMES[len(ren)] if len(ren) < len(NAMES) else f"v{len(ren)}"
            return ren[u]
        s = f"{go(u[1])}*{go(u[2])}"
        return s if top else f"({s})"
    return go(t, True)


def eq_text(lhs: str, rhs: str) -> str:
    ren: dict = {}
    a = pretty(lhs, ren)
    return f"{a} = {pretty(rhs, ren)}"


def build() -> int:
    lean_ok = {}
    for p in OUT.glob("lean_dev_*.jsonl"):
        for x in p.read_text(encoding="utf-8").splitlines():
            if x.strip():
                r = json.loads(x)
                if r.get("lean_ok"):
                    lean_ok[(p.name.replace("lean_", "").replace(".jsonl", ""), r["id"])] = (r["lean_file"], r["lean_sha256"])
    n = 0
    seen = set()
    with (OUT / "rows_fincollapse.jsonl").open("w", encoding="utf-8") as fh:
        for p in sorted(OUT.glob("dev_*.jsonl")):
            stem = p.stem
            for x in p.read_text(encoding="utf-8").splitlines():
                if not x.strip():
                    continue
                r = json.loads(x)
                key = (stem, r["id"])
                if key not in lean_ok or r["law"] in seen:
                    continue
                seen.add(r["law"])
                pr = json.loads((LAB / r["proof_file"]).read_text(encoding="utf-8"))["proof"]
                idx = {}
                lemmas, fin = [], []
                for e in pr["eqs"]:
                    if e["just"]["rule"] == "ax":
                        continue
                    idx[e["id"]] = len(lemmas)
                    lemmas.append(eq_text(e["lhs"], e["rhs"]))
                    if e["just"]["rule"] == "fininv":
                        fin.append({"lemma": len(lemmas) - 1, "parent": idx.get(e["just"]["parent"], -1),
                                    "f": e["just"]["f"]})
                fh.write(json.dumps({"id": r["id"], "source": stem, "law": r["law"], "held_out": r["held_out"],
                                     "lemmas": lemmas, "fininv": fin, "final": lemmas[-1] if lemmas else None,
                                     "lean_file": lean_ok[key][0], "lean_sha256": lean_ok[key][1]}) + "\n")
                n += 1
    return n


if __name__ == "__main__":
    print("rows", build())
