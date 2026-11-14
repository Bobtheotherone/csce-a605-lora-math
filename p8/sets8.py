"""Phase 8: law sets for the proposer arms.
  python -m p8.sets8 dev        runs8/sets/dev.json   : held-out NON-TARGET development laws (phase-5 pools, train split,
                                                        status HARD, firewall applied) that have no certified mask model
                                                        (runs8/probe/triv_masks.json); never used in training rows
  python -m p8.sets8 targets    runs8/sets/targets.json: targets of the frozen open list without a checker-accepted
                                                        clause program in the symbolic sweep (runs8/sweep/clause.jsonl)
"""
from __future__ import annotations

import json
import sys

from p8 import common as K

SETS = K.LAB / "runs8" / "sets"


def main():
    SETS.mkdir(parents=True, exist_ok=True)
    which = sys.argv[1]
    if which == "dev":
        laws = [t for _, t in K.dev_laws("train", ("HARD",))]
        ids = {t: f"L{i:04d}" for i, t in enumerate(laws)}
        masks = json.loads((K.LAB / "runs8" / "probe" / "triv_masks.json").read_text())
        out = {ids[t]: t for t in laws if not masks.get(t)}
        note = "non-target development laws without a certified mask model"
    else:
        from p8 import sweep8
        sw = sweep8.load()
        ol = K.open_list()
        out = {e["id"]: e["law"] for e in ol["entries"] if e["target"] and e["id"] in sw and not sw[e["id"]]["accepted"]}
        note = (f"targets of the frozen open list (sha256 {K.OPEN_LIST_SHA}) swept by p8.sweep8 without a checker-accepted "
                f"clause program; swept {len(sw)} of {sum(1 for e in ol['entries'] if e['target'])} targets")
    (SETS / f"{which}.json").write_text(json.dumps({"written": K.now(), "note": note, "laws": out}, indent=0))
    print(which, len(out), "laws;", note)


if __name__ == "__main__":
    main()
