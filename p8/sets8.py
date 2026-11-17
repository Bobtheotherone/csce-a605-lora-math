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
    elif which in ("hard", "open"):
        return chunked(which, int(sys.argv[2]) if len(sys.argv) > 2 else 500)
    elif which == "known":
        return known_hard()
    else:
        from p8 import sweep8
        sw = sweep8.load()
        ol = K.open_list()
        out = {e["id"]: e["law"] for e in ol["entries"] if e["target"] and e["id"] in sw and not sw[e["id"]]["accepted"]}
        note = (f"targets of the frozen open list (sha256 {K.OPEN_LIST_SHA}) swept by p8.sweep8 without a checker-accepted "
                f"clause program; swept {len(sw)} of {sum(1 for e in ol['entries'] if e['target'])} targets")
    (SETS / f"{which}.json").write_text(json.dumps({"written": K.now(), "note": note, "laws": out}, indent=0))
    print(which, len(out), "laws;", note)


def known_hard() -> None:
    """runs8/sets/known.json: NON-TARGET laws that are resolved in the public record but were hard for quick provers.
    R...: laws of the ALPS evaluation pool (status NO_FINITE_MODEL) that are NOT entries of the frozen open list, i.e. the
          rows that carry ALPS's baseline resolution (its README: 114 rows, 110 trivial and 4 with a model).  Which rows
          they are follows from a key comparison with the frozen list; the resolution itself is never read (A4), so a
          row may be one of the 4 laws with a model.
    T...: laws ALPS lists as TRIVIAL that p8.provedata could not prove with the clean strategies at 5 s (so they are
          not in the training material).
    One per duality class, outside the firewall classes, the development pool and the training material."""
    from protected.phase5.terms5 import parse_law
    from p8 import steps8
    rows = json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    fw = K.firewall_keys()
    train = {K.key(parse_law(r["law"])) for r in json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())}
    bad = fw | steps8.pool_keys() | train
    out, seen = {}, set()
    for pre, status in (("R", "NO_FINITE_MODEL"), ("T", "TRIVIAL")):
        n = 0
        for r in rows:
            if r["status"] != status:
                continue
            k = K.key(parse_law(r["law"]))
            if k in bad or k in seen:
                continue
            seen.add(k)
            out[f"{pre}{n:03d}"] = r["law"]
            n += 1
    note = ("non-target laws resolved in the public record but hard for quick provers: R = ALPS evaluation-pool rows "
            "outside the frozen open list (baseline-resolved; resolution not read), T = ALPS TRIVIAL rows that the clean "
            "strategies did not prove at 5 s")
    (SETS / "known.json").write_text(json.dumps({"written": K.now(), "note": note, "laws": out}, indent=0))
    print("known", len(out), "laws:", sum(i[0] == "R" for i in out), "R,", sum(i[0] == "T" for i in out), "T;", note)


def _order(i: str) -> str:
    """a fixed pseudo-random order of the ids (so that every chunk is a random sample of its pool)."""
    import hashlib
    return hashlib.sha256(("p8night|" + i).encode()).hexdigest()


def chunked(which: str, size: int) -> None:
    """Night run of 2026-11-16: the collapse channel's law pools, written as chunk files <which>_c<nn>.json.
    hard: targets of the frozen open list from the ALPS hard tier (ids H...) that have no checker-accepted clause
          program in the symbolic sweep at this moment (a law with one has an infinite model and cannot collapse).
    open: laws that the ALPS release lists with status OPEN (unclassified by its screening; not benchmark entries and
          not in the frozen list), outside every firewall class, outside the development pool and outside the classes
          of the training material; ids O0000... in file order.  Law texts and status labels only (INVARIANTS A4)."""
    from protected.phase5.terms5 import parse_law
    if which == "hard":
        from p8 import sweep8
        sw = sweep8.load()
        ol = K.open_list()
        pool = {e["id"]: e["law"] for e in ol["entries"]
                if e["target"] and e["id"].startswith("H") and not (e["id"] in sw and sw[e["id"]]["accepted"])}
        note = (f"ALPS hard-tier targets of the frozen open list (sha256 {K.OPEN_LIST_SHA}) without a checker-accepted "
                f"clause program in the sweep ({len(sw)} swept, {sum(r['accepted'] for r in sw.values())} accepted)")
    else:
        from p8 import steps8
        rows = json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
        bad = K.firewall_keys() | steps8.pool_keys()
        bad |= {K.key(parse_law(r["law"])) for r in json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())}
        pool, seen = {}, set()
        for r in rows:
            if r["status"] != "OPEN":
                continue
            k = K.key(parse_law(r["law"]))
            if k in bad or k in seen:
                continue
            seen.add(k)
            pool[f"O{len(pool):04d}"] = r["law"]
        note = ("laws with status OPEN in the ALPS release (unclassified by its screening), one per duality class, outside "
                "the firewall classes, the development pool and the training material")
    ids = sorted(pool, key=_order)
    n = 0
    for c in range(0, len(ids), size):
        part = {i: pool[i] for i in ids[c:c + size]}
        (SETS / f"{which}_c{c // size:02d}.json").write_text(json.dumps({"written": K.now(), "note": note, "laws": part}, indent=0))
        n += 1
    (SETS / f"{which}_all.json").write_text(json.dumps({"written": K.now(), "note": note, "laws": {i: pool[i] for i in ids}}, indent=0))
    print(which, len(pool), "laws in", n, "chunks of", size, ";", note)


if __name__ == "__main__":
    main()
