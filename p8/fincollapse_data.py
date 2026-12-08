"""Role A1 (swarm 2026-11-20): data sets for the finite-collapse engine (p8/fincollapse.py).

Development material only (INVARIANTS A1):
  austin10     the ten public Austin laws of the ETP's Table 20.1 (protected.phase5.record5.KNOWN_AUSTIN_10): every
               finite model is trivial (public), and they have nontrivial infinite models, so the engine should
               prove finite collapse for them but they are NOT trivial (a proof of plain triviality would be a bug);
  trivial      ALPS rows labelled TRIVIAL whose duality class is off the frozen open list and outside the firewall:
               sanity checks (the engine should prove them, with or without the finite rule);
  hasfin       ALPS rows labelled HAS_FINITE_MODEL, same filter: NEGATIVE CONTROLS.  These laws have a nontrivial
               finite model, so a finite-collapse proof for one of them is a soundness bug (stop and fix);
  nofin_off    ALPS rows labelled NO_FINITE_MODEL whose class is off the open list and outside the firewall (if any);
  dev          p8.common.dev_laws() (phase-5 development pools, firewall applied; no ground truth on the finite side).
Never used here: open-list entries, ALPS AUSTIN_PROVEN laws, ALPS OPEN laws, the listed order-five laws other than
the ten public Austin laws (p8.common.firewall_keys()).

Held-out rule of the swarm: a law is held out iff sha256(str(class_key(parse_law(law))))[0] is one of '0123'.
Tuning uses only laws that are not held out; reported development numbers are split by this rule.

Target sets (run only with frozen settings, never for development):
  open11       the ALPS-OPEN laws with an accepted clause model: accepted rows of runs8/clause/open_probe.jsonl plus
               O1593 (runs8/clause/r10_s0_vet.jsonl);
  hsample      a fixed sample of 100 H entries with an accepted clause program (runs8/sweep/clause.jsonl accepted rows
               plus accepted rows of runs8/sweep/budget_probe.jsonl), drawn by sha256 order of the id (no law text is
               looked at to choose them).
"""
from __future__ import annotations

import hashlib
import json
import random
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, parse_law

LAB = Path(__file__).resolve().parents[1]


def ckey(law_text: str) -> str:
    return str(class_key(parse_law(law_text)))


def held_out(law_text: str) -> bool:
    return hashlib.sha256(ckey(law_text).encode()).hexdigest()[0] in "0123"


def norm_text(law_text: str) -> str:
    return law_text.replace("◇", "*").replace("⋄", "*")


def _alps_rows():
    return json.loads((LAB / "runs8" / "alps_status.json").read_text())["rows"]


def _firewall_and_targets() -> set:
    from p8 import common as K
    bad = set(K.firewall_keys())
    # every ALPS row that is OPEN or AUSTIN_PROVEN is excluded from development as well (targets / known answers)
    for r in _alps_rows():
        if r["status"] in ("OPEN", "AUSTIN_PROVEN", "SATISFIABLE_ONLY"):
            bad.add(ckey(r["law"]))
    return bad


def alps_dev(status: str, n: int | None = None, seed: int = 0) -> list:
    """[(name, law_text)] ALPS rows with the given label, one per duality class, outside the excluded classes."""
    bad = _firewall_and_targets()
    out, seen = [], set()
    for i, r in enumerate(_alps_rows()):
        if r["status"] != status:
            continue
        k = ckey(r["law"])
        if k in bad or k in seen:
            continue
        seen.add(k)
        out.append((f"alps{i:05d}", norm_text(r["law"])))
    if n is not None and n < len(out):
        rng = random.Random(seed)
        out = sorted(rng.sample(out, n))
    return out


def austin10() -> list:
    return [(f"E{k}", v) for k, v in sorted(record5.KNOWN_AUSTIN_10.items())]


def dev_pool(n: int | None = None, seed: int = 0) -> list:
    from p8 import common as K
    rows = [(f"{p}:{i:05d}", t) for i, (p, t) in enumerate(K.dev_laws())]
    if n is not None and n < len(rows):
        rows = sorted(random.Random(seed).sample(rows, n))
    return rows


# ---------------------------------------------------------------- targets (frozen runs only)
def open11() -> list:
    out = []
    for x in (LAB / "runs8" / "clause" / "open_probe.jsonl").read_text().splitlines():
        if not x.strip():
            continue
        r = json.loads(x)
        if r.get("accepted") is True:
            out.append((r["id"].split(":")[-1], r["law"], r.get("program", ""), r.get("orientation", "law")))
    for x in (LAB / "runs8" / "clause" / "r10_s0_vet.jsonl").read_text().splitlines():
        if not x.strip():
            continue
        r = json.loads(x)
        if r["id"].endswith("O1593"):
            out.append(("O1593", r["law"], r["program"], "law"))
    return out


def hcandidates() -> list:
    out, seen = [], set()
    for x in (LAB / "runs8" / "sweep" / "clause.jsonl").read_text().splitlines():
        if not x.strip():
            continue
        r = json.loads(x)
        if r.get("accepted") is True and r["id"].startswith("H") and r["id"] not in seen:
            seen.add(r["id"])
            out.append((r["id"], r["law"], r.get("program", ""), r.get("orientation", "law")))
    p = LAB / "runs8" / "sweep" / "budget_probe.jsonl"
    if p.exists():
        for x in p.read_text().splitlines():
            if not x.strip():
                continue
            r = json.loads(x)
            rid = r["id"].split(":")[-1]
            if r.get("accepted") is True and rid.startswith("H") and rid not in seen and "law" in r:
                seen.add(rid)
                out.append((rid, r["law"], r.get("program", ""), r.get("orientation", "law")))
    return out


def table203() -> list:
    """the 24 laws of the ETP blueprint's Table 20.3 (finite side unknown in every record found; record5 snapshot):
    for a LATER frozen run (not run by role A1 in the session of 2026-11-20: the target CPU cap was spent on the
    assigned sets)"""
    return [(f"E{k}", v, "", "law") for k, v in sorted(record5.UNKNOWN_FINITE_24.items())]


def hsample(n: int = 100) -> list:
    """the first n H candidates in sha256 order of the id string (fixed before any run; no law text is used)"""
    c = hcandidates()
    c.sort(key=lambda r: hashlib.sha256(("A1-hsample:" + r[0]).encode()).hexdigest())
    return c[:n]


if __name__ == "__main__":
    import sys
    from collections import Counter
    what = sys.argv[1] if len(sys.argv) > 1 else "counts"
    if what == "counts":
        for st in ("TRIVIAL", "HAS_FINITE_MODEL", "NO_FINITE_MODEL"):
            rows = alps_dev(st)
            print(st, len(rows), "classes off the excluded set; held out:", sum(held_out(t) for _, t in rows))
        print("austin10", len(austin10()), "held out:", sum(held_out(t) for _, t in austin10()))
        d = dev_pool()
        print("dev pool", len(d), "held out:", sum(held_out(t) for _, t in d))
        print("open11", len(open11()), "hcandidates", len(hcandidates()))
