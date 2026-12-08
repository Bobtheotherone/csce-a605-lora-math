"""p8/fincollapse_l3.py -- role A1 (swarm 2026-11-20): the serendipity channel for the FINITE side (INVARIANTS A6).

Fact used: if every finite model of L is trivial and L is a substitution instance of a law T (L = T sigma), then
every finite model of T satisfies L, hence is trivial.  By duality, if L is an instance of dual(T) then dual(L) (whose
proof is the mirror image of L's proof) is an instance of T.
Every checker-accepted finite-collapse proof on record (runs8/swarm/A1/dev_*.jsonl and tgt_*.jsonl) is matched
against EVERY entry of the frozen open list (research/hunt_open_list.json, H and E entries) and every ALPS-OPEN class
(runs8/sets/open_all.json, O ids).  This is a mechanical check; nothing is proposed for an entry.
    python -m p8.fincollapse_l3            -> runs8/swarm/A1/l3_fincollapse.json
"""
from __future__ import annotations

import json
import time
from pathlib import Path

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import common as K
from p8 import fincollapse_prover as P

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A1"


def proved_laws() -> list:
    """[(row id, source file, canonical law text, proof file)] for every checker-accepted collapse row"""
    out = []
    for p in sorted(OUT.glob("dev_*.jsonl")) + sorted(OUT.glob("tgt_*.jsonl")):
        for x in p.read_text(encoding="utf-8").splitlines():
            if not x.strip():
                continue
            r = json.loads(x)
            if r["status"] == "collapse" and r.get("checked"):
                out.append((r["id"], p.name, r["law"], r.get("proof_file")))
    return out


def entries() -> list:
    """[(entry id, law text)] frozen open list + ALPS-OPEN classes"""
    ol = K.open_list()
    out = [(e["id"], e["law"]) for e in ol["entries"]]
    oa = json.loads((LAB / "runs8" / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"]
    out += [(k, v.replace("◇", "*")) for k, v in oa.items()]
    return out


def instance_of(general, special):
    """substitution s with general.s == special (as laws x = t; x must map to x), or None"""
    s: dict = {}
    if not P.match(general[0], special[0], s):
        return None
    if not P.match(general[1], special[1], s):
        return None
    return s


def scan() -> dict:
    proved = proved_laws()
    ents = entries()
    pl = []
    seen = set()
    for rid, src, text, pf in proved:
        if text in seen:
            continue
        seen.add(text)
        L = parse_law(text)
        pl.append((rid, src, text, pf, L, P.size(L[1])))
    hits = []
    for eid, etext in ents:
        T = parse_law(etext)
        for orient, TT in (("law", T), ("dual", dual(T))):
            st = P.size(TT[1])
            for rid, src, text, pf, L, sl in pl:
                if sl < st:
                    continue
                s = instance_of(TT, L)
                if s is not None:
                    hits.append({"entry": eid, "entry_law": show_law(T), "orientation": orient, "via_row": rid,
                                 "via_file": src, "via_law": text, "via_proof": pf,
                                 "subst": {P.show(k): P.show(v) for k, v in sorted(s.items())},
                                 "same_class": L == TT})
    res = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "proved_laws": len(pl), "entries": len(ents),
           "hits": hits, "entries_hit": sorted({h["entry"] for h in hits})}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "l3_fincollapse.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    return res


if __name__ == "__main__":
    r = scan()
    print("proved laws", r["proved_laws"], "entries", r["entries"], "hits", len(r["hits"]),
          "entries hit", len(r["entries_hit"]))
    for h in r["hits"]:
        print(" ", h["entry"], h["orientation"], "via", h["via_row"], h["via_file"], "same class" if h["same_class"] else "")
