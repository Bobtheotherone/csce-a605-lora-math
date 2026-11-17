"""Phase 8: the automatic ledger check of certified artifacts against the frozen open sets (directive: 'every
certified artifact checked automatically against the whole open list').

Input: runs8/cone/ledger_matches.json (p8.cone9 l3): pairs (open entry, certified nontrivial law G from a non-target
law) with G >= entry by instance or by rewriting.  A match is only a proposal.  It becomes a certificate when ALPS's
construction judge (p8.saturate8, a copy of external/ALPS/judge/llm_construct.py certify) accepts E = [G] (or the
dual of G) for the entry: (A) E |- entry (Vampire casc), (B) E + two distinct elements saturates (complete strategy).

  confirm   runs the two queries for one E per matched entry (the first match), writes runs8/cone/ledger_confirmed.json
  table     counts, per set and mechanism; ids only, no law text of an open entry is printed
Credit: these artifacts were proposed by the fixed one-step generalisation grammar (CEGIS without learning) while
repairing OTHER, non-target laws.  No LoRA is involved.  No answer file is read.
  python -m p8.ledger9 confirm --t 5      python -m p8.ledger9 table
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import saturate8 as S8

OUT = cone9.OUT


def cmd_confirm(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    ms = json.loads((OUT / f"ledger_matches{a.tag}.json").read_text())["matches"]
    sets = cone9.open_sets()
    first = {}
    for m in ms:                                   # one proposal per entry: prefer an instance, then a rewrite
        key = (m["set"], m["open_id"])
        rank = 0 if m["how"].endswith("instance") else 1
        if key not in first or rank < first[key][0]:
            first[key] = (rank, m)
    items, meta = [], {}
    for (sname, oid), (_, m) in sorted(first.items()):
        G = parse_law(m["G"])
        E = [dual(G)] if m["how"].startswith("dual:") else [G]
        jid = f"{sname}|{oid}"
        items.append((jid, E, sets[sname][oid]))
        meta[jid] = m
    K.log(f"ledger confirmation: {len(items)} matched open entries, judge queries (A) and (B) at {a.t} s")
    res = S8.check_many(items, OUT / f"ledger_confirm{a.tag}.jsonl", a.t, a.workers, exclude=None, log=K.log)
    rows = []
    for jid, m in meta.items():
        r = res[jid]
        rows.append({"set": m["set"], "open_id": m["open_id"], "E": r["E"], "how": m["how"], "artifact_from": m["artifact_from"],
                     "cand": m["cand"], "proves_law": r["proves_law"], "saturates": r["saturates"], "certified": r["certified"],
                     "a_status": r["a_status"], "b_status": r["b_status"], "a_secs": r["a_secs"], "b_secs": r["b_secs"]})
    (OUT / f"ledger_confirmed{a.tag}.json").write_text(json.dumps({"written": K.now(), "timeout": a.t, "rows": rows}, indent=0))
    return cmd_table(a)


def cmd_table(a):
    rows = json.loads((OUT / f"ledger_confirmed{a.tag}.json").read_text())["rows"]
    for sname in sorted({r["set"] for r in rows}):
        part = [r for r in rows if r["set"] == sname]
        ok = [r for r in part if r["certified"]]
        by = {}
        for r in ok:
            by[r["how"]] = by.get(r["how"], 0) + 1
        print(f"{sname}: {len(part)} matched entries; judge accepts {len(ok)} (A fails {sum(1 for r in part if not r['proves_law'])}, "
              f"B fails {sum(1 for r in part if not r['saturates'])}); by mechanism {by}")
        distinct = {}
        for r in ok:
            distinct.setdefault(r["E"][0], []).append(r["open_id"])
        for E, ids in sorted(distinct.items(), key=lambda kv: -len(kv[1])):
            print(f"    E = [{E}]  settles {len(ids)}: {' '.join(ids[:14])}{' ...' if len(ids) > 14 else ''}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["confirm", "table"])
    ap.add_argument("--t", type=float, default=5.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--tag", default="", help="suffix of the match file, e.g. _d3 for the lattice artifacts")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
