"""p8/fincollapse_run2.py -- role A1 (swarm 2026-11-20), driver for target runs after the restart of 15:45.

Uses the frozen engine of p8/fincollapse.py UNCHANGED (same modules, same FROZEN settings, same tag v3p) on a new,
deterministic target list, and keeps ONE CPU ledger for the session cap of 1,500 CPU-s:
  search rows of every runs8/swarm/A1/tgt_*.jsonl (cpu_s)  +  Lean compiles of target certificates
  (runs8/swarm/A1/cpu_ledger_extra.jsonl rows whose label starts with 'lean_tgt' or 'l3_tgt', cpu_s_tree).
Sets:
  hrest   the H candidates AFTER the first 100 of the A1 hsample order (sha256 of "A1-hsample:<id>"), i.e.
          fincollapse_data.hsample(10**6)[100:]; frozen hsample settings (max_size 26, 5 CPU-s, no dual).  No law
          text is used to choose or order them.
CLI (from lab/):  python -m p8.fincollapse_run2 hrest --budget 300
"""
from __future__ import annotations

import argparse
import json

from p8 import fincollapse as F
from p8 import fincollapse_data as D
from p8 import fincollapse_prover as P

CAP = F.TARGET_BUDGET_S


def spent_all() -> dict:
    search = 0.0
    for p in F.OUT.glob("tgt_*.jsonl"):
        for x in p.read_text(encoding="utf-8").splitlines():
            if x.strip():
                search += json.loads(x).get("cpu_s", 0.0)
    lean = 0.0
    led = F.OUT / "cpu_ledger_extra.jsonl"
    if led.exists():
        for x in led.read_text(encoding="utf-8").splitlines():
            if x.strip():
                r = json.loads(x)
                if r["label"].startswith(("lean_tgt", "l3_tgt")):
                    lean += r.get("cpu_s_tree", 0.0)
    return {"search": round(search, 1), "lean": round(lean, 1), "total": round(search + lean, 1)}


def run_hrest(budget: float):
    rows = D.hsample(10 ** 6)[100:]
    which = "hrest"
    cfg = [dict(c) for c in F.FROZEN["cfg"]["hsample"]]
    tag = F.FROZEN["tag"]
    out = F.OUT / f"tgt_{which}_{tag}.jsonl"
    prov = F.OUT / f"tgt_{which}_{tag}.provenance.json"
    if not prov.exists():
        prov.write_text(json.dumps({
            "written": F.now(), "role": "A1", "set": which, "tag": tag, "cfg": cfg, "try_dual": False,
            "defaults": P.DEFAULT, "code_sha256": F.code_hashes(),
            "inputs": [{"id": r[0], "law": r[1]} for r in rows],
            "note": ("frozen engine and hsample settings of 2026-11-20 14:13 (unchanged code); list = the H candidates "
                     "after the first 100 in the A1 hsample sha256 order; symbolic engine, no model or adapter")},
            indent=1), encoding="utf-8")
    s = spent_all()
    left = CAP - s["total"]
    own = 0.0
    if out.exists():
        own = sum(json.loads(x).get("cpu_s", 0.0) for x in out.read_text(encoding="utf-8").splitlines() if x.strip())
    allow = min(left, budget)
    print(F.now(), which, "ledger", s, "left under the cap", round(left, 1), "this command", round(allow, 1), flush=True)
    if allow <= 0:
        return
    per_law = sum(c["time"] for c in cfg) + 5.0
    F.run_set(which, [(r[0], r[1]) for r in rows], out, cfg, False, F.OUT / "proofs" / f"tgt_{which}_{tag}",
              own + allow - per_law, {"tag": tag, "frozen": True})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--budget", type=float, default=300.0)
    a = ap.parse_args()
    if a.cmd == "hrest":
        run_hrest(a.budget)
    elif a.cmd == "ledger":
        print(json.dumps(spent_all()))
    else:
        raise SystemExit("unknown command")


if __name__ == "__main__":
    main()
