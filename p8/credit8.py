"""Phase 8, night run: credit for laws that an arm proved (INVARIANTS A7; research/PHASE8_NIGHT_PROTOCOL.md 5b).

  python -m p8.credit8 make --runs L1h_hard_c00_s0,L1h_hard_c01_s0 --name x1
        runs8/sets/x1.json: the laws those runs proved (Prover9 proof stored), with their ids; x1_info.json: per law
        the run, the Prover9 seconds, the number of hints and whether the Vampire chain is complete.
  python -m p8.credit8 table --name x1
        per law: which control runs on the set x1 proved it (arm runs named *_x1_s<seed>, tier files of the set x1).
        A law is LoRA-made only if NO control proved it (and the certificate, judge and record checks pass).
The control runs themselves are ordinary `p8.arm8b run --set x1 ...` and `p8.tier8 run --set x1 ...` calls with the
settings of the protocol.  This module prints ids, numbers and labels only.
"""
from __future__ import annotations

import argparse
import json
import sys

from p8 import common as K
from p8 import tier8

ARMS = K.LAB / "runs8" / "arms"
SETS = K.LAB / "runs8" / "sets"


def cmd_make(a):
    laws, info = {}, {}
    for run in a.runs.split(","):
        st = json.loads((ARMS / run / "states.json").read_text())
        for i, s in st.items():
            if s.get("p9_proof") or s["solved"]:
                laws[i] = s["law"]
                info[i] = {"run": run, "p9_secs": s.get("p9_secs"), "hints": s.get("p9_hints"), "charged_secs": s["secs"],
                           "vampire_chain": bool(s["solved"]), "cuts": len(s["cuts"]),
                           "rounds": max((h["round"] for h in s.get("history", [])), default=-1) + 1}
    (SETS / f"{a.name}.json").write_text(json.dumps({"written": K.now(), "note": f"laws proved by {a.runs} (credit set)",
                                                     "laws": laws}, indent=0))
    (SETS / f"{a.name}_info.json").write_text(json.dumps(info, indent=1))
    print(f"{a.name}: {len(laws)} laws; Vampire chain complete for {sum(v['vampire_chain'] for v in info.values())}")
    for i, v in info.items():
        print(f"  {i}: {v}")
    return 0


def cmd_table(a):
    laws = json.loads((SETS / f"{a.name}.json").read_text())["laws"]
    info = json.loads((SETS / f"{a.name}_info.json").read_text())
    ctl = {}
    for d in sorted(ARMS.glob(f"*_{a.name}_s*")):
        sf = d / "states.json"
        if not sf.exists():
            continue
        st = json.loads(sf.read_text())
        rounds = max((h["round"] for s in st.values() for h in s.get("history", [])), default=-1) + 1
        ctl[f"{d.name} ({rounds} rounds)"] = {i for i, s in st.items() if s.get("p9_proof") or s["solved"]}
    by_tier = {}
    for tag, r in tier8.records(a.name):
        if r.get("status") in tier8.PROVED:
            by_tier.setdefault(f"tier {tag}", set()).add(r["id"].split("|")[0])
    ctl.update(by_tier)
    print(f"credit set {a.name}: {len(laws)} laws; control runs found: {len(ctl)}")
    for name, got in ctl.items():
        print(f"  {name}: proved {len(got)} of {len(laws)}")
    print("per law (control runs that proved it):")
    for i in laws:
        hit = [n for n, got in ctl.items() if i in got]
        print(f"  {i}  from {info[i]['run']}  p9 {info[i]['p9_secs']}s  chain {'yes' if info[i]['vampire_chain'] else 'NO'}  "
              f"controls: {hit if hit else 'NONE'}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["make", "table"])
    ap.add_argument("--runs", default="")
    ap.add_argument("--name", required=True)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
