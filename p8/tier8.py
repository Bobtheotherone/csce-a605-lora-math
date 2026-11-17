"""Phase 8: plain-prover tiers on a law set (the CONTROL 'prover alone': no proposer, no model, no learning).

  python -m p8.tier8 run --set open_all --tag a5 --timeout 5 --strategies D10,LRS --workers 6
  python -m p8.tier8 table --set open_all
Every law of runs8/sets/<set>.json that no earlier tier of the same set proved gets one Vampire run per strategy with
the conjecture x = y (p8.tptp.problem).  Results: runs8/tiers/<set>__<tag>.jsonl (resumable), settings in
<set>__<tag>.prov.json.  A law proved here is settled by SYMBOLIC search (control credit, INVARIANTS A7); the arms
use these files to know what the prover alone reaches at which budget.
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import parse_law
from p8 import common as K
from p8 import tptp as T

OUT = K.LAB / "runs8" / "tiers"
SETS = K.LAB / "runs8" / "sets"
PROVED = ("Theorem", "Unsatisfiable", "ContradictoryAxioms")


def load_set(name: str) -> dict:
    return json.loads((SETS / f"{name}.json").read_text())["laws"]


def records(set_name: str):
    for f in sorted(OUT.glob(f"{set_name}__*.jsonl")):
        tag = f.stem.split("__")[1]
        for line in f.read_text(encoding="utf-8").splitlines():
            if line.strip():
                try:
                    yield tag, json.loads(line)
                except ValueError:
                    continue


def proved_ids(set_name: str) -> dict:
    """{law id: (tier tag, strategy, seconds)}: the first proof of each law over all tier files of the set."""
    out = {}
    for tag, r in records(set_name):
        if r.get("status") in PROVED:
            i, st = r["id"].split("|")
            out.setdefault(i, (tag, st, r.get("secs")))
    return out


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    laws = load_set(a.set)
    done = proved_ids(a.set)
    todo = {i: t for i, t in laws.items() if i not in done}
    if a.limit:
        todo = dict(list(todo.items())[:a.limit])
    sts = a.strategies.split(",")
    if a.prover == "twee":
        from p8 import prov8
        sts = ["TWEE"]
        jobs = [prov8.twee_job(f"{i}|TWEE", parse_law(t), timeout=a.timeout) for i, t in todo.items()]
        spec = {"TWEE": "twee 2.6.1 --tstp --no-colour"}
    elif a.prover == "prover9":
        from p8 import prov8
        sts = ["P9"]
        jobs = [prov8.p9_job(f"{i}|P9", parse_law(t), timeout=a.timeout) for i, t in todo.items()]
        spec = {"P9": "prover9 2009-11A, auto mode, no hints"}
    else:
        jobs = [{"id": f"{i}|{st}", "tptp": T.problem(parse_law(t)), "args": T.CLEAN[st], "timeout": a.timeout}
                for i, t in todo.items() for st in sts]
        spec = {s: T.CLEAN[s] for s in sts}
    (OUT / f"{a.set}__{a.tag}.prov.json").write_text(json.dumps(
        {"arm": "prover alone (control)", "set": a.set, "set_sha256": K.sha_file(SETS / f"{a.set}.json"), "tag": a.tag,
         "timeout": a.timeout, "strategies": spec, "laws": len(todo),
         "already_proved_in_earlier_tiers": len(done), "started": K.now()}, indent=1))
    K.log(f"tier {a.tag} on {a.set}: {len(todo)} laws, {len(jobs)} runs of {a.timeout}s ({len(done)} proved earlier)")
    res = T.run_batch(jobs, OUT / f"{a.set}__{a.tag}.jsonl", a.workers, K.log)
    n = len({j.split("|")[0] for j, r in res.items() if r.get("status") in PROVED})
    K.log(f"tier {a.tag} on {a.set}: {n} of {len(todo)} proved")
    return 0


def cmd_table(a):
    laws = load_set(a.set)
    by_tag = {}
    for tag, r in records(a.set):
        d = by_tag.setdefault(tag, {"runs": 0, "proved": set(), "secs": 0.0})
        d["runs"] += 1
        d["secs"] += r.get("secs", 0.0)
        if r.get("status") in PROVED:
            d["proved"].add(r["id"].split("|")[0])
    print(f"set {a.set}: {len(laws)} laws; proved by the prover alone: {len(proved_ids(a.set))}")
    for tag, d in by_tag.items():
        print(f"  tier {tag}: runs {d['runs']}, laws proved {len(d['proved'])}, prover seconds {d['secs']:.0f}")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--set", required=True)
    ap.add_argument("--tag", default="a5")
    ap.add_argument("--timeout", type=float, default=5)
    ap.add_argument("--strategies", default="D10,LRS")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--prover", default="vampire", choices=["vampire", "twee", "prover9"])
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
