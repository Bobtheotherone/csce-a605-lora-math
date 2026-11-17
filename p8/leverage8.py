"""Phase 8: how much do lemma cuts speed up the prover on the SLOWEST proofs of the training corpus?  (CPU only.)

Non-target laws only: the rows of runs8/data/proof_rows.json whose fastest stored clean proof took at least --min-secs.
For each law the candidates are lemmas of its own stored proof (an ORACLE: a development device that measures the
leverage of true lemmas; it is never an arm).  Configurations:
  base      no candidates: x = y alone (what the prover does without help at leg time b)
  all       every lemma of the stored proof
  p30       a random 30 % of the lemmas (seeded)
  mid       the single middle lemma
  last3     the last three lemmas before x = y
Engines: p8.arm8b.legs_multi_c and legs_single_c.  Output: runs8/night/leverage/<tag>.json and a table.
  python -m p8.leverage8 run --min-secs 1.0 --b 0.5 --workers 2
"""
from __future__ import annotations

import argparse
import json
import random
import sys

from protected.phase5.terms5 import parse_law
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K

OUT = K.LAB / "runs8" / "night" / "leverage"


def slow_rows(min_secs: float) -> list:
    rows = json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())
    bad = K.firewall_keys()
    out = [r for r in rows if r["secs"] >= min_secs and K.key(parse_law(r["law"])) not in bad]
    return sorted(out, key=lambda r: -r["secs"])


def cands_of(r, cfg: str, rng) -> list:
    lem = [w for w in r["lemmas"] if w != "x = y"]
    if cfg == "base" or not lem:
        return []
    if cfg == "all":
        pick = lem
    elif cfg == "p30":
        pick = [w for w in lem if rng.random() < 0.3] or [rng.choice(lem)]
    elif cfg == "mid":
        pick = [lem[len(lem) // 2]]
    elif cfg == "last3":
        pick = lem[-3:]
    else:
        raise ValueError(cfg)
    return [e for e in map(CH.norm_eq, pick) if e is not None]


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    rows = slow_rows(a.min_secs)[:a.limit or None]
    K.log(f"{len(rows)} non-target laws with a stored proof of at least {a.min_secs}s")
    res = {"min_secs": a.min_secs, "b": a.b, "laws": len(rows), "stored_secs": [r["secs"] for r in rows],
           "lemmas": [len(r["lemmas"]) for r in rows], "configs": {}}
    for engine in a.engines.split(","):
        fn = {"multi_c": A.legs_multi_c, "single_c": A.legs_single_c, "hints9": A.legs_hints9}[engine]
        for cfg in a.configs.split(","):
            if cfg == "base" and engine == "single_c":
                continue
            rng = random.Random(f"lev|{cfg}")
            states = {f"S{j:03d}": CH.new_state(r["law"]) for j, r in enumerate(rows)}
            cands = {f"S{j:03d}": cands_of(r, cfg, rng) for j, r in enumerate(rows)}
            tag = f"{engine}_{cfg}_b{a.b}"
            if cfg == "base" and engine == "multi_c":            # x = y alone: one collapse problem per law
                from p8 import tptp as T
                pr = T.prove_many({i: T.problem(parse_law(s["law"])) for i, s in states.items()},
                                  OUT / f"{tag}.jsonl", a.b, ("D10", "LRS"), a.workers, K.log)
                solved = [i for i, r in pr.items() if r.get("status") == "Theorem"]
                secs = {i: pr[i].get("secs", 0.0) for i in pr}
                for i in solved:
                    states[i]["solved"] = True
            else:
                fn(states, cands, a.b, OUT / "legs", tag, a.workers, max_rounds=a.sub_legs, budget=1e9)
                solved = [i for i, s in states.items() if s["solved"]]
                secs = {i: s["secs"] for i, s in states.items()}
            p9 = [i for i, s in states.items() if s.get("p9_proof")]
            res["configs"][tag] = {"solved": len(solved), "solved_ids": solved, "proved_by_prover9": p9,
                                   "prover_secs_total": round(sum(secs.values()), 1),
                                   "cuts": {i: len(s["cuts"]) for i, s in states.items()},
                                   "offered": {i: len(c) for i, c in cands.items()}}
            K.log(f"{tag}: solved (Vampire chain) {len(solved)} of {len(rows)}, proved by Prover9 {len(p9)}, "
                  f"prover s {sum(secs.values()):.1f}")
            (OUT / f"{a.tag}.json").write_text(json.dumps(res, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run"])
    ap.add_argument("--min-secs", dest="min_secs", type=float, default=1.0)
    ap.add_argument("--b", type=float, default=0.5)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--sub-legs", dest="sub_legs", type=int, default=8)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--engines", default="multi_c,single_c")
    ap.add_argument("--configs", default="base,all,p30,mid,last3")
    ap.add_argument("--tag", default="lev")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
