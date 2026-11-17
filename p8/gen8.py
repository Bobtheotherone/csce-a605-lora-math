"""Phase 8, obstruction channel, proof side (research/LORA_BREAKTHROUGH_BRIEF.md section 2; spec 4.2).

Target question for a law L: x = T: does L have a model with two elements?  ALPS's construction judge
(p8.saturate8, a copy of external/ALPS/judge/llm_construct.py certify) accepts a set of equations E when Vampire proves
L from E and saturates E together with "two elements differ".  For a law without nontrivial finite models that settles
L as Austin.

  attempt 0    E = [L]: the law alone.  If its saturation does not end, the saturation state (the shortest active
               equations) is the OBSTRUCTION of the attempt.
  repairs      a hypothesis G with G |- L.  The grammar used here is the set of generalisations of L
               (p8.saturate8.generalisations: a proper subterm, or one variable occurrence, replaced by a fresh variable);
               E = [G].  A repair is CERTIFIED when the judge accepts E = [G] for L.  A candidate that collapses
               (E |- x = y) or does not saturate is a failed repair; it is a second obstruction for the next proposal.
               A certified G is itself a law with a model of two elements: a by-product that is checked against every
               open entry (an open law that is an instance of G is settled by the same certificate).
  mine         non-target laws (the pool of p8.obs8): attempt 0, then every one-step generalisation; output
               runs8/gen/episodes.jsonl: {id, law, alone: {status, active, ...}, cands: [{name, G, status, secs}]}.
  stats        counts, and the rank of the first certified repair in the fixed enumeration order (CEGIS without
               learning, baseline 8).
Only the saturation call (B) is run while mining: for a generalisation, query (A) is one instantiation; it is run on
the certified candidates afterwards (cmd `confirm`).  No answer file is read.
  python -m p8.gen8 mine --limit 400 --workers 12 --t 1      python -m p8.gen8 stats
"""
from __future__ import annotations

import argparse
import json
import random
import sys

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import obs8
from p8 import saturate8 as S8
from p8 import tptp as T

OUT = K.LAB / "runs8" / "gen"
N_ACTIVE = 24


def b_job(jid, E, timeout, active=0):
    _, pb = S8.problems(E, E[0])
    j = {"id": jid, "tptp": pb, "args": S8.B_ARGS, "timeout": timeout}
    if active:
        j["active"] = active
    return j


def status_of(rec) -> str:
    if S8.saturated(rec) and not rec.get("incomplete"):
        return "saturates"
    if rec.get("status") in S8.REFUTED:
        return "collapses"
    return "open"


def laws_of(set_name: str) -> dict:
    """the non-target mining pool (default), or a law set of runs8/sets/ (2026-11-17: the same fixed grammar on the
    frozen targets, as the control 'CEGIS without learning' of the proof side)."""
    if set_name in ("", "pool"):
        return json.loads((obs8.OUT / "pool.json").read_text()) if (obs8.OUT / "pool.json").exists() else obs8.pool()
    raw = json.loads((K.LAB / "runs8" / "sets" / f"{set_name}.json").read_text())["laws"]
    return {i: show_law(parse_law(t)) for i, t in raw.items()}


def episodes_file(set_name: str):
    return OUT / ("episodes.jsonl" if set_name in ("", "pool") else f"episodes_{set_name}.jsonl")


def cmd_mine(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    pool = laws_of(a.set)
    of = episodes_file(a.set)
    legs = "legs" if a.set in ("", "pool") else f"legs_{a.set}"
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    ids = [i for i in pool if i not in done]
    random.Random(1).shuffle(ids)
    if a.limit:
        ids = ids[:a.limit]
    K.log(f"saturation episodes ({a.set or 'pool'}): {len(ids)} laws ({len(done)} done)")
    for c0 in range(0, len(ids), a.chunk):
        part = ids[c0:c0 + a.chunk]
        laws = {i: parse_law(pool[i]) for i in part}
        r0 = T.run_batch([b_job(f"{i}|L", [laws[i]], a.t, N_ACTIVE) for i in part], OUT / legs / f"alone_{c0}_{part[0]}.jsonl",
                         a.workers, K.log)
        gens, jobs = {}, []
        for i in part:
            if status_of(r0.get(f"{i}|L", {})) != "open":
                continue
            gens[i] = S8.generalisations(laws[i], a.cap)
            jobs += [b_job(f"{i}|G{k}", [G], a.t) for k, (_, G) in enumerate(gens[i])]
        r1 = T.run_batch(jobs, OUT / legs / f"gens_{c0}_{part[0]}.jsonl", a.workers, K.log) if jobs else {}
        with of.open("a") as fh:
            for i in part:
                rl = r0.get(f"{i}|L", {})
                rec = {"id": i, "law": pool[i], "alone": {"status": status_of(rl), "secs": rl.get("secs"),
                                                          "n_active": rl.get("n_active"), "active": rl.get("active", [])},
                       "cands": [{"name": n, "G": show_law(G), "status": status_of(r1.get(f"{i}|G{k}", {})),
                                  "secs": r1.get(f"{i}|G{k}", {}).get("secs")} for k, (n, G) in enumerate(gens.get(i, []))]}
                fh.write(json.dumps(rec) + "\n")
        K.log(f"  {min(c0 + a.chunk, len(ids))}/{len(ids)} laws")
    return 0


def records(set_name: str = ""):
    of = episodes_file(set_name)
    return [json.loads(l) for l in of.read_text().splitlines() if l.strip()] if of.exists() else []


def cmd_stats(a):
    rs = records(a.set)
    by = {}
    for r in rs:
        by.setdefault(r["id"][0], []).append(r)
    for pre, part in sorted(by.items()):
        alone = {}
        for r in part:
            alone[r["alone"]["status"]] = alone.get(r["alone"]["status"], 0) + 1
        op = [r for r in part if r["alone"]["status"] == "open"]
        cert = [r for r in op if any(c["status"] == "saturates" for c in r["cands"])]
        ranks = [1 + next(k for k, c in enumerate(r["cands"]) if c["status"] == "saturates") for r in cert]
        nc = [len(r["cands"]) for r in op]
        st = {}
        for r in op:
            for c in r["cands"]:
                st[c["status"]] = st.get(c["status"], 0) + 1
        kinds = {}
        for r in cert:
            for c in r["cands"]:
                if c["status"] == "saturates":
                    kinds[c["name"].split(":")[0]] = kinds.get(c["name"].split(":")[0], 0) + 1
        print(f"pool {pre}: {len(part)} laws; the law alone: {alone}")
        if op:
            print(f"   laws whose saturation does not end: {len(op)}; candidates per law median {sorted(nc)[len(nc) // 2]}; "
                  f"candidate outcomes {st}")
            print(f"   laws with a CERTIFIED one-step repair: {len(cert)} ({len(cert) / len(op):.0%}); certified kinds {kinds}; "
                  f"rank of the first certified repair in enumeration order: mean {sum(ranks) / max(1, len(ranks)):.1f}, "
                  f"median {sorted(ranks)[len(ranks) // 2] if ranks else 0}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["mine", "stats"])
    ap.add_argument("--set", default="", help="a law set of runs8/sets (default: the non-target pool)")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--cap", type=int, default=40)
    ap.add_argument("--chunk", type=int, default=100)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
