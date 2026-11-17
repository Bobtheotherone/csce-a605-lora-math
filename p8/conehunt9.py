"""Phase 8: the obstruction-conditioned repair loop with the LoRA proposer on laws the fixed grammar did not settle
(directive research/LORA_PHASE_DIRECTIVE.md; mathematics research/PHASE8_CONE_CALCULUS.md).

Task    a non-target law L whose saturation does not end and whose labelled lattice to depth 3 (p8.lattice9: the
        fixed grammar, CEGIS without learning) holds no certified generalisation.
Trace   the certified failures on record for L: generalisations of L that collapse (minimal ones first).
Round   the adapter reads (L, trace) and writes k laws.  A proposal is kept when it is a law G with G |- L by
        instantiation or rewriting (p8.cone9.settles).  Free decisions (no checker call): G already has a verdict in
        the lattice of L; G is above a collapsed node of L (cone lemma).  Every other proposal goes to ALPS's
        construction judge (p8.saturate8: (A) E = [G] |- L, (B) E + two distinct elements saturates).
        Proposals are written to disk before the judge runs (provenance).  A collapsed proposal joins the trace.
Ledger  every certified artifact is matched against all pool laws (dev transfer) and, automatically, against the
        frozen open sets (ids only).
  python -m p8.conehunt9 run --adapter artifacts/phase8/cone_cost_s0 --name cost_s0 --k 8 --rounds 2 [--arm act]
  python -m p8.conehunt9 table
Dev laws only; the default guard of p8.saturate8 keeps laws of firewall classes away from the prover.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import time

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import conelora9 as CL
from p8 import saturate8 as S8

OUT = K.LAB / "runs8" / "conehunt"
ALPHABET = set("xyzwuv*()= ")


def tasks(depth: int, limit: int, seed: int, only_unsettled: bool) -> list:
    f = K.LAB / "runs8" / "lattice" / f"pool_d{depth}.jsonl"
    out = []
    for line in f.read_text().splitlines():
        r = json.loads(line)
        if r["alone"] != "open" or any(n["status"] == "saturates" for n in r["nodes"]):
            continue
        out.append(r)
    if only_unsettled:                              # drop laws that a stored artifact of another law already settles
        f2 = K.LAB / "runs8" / "cone" / f"l3_dev_d{depth}.json"
        if f2.exists():
            done = {p["settles"] for p in json.loads(f2.read_text())["pairs"]}
            out = [r for r in out if r["id"] not in done]
    random.Random(seed).shuffle(out)
    return out[:limit] if limit else out


def parse_one(text: str):
    t = text.strip().split("\n")[0].strip()
    try:
        G = parse_law(t)
    except Exception:
        return None
    if not isinstance(G[0], int) or isinstance(G[1], int):
        return None
    return G


def cmd_run(a):
    from src import qwen5
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    ts = tasks(a.depth, a.limit, a.seed, not a.all)
    pool = {r["id"]: parse_law(r["law"]) for r in (json.loads(l) for l in
                                                     (K.LAB / "runs8" / "lattice" / f"pool_d{a.depth}.jsonl").read_text().splitlines())}
    (d / "prov.json").write_text(json.dumps({
        "name": a.name, "adapter": a.adapter, "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.adapter not in (None, "none") else None,
        "model": a.model, "arm": a.arm, "k": a.k, "T": a.T, "rounds": a.rounds, "tasks": len(ts), "seed": a.seed, "prompt": CL.PROMPT_ID,
        "started": K.now(), "code_sha256": K.sha_file(K.LAB / "p8" / "conehunt9.py")}, indent=1))
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
    st = {}
    for r in ts:
        known = {n["G"]: n["status"] for n in r["nodes"]}
        col = [n["G"] for n in sorted(r["nodes"], key=lambda n: (n["depth"], len(n["G"]))) if n["status"] == "collapses" and n["how"] == "checked"]
        st[r["id"]] = {"law": r["law"], "known": known, "collapsed": col, "trace": col[:a.trace], "tried": set(), "hit": None}
    other_traces = [s["trace"] for s in st.values() if s["trace"]]
    tot = {"samples": 0, "parsed": 0, "above_law": 0, "known": 0, "cone": 0, "judged": 0, "certified": 0, "collapsed": 0, "open": 0, "skipped": 0}
    hits = []
    for rnd in range(a.rounds):
        act = [i for i, s in st.items() if s["hit"] is None]
        if not act:
            break
        rng = random.Random(f"{a.seed}|{rnd}")
        prompts = []
        for i in act:
            s = st[i]
            F = rng.choice(other_traces) if a.arm == "unrel" and other_traces else s["trace"]
            prompts.append(CL.prompt(a.arm, s["law"], F))
        t0 = time.time()
        outs = []
        for c0 in range(0, len(act), a.gen_batch):
            outs += qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=48, seed=a.seed * 100 + rnd,
                                   alphabet=ALPHABET, budget=30000)
        props, items = {}, []
        for i, o in zip(act, outs):
            s = st[i]
            L = parse_law(s["law"])
            cols = [parse_law(c) for c in s["collapsed"]]
            rec = {"texts": [x.strip().split("\n")[0].strip() for x in o], "judge": [], "known": [], "cone": []}
            seen = set()
            for x in o:
                tot["samples"] += 1
                G = parse_one(x)
                if G is None:
                    continue
                tot["parsed"] += 1
                key = show_law(G)
                if key in seen or key == s["law"] or key in s["tried"]:
                    continue
                seen.add(key)
                if not cone9.settles(G, L):
                    continue
                tot["above_law"] += 1
                if key in s["known"]:
                    tot["known"] += 1
                    rec["known"].append(key)
                    continue
                if any(cone9.more_general(G, C) for C in cols):
                    tot["cone"] += 1
                    rec["cone"].append(key)
                    continue
                rec["judge"].append(key)
                items.append((f"{i}|{rnd}|{len(rec['judge'])}", [G], L))
                s["tried"].add(key)
            props[i] = rec
        (d / f"round_{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "proposals": props}))      # before the judge
        res = S8.check_many(items, d / f"judge_{rnd}.jsonl", a.t, a.workers, log=lambda *x: None) if items else {}
        n_hit = 0
        for jid, E, L in items:
            i = jid.split("|")[0]
            r = res[jid]
            tot["judged"] += 1
            if r.get("skipped"):
                tot["skipped"] += 1
                continue
            G = E[0]
            key = show_law(G)
            if r["certified"]:
                tot["certified"] += 1
                if st[i]["hit"] is None:
                    st[i]["hit"] = key
                    n_hit += 1
                    others = [j for j, B in pool.items() if j != i and cone9.settles(G, B)]
                    hits.append({"id": i, "law": st[i]["law"], "G": key, "round": rnd, "settles_other_pool_laws": others, "time": K.now()})
            elif r["collapses"]:
                tot["collapsed"] += 1
                st[i]["collapsed"].append(key)
                st[i]["trace"] = ([key] + st[i]["trace"])[:a.trace]
            else:
                tot["open"] += 1
        K.log(json.dumps({"round": rnd, "active": len(act), "judged": len(items), "new_hits": n_hit, "hits_total": len(hits),
                          "gen_secs": round(time.time() - t0, 1), **tot}))
    (d / "hits.json").write_text(json.dumps({"written": K.now(), "hits": hits}, indent=0))
    # the automatic ledger check of the new artifacts against the frozen open sets: ids only
    led = []
    arts = {h["G"] for h in hits}
    for sname, laws in cone9.open_sets().items():
        for g in arts:
            G = parse_law(g)
            for j, B in laws.items():
                how = cone9.settles(G, B)
                if how:
                    led.append({"set": sname, "open_id": j, "G": g, "how": how})
    (d / "ledger_matches.json").write_text(json.dumps({"written": K.now(), "matches": led}, indent=0))
    summ = {"name": a.name, "tasks": len(ts), "hits": len(hits), "distinct_artifacts": len(arts),
            "other_pool_laws_settled": len({j for h in hits for j in h["settles_other_pool_laws"]}),
            "open_entries_matched": len({(x["set"], x["open_id"]) for x in led}), **tot, "finished": K.now()}
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def cmd_table(a):
    print(f"{'run':<22}{'tasks':>6}{'samples':>9}{'parsed':>8}{'>= law':>8}{'known':>7}{'cone':>6}{'judged':>8}{'certified':>10}"
          f"{'collapsed':>10}{'open':>6}{'laws hit':>9}{'others':>8}{'open-list':>10}")
    for f in sorted(OUT.glob("*/summary.json")):
        s = json.loads(f.read_text())
        print(f"{s['name']:<22}{s['tasks']:>6}{s['samples']:>9}{s['parsed']:>8}{s['above_law']:>8}{s['known']:>7}{s['cone']:>6}{s['judged']:>8}"
              f"{s['certified']:>10}{s['collapsed']:>10}{s['open']:>6}{s['hits']:>9}{s['other_pool_laws_settled']:>8}{s['open_entries_matched']:>10}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--name", default="x")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--arm", default="act", choices=list(CL.ARMS))
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--trace", type=int, default=3)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--all", action="store_true", help="also laws that a stored artifact of another law settles")
    ap.add_argument("--t", type=float, default=2.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=64)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
