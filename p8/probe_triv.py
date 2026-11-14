"""Phase 8 probe (CPU, non-target laws only): the collapse channel (law |= x = y, ALPS's TrivialGoal).

  python -m p8.probe_triv tiers  --workers 6      Vampire --mode casc on development laws, 3 s, then 20 s, then 200 s
                                                  (the last on a sample); laws with a certified mask model are skipped
  python -m p8.probe_triv cuts   --b 5            oracle test: with lemmas taken from Vampire's own long proof, how many
                                                  cuts make every prover call fit in b seconds?
  python -m p8.probe_triv table                   prints the stored tables
Everything is resumable; outputs in runs8/probe/."""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import random
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import common as K
from p8 import tptp as T
from p8 import variants as V

OUT = K.LAB / "runs8" / "probe"
CASC = ["--mode", "casc"]


def mask_job(law_text):
    K.low_priority()
    law = parse_law(law_text)
    s = V.Search(law, mb=3000)
    t0 = time.time()
    from protected.phase6 import clausedsl6 as D
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        for m in V.all_masks(L):
            if time.time() - t0 > 30:
                return law_text, None
            if s.check(o, [V.base_clause(L, m)])[0]:
                return law_text, {"orientation": o, "program": V.text(L, [V.base_clause(L, m)]), "calls": s.calls}
    return law_text, None


def cmd_tiers(a):
    laws = [t for _, t in K.dev_laws("train", ("HARD",))]
    mf = OUT / "triv_masks.json"
    if mf.exists():
        masks = json.loads(mf.read_text())
    else:
        masks = {}
        with mp.get_context("spawn").Pool(a.workers) as pool:
            for t, r in pool.imap_unordered(mask_job, laws):
                masks[t] = r
        mf.write_text(json.dumps(masks, indent=0))
    rest = [t for t in laws if not masks.get(t)]
    K.log(f"laws {len(laws)} | with a certified mask model (Austin side, skipped) {len(laws) - len(rest)} | to the prover {len(rest)}")
    ids = {t: f"L{i:04d}" for i, t in enumerate(laws)}
    rng = random.Random(0)
    for tier, tmo, sample in ((1, 3, None), (2, 20, None), (3, 200, a.sample3)):
        todo = list(rest)
        if sample and len(todo) > sample:
            todo = rng.sample(todo, sample)
        jobs = [{"id": ids[t], "tptp": T.problem(parse_law(t)), "args": CASC, "timeout": tmo} for t in todo]
        t0 = time.time()
        res = T.run_batch(jobs, OUT / f"triv_tier{tier}.jsonl", a.workers, K.log)
        proved = [t for t in todo if res.get(ids[t], {}).get("status") == "Theorem"]
        K.log(f"tier {tier} ({tmo}s): {len(todo)} laws, proved trivial {len(proved)}, {time.time() - t0:.0f}s wall")
        rest = [t for t in rest if t not in set(proved)]
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return
    (OUT / "triv_ids.json").write_text(json.dumps(ids, indent=0))


def load_tiers():
    ids = {t: f"L{i:04d}" for i, t in enumerate(t for _, t in K.dev_laws("train", ("HARD",)))}
    by = {}
    for tier in (1, 2, 3):
        f = OUT / f"triv_tier{tier}.jsonl"
        if f.exists():
            for line in f.read_text().splitlines():
                r = json.loads(line)
                r["tier"] = tier
                if r["status"] == "Theorem" or r["id"] not in by:
                    if not (r["id"] in by and by[r["id"]]["status"] == "Theorem"):
                        by[r["id"]] = r
    return ids, by


def cmd_table(a):
    ids, by = load_tiers()
    masks = json.loads((OUT / "triv_masks.json").read_text())
    n = len(ids)
    print(f"development laws (train, HARD, firewall applied): {n}")
    print(f"  certified mask model (Austin side): {sum(1 for v in masks.values() if v)}")
    for tier in (1, 2, 3):
        rs = [r for r in by.values() if r["tier"] == tier and r["status"] == "Theorem"]
        secs = sorted(r["secs"] for r in rs)
        print(f"  proved trivial in tier {tier}: {len(rs)}" + (f" | seconds min/median/max {secs[0]} / {secs[len(secs) // 2]} / {secs[-1]}" if rs else ""))
    print(f"  not proved in the last tier each law reached: {sum(1 for r in by.values() if r['status'] != 'Theorem')}")


def cmd_cuts(a):
    """Oracle test.  For every law proved only in tier 2 or 3 (proof time > --min-secs): take the Skolem-free unit
    equations of Vampire's own proof, in proof order.  Greedy chain: among the lemmas after the last cut, find by
    bisection the latest one the prover derives from (law + cuts so far) within b seconds; add it; stop when x = y
    follows within b seconds.  Reports the number of cuts needed (or failure after --max-cuts)."""
    import threading
    from concurrent.futures import ThreadPoolExecutor
    ids, by = load_tiers()
    inv = {v: k for k, v in ids.items()}
    hard = [r for r in by.values() if r["status"] == "Theorem" and a.min_secs < r["secs"] <= a.max_secs]
    K.log(f"oracle cuts: {len(hard)} laws with proof time in ({a.min_secs}, {a.max_secs}] s; call budget b = {a.b}s")
    of = OUT / f"triv_cuts_b{a.b}.jsonl"
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    lock = threading.Lock()
    n_call = [0]

    def prove(law, lemmas, goal, tag):
        with lock:
            n_call[0] += 1
            jid = f"{tag}_{n_call[0]}"
        f = OUT / "cuts_tmp" / f"{jid}.jsonl"
        res = T.run_batch([{"id": jid, "tptp": T.problem(law, lemmas, goal), "args": CASC, "timeout": a.b}], f, 1, K.log)
        r = res.get(jid, {})
        return r.get("status") == "Theorem", r.get("secs", a.b)

    def one(r):
        law = parse_law(inv[r["id"]])
        lem = [e for e, _, _ in T.proof_lemmas(r["proof"])]
        rec = {"id": r["id"], "law": inv[r["id"]], "tier": r["tier"], "secs": r["secs"], "n_lemmas": len(lem), "cuts": [],
               "calls": 0, "call_secs": 0.0, "chain_secs": 0.0, "ok": False}
        cuts, lo = [], 0
        for _ in range(a.max_cuts + 1):
            ok, s = prove(law, cuts, None, r["id"])
            rec["calls"] += 1
            rec["call_secs"] += s
            if ok:
                rec["ok"] = True
                rec["chain_secs"] += s
                break
            if len(cuts) == a.max_cuts or lo >= len(lem):
                break
            best, bs, L_, R_ = None, 0.0, lo, len(lem) - 1          # bisection: the latest lemma derivable within b
            while L_ <= R_:
                mid = (L_ + R_) // 2
                ok, s = prove(law, cuts, lem[mid], r["id"])
                rec["calls"] += 1
                rec["call_secs"] += s
                if ok:
                    best, bs, L_ = mid, s, mid + 1
                else:
                    R_ = mid - 1
            if best is None:
                break
            cuts.append(lem[best])
            rec["chain_secs"] += bs
            rec["cuts"].append({"index": best, "lemma": show_law(lem[best]), "secs": bs,
                                "size": size(lem[best][0]) + size(lem[best][1])})
            lo = best + 1
        rec["call_secs"], rec["chain_secs"] = round(rec["call_secs"], 1), round(rec["chain_secs"], 2)
        with lock:
            with of.open("a") as fh:
                fh.write(json.dumps(rec) + "\n")
            K.log(f"{r['id']} proof {r['secs']}s, {len(lem)} lemmas -> {'OK' if rec['ok'] else 'FAIL'} with {len(rec['cuts'])} cuts; "
                  f"chain {rec['chain_secs']}s (x{r['secs'] / max(rec['chain_secs'], 0.01):.1f}); {rec['calls']} calls")
        return rec

    todo = [r for r in sorted(hard, key=lambda r: r["secs"]) if r["id"] not in done]
    with ThreadPoolExecutor(a.workers) as ex:
        list(ex.map(one, todo))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["tiers", "cuts", "table"])
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--sample3", type=int, default=60)
    ap.add_argument("--b", type=int, default=5)
    ap.add_argument("--min-secs", type=float, default=10)
    ap.add_argument("--max-secs", type=float, default=1e9)
    ap.add_argument("--max-cuts", type=int, default=4)
    a = ap.parse_args(argv)
    K.low_priority()
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
