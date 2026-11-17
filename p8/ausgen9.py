"""Phase 8: the Austin-type artifact generator with consolidation rounds (prediction P12; directive of 2026-11-17).

Measured 04:38: of 2,378 accepted new laws written by the first generators only 9 have no finite model, and only 41
of the 1,796 accepted artifacts of the dev lattices have none.  A hard-tier entry (no nontrivial finite model) can
only be settled by an artifact without finite models.  So this generator is trained on those artifacts only:
  round 0   training set: accepted dev artifacts without an exact finite model, and the such laws already written by
            earlier generator runs; multiplicity 1 + (dev laws without a finite model that the artifact entails), capped
            (Y4 with the population of the open list: laws without finite models)
  round r   plus the accepted Austin-type laws of rounds < r (consolidation on certified outputs, I7; SOLVER-accepted)
A sample counts as an accepted Austin-type artifact when (1) the judge accepts it (saturation with two distinct
elements, complete strategy), (2) the exact finite-model search finds no model.  Every such artifact is matched
against the dev laws without finite models and, automatically, against the frozen open sets (ids only).
Cost ledger (seconds): GPU training + GPU generation + checker (saturation and finite-model search) + ledger matching.
  python -m p8.ausgen9 build --round 0
  python -m p8.lora8b --model Qwen3-0.6B --rows runs8/ausgen/rows_r0.json --dev runs8/ausgen/rows_r0.json --steps 120 --batch 16 --micro 16 --out artifacts/phase8/ausgen_r0_s0
  python -m p8.ausgen9 sample --round 0 --adapter artifacts/phase8/ausgen_r0_s0 --name r0_s0 --n 4000
  python -m p8.ausgen9 sample --round 0 --control mutate --name r0_mut --n 4000      (random edits of the same training set)
  python -m p8.ausgen9 table
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import random
import sys
import time

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import conelora9 as CL
from p8 import gen8
from p8 import saturate8 as S8
from p8 import tptp as T
from p8 import trust9

OUT = K.LAB / "runs8" / "ausgen"
PROMPT = "A magma law that has an infinite model with two elements but no finite one.\nLaw:"
ALPHABET = set("xyzwuv*()= ")
CAP = 8


def dev_data():
    rec = trust9.records()
    pool = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        pool[r["id"]] = r["law"]
    nofin = {i for i, t in pool.items() if not trust9.trusted(rec.get(t))}
    cover = {}
    for p in json.loads((CL.OUT / "l3_dev_d3.json").read_text())["pairs"]:
        cover.setdefault(p["G"], set()).add(p["settles"])
    for m in CL.load_menus(3):
        for i in m["V"]:
            cover.setdefault(m["G"][i], set()).add(m["id"])
    return rec, pool, nofin, cover


def train_set(rnd: int):
    """{artifact: yield weight} for round rnd"""
    rec, pool, nofin, cover = dev_data()
    arts = {g: len(s & nofin) for g, s in cover.items() if not trust9.trusted(rec.get(g))}
    f = trust9.OUT / "generated_nofin.json"
    extra = list(json.loads(f.read_text())["laws"]) if f.exists() else []
    for r in range(rnd):
        for g in sorted(OUT.glob(f"r{r}_*/austin.json")):
            extra += json.loads(g.read_text())["artifacts"]
    laws = {i: parse_law(pool[i]) for i in nofin}
    for g in sorted(set(extra)):
        if g not in arts:
            G = parse_law(g)
            arts[g] = sum(1 for L in laws.values() if cone9.settles(G, L))
    return arts


def cmd_build(a):
    OUT.mkdir(parents=True, exist_ok=True)
    arts = train_set(a.round)
    rows = []
    for g, y in sorted(arts.items()):
        rows += [{"prompt": PROMPT, "target": g}] * (1 + min(CAP, y))
    (OUT / f"rows_r{a.round}.json").write_text(json.dumps(rows))
    (OUT / f"train_r{a.round}.json").write_text(json.dumps({"written": K.now(), "artifacts": arts}))
    print(f"round {a.round}: {len(arts)} Austin-type artifacts ({sum(1 for y in arts.values() if y)} entail a dev law without a "
          f"finite model), {len(rows)} rows; sha256 {K.sha_file(OUT / f'rows_r{a.round}.json')[:16]}")
    return 0


def cmd_sample(a):
    from p8 import lawgen9
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    rec, pool, nofin, cover = dev_data()
    train = json.loads((OUT / f"train_r{a.round}.json").read_text())["artifacts"]
    known = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        for n in r["nodes"]:
            known.setdefault(n["G"], n["status"])
    rng = random.Random(a.seed)
    cost = {"train_secs": 0.0, "gen_secs": 0.0, "checker_calls": 0, "checker_secs": 0.0, "fin_secs": 0.0, "ledger_secs": 0.0}
    t0 = time.time()
    if a.control == "mutate":
        base = sorted(train)
        texts = []
        while len(texts) < a.n:
            G = parse_law(rng.choice(base))
            for _ in range(rng.randint(1, a.edits)):
                G2 = lawgen9.mutate(G, rng)
                G = G2 if G2 is not None else G
            texts.append(show_law(G))
    else:
        from src import qwen5
        K.high_priority()
        ti = K.LAB / a.adapter / "train_info.json"
        cost["train_secs"] = float(json.loads(ti.read_text())["seconds_total"]) if ti.exists() else 0.0
        m = qwen5.load(a.model, str(K.LAB / a.adapter))
        texts = []
        for b in range(0, a.n, 256):
            outs = qwen5.generate(m, [PROMPT] * 4, 64, T=a.T, top_p=0.98, max_new=48, seed=a.seed * 1000 + b,
                                  alphabet=ALPHABET, budget=40000)
            texts += [x.strip().split("\n")[0].strip() for o in outs for x in o]
        texts = texts[:a.n]
    cost["gen_secs"] = round(time.time() - t0, 1)
    tot = {"samples": len(texts), "parsed": 0, "distinct": 0, "in_training_set": 0, "known_other": 0, "new": 0}
    seen, new = set(), []
    for x in texts:
        try:
            G = parse_law(x)
        except Exception:
            continue
        if not isinstance(G[0], int) or isinstance(G[1], int) or not cone9.occurs(G[0], G[1]):
            continue
        tot["parsed"] += 1
        key = show_law(canon(G[0], G[1]))
        if key in seen:
            continue
        seen.add(key)
        if key in train:
            tot["in_training_set"] += 1
        elif key in known:
            tot["known_other"] += 1
        else:
            new.append(key)
    tot["distinct"], tot["new"] = len(seen), len(new)
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "control": a.control, "adapter": a.adapter, "seed": a.seed,
                                                  "round": a.round, "new": new}))          # before the judge
    jobs = [gen8.b_job(f"g{i}", [parse_law(g)], a.t) for i, g in enumerate(new) if not S8.dev_excluded([parse_law(g)])]
    kept = [g for g in new if not S8.dev_excluded([parse_law(g)])]
    res = T.run_batch(jobs, d / "judge.jsonl", a.workers, lambda *x: None) if jobs else {}
    cost["checker_calls"] = len(jobs)
    cost["checker_secs"] = round(sum(float(res.get(j["id"], {}).get("secs") or 0.0) for j in jobs), 1)
    accepted = [g for j, g in zip(jobs, kept) if gen8.status_of(res.get(j["id"], {})) == "saturates"]
    t1 = time.time()
    with mp.Pool(a.fin_workers) as p:
        fin = p.map(trust9._one, [(g, a.sls) for g in accepted], chunksize=4)
    cost["fin_secs"] = round(sum(float(r.get("secs") or 0.0) for r in fin), 1)
    austin = [r["law"] for r in fin if not trust9.trusted(r)]
    with (trust9.OUT / "fin.jsonl").open("a") as fh:
        for r in fin:
            fh.write(json.dumps(r) + "\n")
    t2 = time.time()
    laws = {i: parse_law(pool[i]) for i in nofin}
    settled_by_train = set()
    for g in train:
        settled_by_train |= cover.get(g, set()) & nofin
    by_art, newly = {}, set()
    for g in austin:
        G = parse_law(g)
        s = {i for i, L in laws.items() if cone9.settles(G, L)}
        by_art[g] = len(s)
        newly |= s - settled_by_train
    led = []
    for sname, ol in cone9.open_sets().items():
        for g in austin:
            G = parse_law(g)
            for j, B in ol.items():
                how = cone9.settles(G, B)
                if how:
                    led.append({"set": sname, "open_id": j, "G": g, "how": how})
    cost["ledger_secs"] = round(time.time() - t2, 1)
    prev = {(r["set"], r["open_id"]) for r in json.loads((CL.OUT / "ledger_confirmed.json").read_text())["rows"] if r["certified"]}
    opened = {(x["set"], x["open_id"]) for x in led}
    total = cost["train_secs"] + cost["gen_secs"] + cost["checker_secs"] + cost["fin_secs"] + cost["ledger_secs"]
    summ = {"name": a.name, "round": a.round, "arm": a.control or "lora", "adapter": a.adapter, "seed": a.seed, "T": a.T, **tot,
            "judged": len(jobs), "accepted_new": len(accepted), "austin_new": len(austin),
            "austin_new_entailing_a_dev_law": sum(1 for v in by_art.values() if v),
            "dev_laws_newly_settled": len(newly), "dev_pool_A_newly_settled": sum(1 for i in newly if i[0] == "A"),
            "open_entries": len(opened), "open_hard": sum(1 for s, _ in opened if s == "hard_all"),
            "open_outside_the_earlier_50": len(opened - prev), **cost, "total_secs": round(total, 1),
            "austin_per_1000s": round(1000 * len(austin) / max(total, 1e-9), 2),
            "open_per_1000s": round(1000 * len(opened) / max(total, 1e-9), 2), "finished": K.now()}
    (d / "austin.json").write_text(json.dumps({"written": K.now(), "artifacts": austin, "entails_dev": by_art,
                                               "newly_settled_dev": sorted(newly), "ledger_matches": led,
                                               "open_new": sorted(opened - prev)}, indent=0))
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def cmd_table(a):
    rows = [json.loads(f.read_text()) for f in sorted(OUT.glob("*/summary.json"))]
    print(f"{'run':<12}{'rnd':>4} {'arm':<7}{'distinct':>9}{'in train':>9}{'new':>6}{'judged':>7}{'accepted':>9}{'austin':>7}{'dev+':>5}{'A+':>4}"
          f"{'open':>5}{'hard':>5}{'open+':>6}{'train s':>8}{'gen s':>6}{'chk s':>6}{'fin s':>6}{'led s':>6}{'total s':>8}"
          f"{'austin/1000s':>13}{'open/1000s':>11}")
    for s in rows:
        print(f"{s['name']:<12}{s['round']:>4} {s['arm']:<7}{s['distinct']:>9}{s['in_training_set']:>9}{s['new']:>6}{s['judged']:>7}"
              f"{s['accepted_new']:>9}{s['austin_new']:>7}{s['dev_laws_newly_settled']:>5}{s['dev_pool_A_newly_settled']:>4}"
              f"{s['open_entries']:>5}{s['open_hard']:>5}{s['open_outside_the_earlier_50']:>6}{s['train_secs']:>8.0f}{s['gen_secs']:>6.0f}"
              f"{s['checker_secs']:>6.0f}{s['fin_secs']:>6.0f}{s['ledger_secs']:>6.0f}{s['total_secs']:>8.0f}{s['austin_per_1000s']:>13.2f}"
              f"{s['open_per_1000s']:>11.2f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "sample", "table"])
    ap.add_argument("--round", type=int, default=0)
    ap.add_argument("--name", default="x")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--control", default="", choices=["", "mutate"])
    ap.add_argument("--edits", type=int, default=2)
    ap.add_argument("--n", type=int, default=4000)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--sls", type=float, default=0.6)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--fin-workers", dest="fin_workers", type=int, default=4)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
