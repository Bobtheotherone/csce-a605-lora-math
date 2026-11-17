"""Phase 8: the rewrite-system adapter on the open laws (user's directive of 2026-11-17 04:41, last part).

Only after the held-out test of p8.tm9.  Targets: the hard-tier and ALPS-open entries that no exact system on record
settles (p8.openled9) and whose own exact completion does not end.  The adapter sees the law and, in the act arm, the
obstruction of the law's own failed completion (computed by the checker, p8.kb9); it never sees another open entry,
and nothing here reads an answer file (law texts and ids only, p8.cone9.open_sets()).
A1: every construction is written by the adapter or by a control; this module writes none.
  prep       exact completion of every open law not yet settled: 'direct_exact' (a control: the checker alone settles
             it) or the obstruction for the act arm -> runs8/tmopen/tasks.json
  rows       training rows on ALL families (nothing held out) -> runs8/tm/rows_{act,facts}_fall.json
  run        the adapter on a slice of the targets: k proposals, exact check, judge; provenance before any check
  control    grammar (one step) / randgen (random generalisation walks) / enum on the same slice, same acceptance
  harvest    every accepted system of every run is completed and checked against the WHOLE open list (A6, Level 3):
             runs8/tmopen/harvest.json; an entry counts as LoRA-only when adapter runs settle it and no control run, no
             system on record and no direct completion does
  table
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
from p8 import kb9
from p8 import saturate8 as S8
from p8 import tm9

OUT = K.LAB / "runs8" / "tmopen"
_OPEN = {}


def _prep(args):
    name, j, law = args
    L = parse_law(law)
    t0 = time.perf_counter()
    c = kb9.complete([(L[1], L[0])], max_rules=6, max_steps=120, time_limit=2.0)
    secs = time.perf_counter() - t0
    rec = {"id": f"{name}:{j}", "set": name, "open_id": j, "law": law, "leaves": kb9.size(L[1]), "why": c["why"],
           "obst_secs": round(secs, 4), "direct_exact": bool(c["ok"] and c["rules"]), "obst": []}
    if rec["direct_exact"]:
        rec["rules"] = [tm9.eq_text(l, r) for l, r in c["rules"]]
        return rec
    try:
        obst = []
        for s, t in c["obstructions"]:
            o = kb9.orient(s, t)
            obst.append(tm9.eq_text(*o) if o else show_law(canon(s, t)))
        obst = [o for o in sorted(set(obst), key=len) if len(o) <= 150][:2]
        if sum(len(o) for o in obst) > 220:
            obst = obst[:1]
        rec["obst"] = obst
    except Exception:
        pass
    return rec


def cmd_prep(a):
    OUT.mkdir(parents=True, exist_ok=True)
    opens = cone9.open_sets()
    led = {(r["set"], r["open_id"]) for r in json.loads((tm9.OUT / "open_ledger.json").read_text())["rows"]}
    jobs = [(name, j, show_law(B)) for name, ol in opens.items() for j, B in ol.items() if (name, j) not in led]
    t0 = time.time()
    with mp.Pool(a.workers) as pool:
        recs = list(pool.imap_unordered(_prep, jobs, chunksize=16))
    recs.sort(key=lambda r: r["id"])
    random.Random(0).shuffle(recs)
    (OUT / "tasks.json").write_text(json.dumps({"written": K.now(), "tasks": recs, "settled_by_systems_on_record": len(led)}))
    why = {}
    for r in recs:
        why[r["why"] or "ENDS"] = why.get(r["why"] or "ENDS", 0) + 1
    print(f"open entries {sum(len(v) for v in opens.values())}; settled by systems on record {len(led)}; examined {len(recs)} "
          f"({time.time() - t0:.0f} s); the law's own exact completion ends (direct, a control): "
          f"{sum(1 for r in recs if r['direct_exact'])}; with an obstruction to show: {sum(1 for r in recs if r['obst'])}; "
          f"outcomes {why}; by set: " + str({s: sum(1 for r in recs if r['set'] == s and not r['direct_exact']) for s in opens}))
    return 0


def cmd_rows(a):
    """training rows with nothing held out (the open laws are in no training row: tm9 builds its tasks behind the
    development firewall)"""
    sy = tm9.systems()
    tasks = tm9.all_tasks()
    per_target, kept = {}, []
    for r in tasks:
        n = per_target.get(r["target"], 0)
        if n < a.cap_target:
            per_target[r["target"]] = n + 1
            kept.append(r)
    for arm in ("act", "facts"):
        rows = [{"prompt": tm9.prompt(arm, r["law"], r["obst"]), "target": r["target"], "law": r["id"]} for r in kept]
        rows += [{"prompt": tm9.prompt("facts", g, []), "target": tm9.rules_text(sy[g]), "law": "S:" + g} for g in sorted(sy)]
        random.Random("all|rows").shuffle(rows)
        (tm9.OUT / f"rows_{arm}_fall.json").write_text(json.dumps(rows))
        (tm9.OUT / f"rows_{arm}_dev_fall.json").write_text(json.dumps(rows[:120]))
    print(f"rows with nothing held out: {len(kept)} task rows ({len(per_target)} targets) + {len(sy)} system rows")
    return 0


def targets(a) -> list:
    ts = [r for r in json.loads((OUT / "tasks.json").read_text())["tasks"] if not r["direct_exact"]]
    if a.set != "both":
        ts = [r for r in ts if r["set"] == a.set]
    return ts[a.offset:a.offset + a.limit] if a.limit else ts[a.offset:]


def finish(a, name, arm, tasks, per, shared, cands, extra):
    d = OUT / name
    cost = dict(shared)
    cost["exact_secs"] = sum(p["exact_secs"] for p in per.values())
    cost["judge_secs"] = sum(p["judge_secs"] for p in per.values())
    total = sum(cost.values())
    wins = []
    for r in tasks:
        p = per[r["id"]]
        if p["settled"] or p["exact"]:
            wins.append({"id": r["id"], "set": r["set"], "open_id": r["open_id"], "law": r["law"], "winner": p.get("winner"),
                         "how": p["how"], "exact": p["exact"], "judge": p["settled"], "confirm": p.get("confirm")})
    summ = {"name": name, "arm": arm, "seed": a.seed, "set": a.set, "offset": a.offset, "tasks": len(tasks),
            "settled": sum(1 for w in wins if w["judge"]), "exact": sum(1 for w in wins if w["exact"]),
            **{k: round(v, 1) for k, v in cost.items()}, "total_secs": round(total, 1), **extra, "finished": K.now()}
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    (d / "per_task.json").write_text(json.dumps({"shared": shared, "per": per}))
    (d / "wins.json").write_text(json.dumps({"written": K.now(), "arm": arm, "wins": wins}, indent=0))
    print(json.dumps(summ))
    for w in wins[:30]:
        print("   ", w["id"], "|", w["law"], "<=", w["winner"], f"[{w['how']}]", "judge" if w["judge"] else "judge: no")
    return 0


def cmd_run(a):
    from src import qwen5
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    tasks = targets(a)
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    shared = {"train_secs": 0.0, "gen_secs": 0.0, "obst_secs": 0.0}
    if a.adapter and (K.LAB / a.adapter / "train_info.json").exists():
        shared["train_secs"] = float(json.loads((K.LAB / a.adapter / "train_info.json").read_text())["seconds_total"])
    if a.arm == "act":
        shared["obst_secs"] = sum(r["obst_secs"] for r in tasks)
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
    prompts = [tm9.prompt(a.arm, r["law"], r["obst"]) for r in tasks]
    t0 = time.time()
    props = {}
    for c0 in range(0, len(tasks), a.gen_batch):
        outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=a.max_new, seed=a.seed * 100 + 5,
                              alphabet=tm9.ALPHABET, budget=30000)
        for r, o in zip(tasks[c0:c0 + a.gen_batch], outs):
            props[r["id"]] = [x.strip().split("\n")[0].strip() for x in o]
    shared["gen_secs"] = time.time() - t0
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "arm": a.arm, "adapter": a.adapter, "seed": a.seed,
                                                  "prompt": tm9.PROMPT_ID, "proposals": props}))      # before any check
    cands, laws = {}, {}
    for r in tasks:
        laws[r["id"]] = parse_law(r["law"])
        seen, cs = set(), []
        for x in props[r["id"]]:
            E = tm9.parse_rules(x)
            if E is None or x in seen:
                continue
            seen.add(x)
            cs.append((x, E))
        cands[r["id"]] = cs
    per = tm9.pipeline(cands, laws, d, a, exclude=None)
    return finish(a, a.name, a.arm, tasks, per, shared, cands,
                  {"proposals": sum(len(v) for v in props.values()), "distinct_parsed": sum(len(v) for v in cands.values()),
                   "adapter": a.adapter, "k": a.k, "judge": a.judge})


def cmd_control(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    tasks = targets(a)
    name = a.name or f"{a.kind}_{a.set}_{a.offset}"
    d = OUT / name
    d.mkdir(parents=True, exist_ok=True)
    shared = {"train_secs": 0.0, "gen_secs": 0.0, "obst_secs": 0.0}
    laws = {r["id"]: parse_law(r["law"]) for r in tasks}
    rng = random.Random(a.seed)
    t0 = time.time()
    cands = {}
    for r in tasks:
        L = laws[r["id"]]
        if a.kind == "grammar":
            cands[r["id"]] = [(show_law(G), [G]) for _, G in S8.generalisations(L, 40)]
        elif a.kind == "enum":
            seen, level, out = {L}, [L], []
            for _ in range(a.depth):
                nxt = []
                for Lc in level:
                    for _, G in S8.generalisations(Lc, 40):
                        if G not in seen and len(out) < a.cap:
                            seen.add(G)
                            nxt.append(G)
                            out.append((show_law(G), [G]))
                level = nxt
            cands[r["id"]] = out
        else:                                              # randgen
            out = []
            for _ in range(a.k):
                G = L
                for _ in range(rng.randint(1, 4)):
                    gs = S8.generalisations(G, 40)
                    if not gs:
                        break
                    G = rng.choice(gs)[1]
                if G != L:
                    out.append((show_law(G), [G]))
            cands[r["id"]] = out
    shared["gen_secs"] = time.time() - t0
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "kind": a.kind, "seed": a.seed,
                                                  "proposals": {t: [x for x, _ in cs] for t, cs in cands.items()}}))
    per = tm9.pipeline(cands, laws, d, a, exclude=None)
    return finish(a, name, a.kind, tasks, per, shared, cands,
                  {"candidates": sum(len(v) for v in cands.values()), "k": a.k, "judge": a.judge})


def _init():
    for name, ol in cone9.open_sets().items():
        _OPEN[name] = {j: (B[0], B[1], tm9.mirror(B[1])) for j, B in ol.items()}


def _harvest(args):
    key, texts, law = args
    E = [parse_law(t) for t in texts]
    c = kb9.complete(list(E), max_rules=10, max_steps=400, time_limit=5.0)
    if not (c["ok"] and c["rules"]):
        c = kb9.complete(list(E) + [parse_law(law)], max_rules=10, max_steps=400, time_limit=5.0)
    if not (c["ok"] and c["rules"]):
        return key, None, []
    rules = c["rules"]
    out = []
    for name, ol in _OPEN.items():
        for j, (x, Tm, Mm) in ol.items():
            try:
                if kb9.normalise(Tm, rules, 3000) == x:
                    out.append((name, j, "nf"))
                elif kb9.normalise(Mm, rules, 3000) == x:
                    out.append((name, j, "dual:nf"))
            except kb9.Budget:
                pass
    return key, [tm9.eq_text(l, r) for l, r in rules], out


def cmd_harvest(a):
    jobs, meta = [], {}
    for sf in sorted(OUT.glob("*/wins.json")):
        wj = json.loads(sf.read_text())
        for w in wj["wins"]:
            if not w["exact"] or not w["winner"]:
                continue
            texts = [t.strip() for t in w["winner"].split(";") if t.strip()]
            if w["how"].startswith("first"):
                texts = texts[:1]
            key = f"{sf.parent.name}|{w['id']}"
            jobs.append((key, texts, w["law"]))
            meta[key] = (sf.parent.name, wj["arm"], w)
    rows = []
    with mp.Pool(a.workers, initializer=_init) as pool:
        for key, rules, out in pool.imap_unordered(_harvest, jobs, chunksize=2):
            run, arm, w = meta[key]
            rows.append({"run": run, "arm": arm, "target": w["id"], "law": w["law"], "winner": w["winner"], "how": w["how"],
                         "judge": w["judge"], "rules": rules, "entries": [[n, j, h] for n, j, h in out]})
    rows.sort(key=lambda r: (r["run"], r["target"]))
    (OUT / "harvest.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=0))
    return cmd_table(a)


LORA_ARMS = ("act", "facts")


def cmd_table(a):
    runs = [json.loads(f.read_text()) for f in sorted(OUT.glob("*/summary.json"))]
    print(f"{'run':<24}{'arm':<9}{'set':<9}{'tasks':>6}{'exact':>6}{'judge':>6}{'train':>7}{'gen':>6}{'obst':>6}{'exact s':>8}{'judge s':>8}{'total s':>8}")
    for s in runs:
        print(f"{s['name']:<24}{s['arm']:<9}{s['set']:<9}{s['tasks']:>6}{s['exact']:>6}{s['settled']:>6}{s['train_secs']:>7.0f}"
              f"{s['gen_secs']:>6.0f}{s['obst_secs']:>6.0f}{s['exact_secs']:>8.0f}{s['judge_secs']:>8.0f}{s['total_secs']:>8.0f}")
    hf = OUT / "harvest.json"
    if not hf.exists():
        return 0
    rows = json.loads(hf.read_text())["rows"]
    tj = json.loads((OUT / "tasks.json").read_text())["tasks"]
    direct = {(r["set"], r["open_id"]) for r in tj if r["direct_exact"]}
    led = {(r["set"], r["open_id"]) for r in json.loads((tm9.OUT / "open_ledger.json").read_text())["rows"]}
    by_arm = {}
    for r in rows:
        if not r["judge"]:
            continue
        for n, j, h in r["entries"]:
            by_arm.setdefault(r["arm"], set()).add((n, j))
    lora = set().union(*[v for k, v in by_arm.items() if k in LORA_ARMS]) if by_arm else set()
    ctrl = set().union(*[v for k, v in by_arm.items() if k not in LORA_ARMS]) if by_arm else set()
    print(f"\nharvest ({json.loads(hf.read_text())['written']}): open entries settled by accepted systems, per arm: "
          + str({k: len(v) for k, v in by_arm.items()}))
    print(f"already settled before this stage: by systems on record {len(led)}, by the law's own exact completion {len(direct)}")
    only = lora - ctrl - led - direct
    print(f"adapter arms {len(lora)}; control arms {len(ctrl)}; LoRA-ONLY (no control, no system on record, no direct completion): {len(only)}")
    opens = cone9.open_sets()
    for n, j in sorted(only):
        who = [(r["run"], r["target"], r["winner"]) for r in rows if r["arm"] in LORA_ARMS and r["judge"] and [n, j] in [e[:2] for e in r["entries"]]]
        l3 = [w for w in who if w[1] != f"{n}:{j}"]
        print(f"   {n} {j}  {show_law(opens[n][j])}")
        for run, tgt, win in who[:3]:
            print(f"        by {run} working on {tgt}{' (LEVEL 3: another target)' if tgt != f'{n}:{j}' else ''}: {win}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["prep", "rows", "run", "control", "harvest", "table"])
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--cap-target", dest="cap_target", type=int, default=40)
    ap.add_argument("--set", default="both", choices=["both", "hard_all", "open_all"])
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--name", default="")
    ap.add_argument("--arm", default="act", choices=["act", "facts"])
    ap.add_argument("--kind", default="grammar", choices=["grammar", "randgen", "enum"])
    ap.add_argument("--judge", default="exact", choices=["all", "exact"])
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--t-confirm", dest="t_confirm", type=float, default=10.0)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--cap", type=int, default=600)
    ap.add_argument("--max-new", dest="max_new", type=int, default=96)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=12)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
