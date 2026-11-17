"""Phase 8: the conditional artifact proposer with obstruction arms, on one cost ledger
(course corrections of 2026-11-17 04:00; directive research/LORA_PHASE_DIRECTIVE.md).

Task     a dev law L whose saturation does not end.  The proposer writes a law G; G counts for L when G entails L
         (exactly checked here: instantiation or rewriting, p8.cone9.settles) and the judge accepts G (saturation with
         two distinct elements: SOLVER-accepted).  An accepted G settles every task law it entails (ledger).
Arms     act    input: L and its failed saturation trace ("Saturation did not end. Derived: e1 ; e2 ; ...")
         facts  input: L and the same equations without the failure record ("Equations: e1 ; e2 ; ...")
         none   input: L
         frozen the act input, no adapter
         rand   random edits: random multi-step generalisations of L and random edits of training artifacts
         enum   the fixed grammar with cones, breadth first to depth 3 (stored lattice; its checker time is charged)
One adapter serves act, facts and none (same theta; trained on a mixture of the three inputs).
Cost     one ledger in seconds (I6): GPU training + GPU generation + checker time (sum over calls) + ledger matching.
Yield    held-out task laws settled by accepted artifacts that are NOT training artifacts; reported for all held-out
         laws and for pool A (ALPS statuses: the population of the open list).  Every accepted new artifact is also
         matched against the frozen open sets (ids only).
Split    held-out: pool A laws with sha256('p8cgen|id') even, pool D laws with it divisible by 4.  Training rows use
         training laws only; their targets are accepted artifacts that entail them (I7; all SOLVER-accepted).
  python -m p8.cgen9 build
  python -m p8.lora8b --model Qwen3-0.6B --rows runs8/cgen/rows_yield.json --dev runs8/cgen/rows_dev.json --steps 200 --batch 16 --micro 16 --out artifacts/phase8/cgen_yield_s0
  python -m p8.cgen9 run --arm act --adapter artifacts/phase8/cgen_yield_s0 --name yield_s0_act --seed 0
  python -m p8.cgen9 run --arm rand --name rand_s0 --seed 0        python -m p8.cgen9 enum
  python -m p8.cgen9 table
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
import time

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import gen8
from p8 import saturate8 as S8
from p8 import tptp as T

OUT = K.LAB / "runs8" / "cgen"
PROMPT_ID = "p8cgen-v1"
HEAD = "A magma law whose saturation does not end. Write a law with a model with two elements from which it follows.\n"
ALPHABET = set("xyzwuv*()= ")
K_TRACE, TRACE_CHARS, CAP = 4, 320, 6


def held(i: str) -> bool:
    h = int(hashlib.sha256(("p8cgen|" + i).encode()).hexdigest(), 16)
    return h % 2 == 0 if i[0] == "A" else h % 4 == 0


def trace_of(rec: dict) -> list:
    """the failed saturation state of the law: the shortest derived unit equations, the law itself left out"""
    out, used = [], 0
    for s in rec["alone"].get("active", []):
        u = T.parse_unit(s)
        if not u or not u[2] or T.has_skolem(u[0]) or T.has_skolem(u[1]):
            continue
        a, b = (u[1], u[0]) if isinstance(u[1], int) and not isinstance(u[0], int) else (u[0], u[1])
        txt = show_law(canon(a, b))
        if txt == rec["law"] or txt in out or used + len(txt) > TRACE_CHARS:
            continue
        out.append(txt)
        used += len(txt)
        if len(out) >= K_TRACE:
            break
    return out


def prompt(arm: str, law: str, trace: list) -> str:
    s = HEAD + f"Law: {law}\n"
    if trace and arm in ("act", "frozen"):
        s += "Saturation did not end. Derived: " + " ; ".join(trace) + "\n"
    elif trace and arm == "facts":
        s += "Equations: " + " ; ".join(trace) + "\n"
    return s + "Law with a model:"


def pool_records() -> dict:
    return {r["id"]: r for r in gen8.records("")}


def cmd_build(a):
    OUT.mkdir(parents=True, exist_ok=True)
    recs = pool_records()
    lat = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        lat[r["id"]] = r
    pairs = json.loads((K.LAB / "runs8" / "cone" / "l3_dev_d3.json").read_text())["pairs"]
    targets = {}                                    # law id -> accepted artifacts that entail it
    for i, r in lat.items():
        for n in r["nodes"]:
            if n["status"] == "saturates":
                targets.setdefault(i, set()).add(n["G"])
    for p in pairs:
        targets.setdefault(p["settles"], set()).add(p["G"])
    tasks_open = [i for i, r in recs.items() if r["alone"]["status"] == "open"]
    train = [i for i in tasks_open if not held(i)]
    test = [i for i in tasks_open if held(i)]
    train_art = set()
    for i in train:
        train_art |= targets.get(i, set())
    cover = {}
    for p in pairs:
        cover.setdefault(p["G"], set()).add(p["settles"])
    t0 = time.time()
    art_laws = {g: parse_law(g) for g in train_art}
    settled_free = {}                               # held-out law -> True if a training artifact entails it (ledger, no call)
    for i in test:
        L = parse_law(recs[i]["law"])
        settled_free[i] = any(cone9.settles(G, L) for G in art_laws.values())
    rng = random.Random(0)
    rows_uni, rows_y, n_laws = [], [], 0
    for i in train:
        tg = sorted(targets.get(i, set()))
        if not tg:
            continue
        n_laws += 1
        tr = trace_of(recs[i])
        rng.shuffle(tg)
        for g in tg[:24]:
            arm = rng.choice(["act", "facts", "none"])
            row = {"prompt": prompt(arm, recs[i]["law"], tr), "target": g, "law": i}
            rows_uni.append(row)
            y = 1 + sum(1 for j in cover.get(g, set()) if not held(j))
            rows_y += [row] * min(CAP, y)
    dev = []
    for i in test:
        tg = sorted(targets.get(i, set()))
        if tg:
            dev.append({"prompt": prompt("act", recs[i]["law"], trace_of(recs[i])), "target": tg[0], "law": i})
    for name, rows in (("uni", rows_uni), ("yield", rows_y), ("dev", dev[:300])):
        (OUT / f"rows_{name}.json").write_text(json.dumps(rows))
    tasks = [i for i in test if not settled_free[i]]
    info = {"prompt": PROMPT_ID, "written": K.now(), "open_laws": len(tasks_open), "train_laws": len(train), "held_out_laws": len(test),
            "train_laws_with_targets": n_laws, "training_artifacts": len(train_art), "rows_uni": len(rows_uni), "rows_yield": len(rows_y),
            "held_out_settled_free_by_training_artifacts": sum(settled_free.values()),
            "tasks": len(tasks), "tasks_pool_A": sum(1 for i in tasks if i[0] == "A"),
            "tasks_with_an_accepted_node_in_their_own_lattice": sum(1 for i in tasks if targets.get(i)),
            "tasks_pool_A_with_one": sum(1 for i in tasks if i[0] == "A" and targets.get(i)),
            "trace_available": sum(1 for i in tasks if trace_of(recs[i])), "ledger_secs": round(time.time() - t0, 1),
            "sha256": {n: K.sha_file(OUT / f"rows_{n}.json") for n in ("uni", "yield", "dev")}}
    (OUT / "tasks.json").write_text(json.dumps({"tasks": tasks, "train_artifacts": sorted(train_art)}))
    (OUT / "build_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))
    return 0


def cmd_buildfam(a):
    """The family test (2026-11-17 04:30).  Universe: the open pool laws that some known accepted artifact entails
    (a node of their own lattice, or an artifact of another law through the ledger).  Families: connected components
    of the graph 'artifact entails law'.  Fold f holds out whole families: the test laws of a fold, and every artifact
    that entails one of them, never occur in its training rows, so no test law is settled by a training artifact and
    the proposer must write an artifact of an unseen family.  Files tasks_f<f>.json, rows_yield_f<f>.json, rows_uni_f<f>.json."""
    OUT.mkdir(parents=True, exist_ok=True)
    recs = pool_records()
    lat = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        lat[r["id"]] = r
    pairs = json.loads((K.LAB / "runs8" / "cone" / "l3_dev_d3.json").read_text())["pairs"]
    targets, own = {}, {}
    for i, r in lat.items():
        if recs[i]["alone"]["status"] != "open":
            continue
        for n in r["nodes"]:
            if n["status"] == "saturates":
                targets.setdefault(i, set()).add(n["G"])
                own.setdefault(i, []).append(n["depth"])
    for p in pairs:
        if recs[p["settles"]]["alone"]["status"] == "open":
            targets.setdefault(p["settles"], set()).add(p["G"])
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for i, gs in targets.items():
        for g in gs:
            parent[find(("L", i))] = find(("G", g))
    fam = {i: find(("L", i)) for i in targets}
    roots = sorted({str(v) for v in fam.values()})
    fold_of = {rt: int(hashlib.sha256(("p8fam|" + rt).encode()).hexdigest(), 16) % a.folds for rt in roots}
    cover = {}
    for i, gs in targets.items():
        for g in gs:
            cover.setdefault(g, set()).add(i)
    info = {"written": K.now(), "universe": len(targets), "universe_pool_A": sum(1 for i in targets if i[0] == "A"),
            "families": len(roots), "folds": {}}
    for f in range(a.folds):
        test = sorted(i for i in targets if fold_of[str(fam[i])] == f)
        train = sorted(i for i in targets if fold_of[str(fam[i])] != f)
        train_art = set()
        for i in train:
            train_art |= targets[i]
        rng = random.Random(f)
        rows_uni, rows_y = [], []
        for i in train:
            tg = sorted(targets[i])
            rng.shuffle(tg)
            tr = trace_of(recs[i])
            for g in tg[:24]:
                row = {"prompt": prompt(rng.choice(["act", "facts", "none"]), recs[i]["law"], tr), "target": g, "law": i}
                rows_uni.append(row)
                rows_y += [row] * min(CAP, len(cover[g] & set(train)))
        (OUT / f"rows_uni_f{f}.json").write_text(json.dumps(rows_uni))
        (OUT / f"rows_yield_f{f}.json").write_text(json.dumps(rows_y))
        (OUT / f"rows_dev_f{f}.json").write_text(json.dumps(
            [{"prompt": prompt("act", recs[i]["law"], trace_of(recs[i])), "target": sorted(targets[i])[0], "law": i} for i in test][:300]))
        deep = [i for i in test if i not in own]
        (OUT / f"tasks_f{f}.json").write_text(json.dumps({"tasks": test, "train_artifacts": sorted(train_art),
                                                           "deep": deep, "own_depth": {i: min(own[i]) for i in test if i in own}}))
        info["folds"][f] = {"train_laws": len(train), "train_artifacts": len(train_art), "rows_uni": len(rows_uni),
                            "rows_yield": len(rows_y), "test_laws": len(test), "test_pool_A": sum(1 for i in test if i[0] == "A"),
                            "test_families": len({str(fam[i]) for i in test}),
                            "test_without_own_node_to_depth_3": len(deep), "of_these_pool_A": sum(1 for i in deep if i[0] == "A")}
    (OUT / "fam_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))
    return 0


def cmd_buildaus(a):
    """The conditional proposer on the population of the open list: dev laws WITHOUT a finite model (p8.trust9) whose
    saturation does not end.  Targets: accepted artifacts without a finite model that entail the law.  Held-out split
    by law (held).  Files tasks_aus.json, rows_yield_aus.json, rows_dev_aus.json; run with --tag _aus."""
    from p8 import trust9
    OUT.mkdir(parents=True, exist_ok=True)
    recs = pool_records()
    rec = trust9.records()
    nofin = {i for i, r in recs.items() if r["alone"]["status"] == "open" and not trust9.trusted(rec.get(r["law"]))}
    lat = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        lat[r["id"]] = r
    targets = {}
    for i in nofin:
        for n in lat[i]["nodes"]:
            if n["status"] == "saturates" and not trust9.trusted(rec.get(n["G"])):
                targets.setdefault(i, set()).add(n["G"])
    for p in json.loads((K.LAB / "runs8" / "cone" / "l3_dev_d3.json").read_text())["pairs"]:
        if p["settles"] in nofin and not trust9.trusted(rec.get(p["G"])):
            targets.setdefault(p["settles"], set()).add(p["G"])
    train = sorted(i for i in nofin if not held(i))
    test = sorted(i for i in nofin if held(i))
    train_art = set()
    for i in train:
        train_art |= targets.get(i, set())
    cover = {}
    for i, gs in targets.items():
        for g in gs:
            cover.setdefault(g, set()).add(i)
    art_laws = [parse_law(g) for g in train_art]
    free = {i for i in test if any(cone9.settles(G, parse_law(recs[i]["law"])) for G in art_laws)}
    rng = random.Random(0)
    rows = []
    for i in train:
        tr = trace_of(recs[i])
        for g in sorted(targets.get(i, set())):
            row = {"prompt": prompt(rng.choice(["act", "facts", "none"]), recs[i]["law"], tr), "target": g, "law": i}
            rows += [row] * min(CAP, len(cover[g] & set(train)))
    tasks = [i for i in test if i not in free]
    (OUT / "rows_yield_aus.json").write_text(json.dumps(rows))
    (OUT / "rows_dev_aus.json").write_text(json.dumps(
        [{"prompt": prompt("act", recs[i]["law"], trace_of(recs[i])), "target": sorted(targets[i])[0], "law": i}
         for i in test if targets.get(i)][:200]))
    (OUT / "tasks_aus.json").write_text(json.dumps({"tasks": tasks, "train_artifacts": sorted(train_art), "deep": []}))
    info = {"written": K.now(), "open_laws_without_a_finite_model": len(nofin), "pool_A": sum(1 for i in nofin if i[0] == "A"),
            "train_laws": len(train), "train_laws_with_targets": sum(1 for i in train if targets.get(i)),
            "training_artifacts": len(train_art), "rows": len(rows), "held_out": len(test), "settled_free_by_training_artifacts": len(free),
            "tasks": len(tasks), "tasks_pool_A": sum(1 for i in tasks if i[0] == "A"),
            "tasks_with_a_known_target": sum(1 for i in tasks if targets.get(i))}
    (OUT / "aus_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    return 0


def cmd_trustrows(a):
    """I2: flag the training rows by the standing of their target, and write the row set without solver-only targets.
    trusted: the target law has a finite model checked exactly (p8.trust9); solver-only: accepted by saturation only."""
    from p8 import trust9
    rec = trust9.records()
    for name in ("uni", "yield"):
        rows = json.loads((OUT / f"rows_{name}.json").read_text())
        ok = [r for r in rows if trust9.trusted(rec.get(r["target"]))]
        unknown = sum(1 for r in rows if r["target"] not in rec)
        (OUT / f"rows_{name}T.json").write_text(json.dumps(ok))
        print(f"rows_{name}: {len(rows)} rows; target trusted by an exact finite model {len(ok)} ({len(ok) / max(1, len(rows)):.1%}); "
              f"solver-only {len(rows) - len(ok)} (of these not searched {unknown}); laws left {len({r['law'] for r in ok})} of "
              f"{len({r['law'] for r in rows})}; pool A laws left {len({r['law'] for r in ok if r['law'][0] == 'A'})} of "
              f"{len({r['law'] for r in rows if r['law'][0] == 'A'})}; written rows_{name}T.json")
    return 0


def random_generalisation(L, rng, max_steps=6):
    G = L
    for _ in range(rng.randint(1, max_steps)):
        opts = [g for _, g, triv in cone9.covers(G) if not triv] + [g for _, g in S8.generalisations(G, 30)]
        if not opts:
            break
        G = rng.choice(opts)
    return G


def cmd_run(a):
    from p8 import lawgen9
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    recs = pool_records()
    tj = json.loads((OUT / f"tasks{a.tag}.json").read_text())
    tasks, train_art = tj["tasks"], set(tj["train_artifacts"])
    deep = set(tj.get("deep", []))
    if a.limit:
        tasks = tasks[:a.limit]
    laws = {i: parse_law(recs[i]["law"]) for i in tasks}
    known = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        for n in r["nodes"]:
            known.setdefault(n["G"], n["status"])
    cost = {"train_secs": 0.0, "gen_secs": 0.0, "checker_calls": 0, "checker_secs": 0.0, "ledger_secs": 0.0}
    rng = random.Random(a.seed)
    props = {}
    t0 = time.time()
    if a.arm == "rand":
        base = sorted(train_art)
        for i in tasks:
            ps = []
            for k in range(a.k):
                G = random_generalisation(laws[i], rng) if k % 2 == 0 else lawgen9.mutate(parse_law(rng.choice(base)), rng)
                if G is not None:
                    ps.append(show_law(G))
            props[i] = ps
    else:
        from src import qwen5
        K.high_priority()
        ad = a.adapter if a.arm != "frozen" else None
        if ad:
            ti = K.LAB / ad / "train_info.json"
            cost["train_secs"] = float(json.loads(ti.read_text())["seconds_total"]) if ti.exists() else 0.0
        m = qwen5.load(a.model, str(K.LAB / ad) if ad else None)
        prompts = [prompt(a.arm, recs[i]["law"], trace_of(recs[i])) for i in tasks]
        for c0 in range(0, len(tasks), a.gen_batch):
            outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=48, seed=a.seed * 100 + 7,
                                  alphabet=ALPHABET, budget=30000)
            for i, o in zip(tasks[c0:c0 + a.gen_batch], outs):
                props[i] = [x.strip().split("\n")[0].strip() for x in o]
    cost["gen_secs"] = round(time.time() - t0, 1)
    tot = {"samples": 0, "parsed": 0, "entail_task": 0, "train_artifact": 0, "known": 0}
    cand = {}                                       # law text -> task ids it was proposed for and entails
    t1 = time.time()
    for i, ps in props.items():
        seen = set()
        for x in ps:
            tot["samples"] += 1
            try:
                G = parse_law(x)
            except Exception:
                continue
            if not isinstance(G[0], int) or isinstance(G[1], int):
                continue
            tot["parsed"] += 1
            key = show_law(canon(G[0], G[1]))
            if key in seen or key == recs[i]["law"]:
                continue
            seen.add(key)
            if not cone9.settles(parse_law(key), laws[i]):
                continue
            tot["entail_task"] += 1
            cand.setdefault(key, set()).add(i)
    cost["ledger_secs"] += time.time() - t1
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "arm": a.arm, "adapter": a.adapter, "seed": a.seed,
                                                  "candidates": {g: sorted(s) for g, s in cand.items()}}))     # before the judge
    status, jobs = {}, []
    for g in cand:
        if g in train_art:
            tot["train_artifact"] += 1
            status[g] = "train"
        elif g in known:
            tot["known"] += 1
            status[g] = known[g]
        elif not S8.dev_excluded([parse_law(g)]):
            jobs.append(gen8.b_job(f"c{len(jobs)}", [parse_law(g)], a.t))
            status[g] = None
    res = T.run_batch(jobs, d / "judge.jsonl", a.workers, lambda *x: None) if jobs else {}
    pend = [g for g in cand if status[g] is None]
    for j, g in zip(jobs, pend):
        r = res.get(j["id"], {})
        status[g] = gen8.status_of(r)
        cost["checker_calls"] += 1
        cost["checker_secs"] += float(r.get("secs") or 0.0)
    new_ok = [g for g in cand if status[g] == "saturates" and g not in train_art]
    t2 = time.time()
    settled, by_art = set(), {}
    for g in new_ok:
        G = parse_law(g)
        s = {j for j in tasks if cone9.settles(G, laws[j])}
        by_art[g] = sorted(s)
        settled |= s
    led = []
    for sname, ol in cone9.open_sets().items():
        for g in new_ok:
            G = parse_law(g)
            for j, B in ol.items():
                how = cone9.settles(G, B)
                if how:
                    led.append({"set": sname, "open_id": j, "G": g, "how": how})
    cost["ledger_secs"] = round(cost["ledger_secs"] + time.time() - t2, 1)
    prev = set()
    f = cone9.OUT / "ledger_confirmed.json"
    if f.exists():
        prev = {(r["set"], r["open_id"]) for r in json.loads(f.read_text())["rows"] if r["certified"]}
    opened = {(x["set"], x["open_id"]) for x in led}
    total = cost["train_secs"] + cost["gen_secs"] + cost["checker_secs"] + cost["ledger_secs"]
    summ = {"name": a.name, "arm": a.arm, "adapter": a.adapter, "seed": a.seed, "k": a.k, "tasks": len(tasks),
            "tasks_pool_A": sum(1 for i in tasks if i[0] == "A"), **tot, "distinct_candidates": len(cand),
            "accepted_new": len(new_ok), "collapsed": sum(1 for s in status.values() if s == "collapses"),
            "undecided": sum(1 for s in status.values() if s == "open"),
            "settled": len(settled), "settled_pool_A": sum(1 for i in settled if i[0] == "A"),
            "tag": a.tag, "tasks_deep": len(deep), "settled_deep": len(settled & deep),
            "open_entries": len(opened), "open_entries_outside_the_earlier_50": len(opened - prev),
            **{k: round(v, 1) if isinstance(v, float) else v for k, v in cost.items()}, "total_secs": round(total, 1),
            "settled_per_1000s": round(1000 * len(settled) / max(total, 1e-9), 3),
            "open_per_1000s": round(1000 * len(opened) / max(total, 1e-9), 3), "finished": K.now()}
    (d / "accepted.json").write_text(json.dumps({"written": K.now(), "artifacts": by_art, "settled": sorted(settled),
                                                 "ledger_matches": led, "open_new": sorted(opened - prev)}, indent=0))
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def cmd_enum(a):
    """the fixed grammar with cones on the same tasks: settled laws and checker time per depth, from the stored legs"""
    tj = json.loads((OUT / "tasks.json").read_text())
    tasks = set(tj["tasks"])
    secs = {1: {}, 2: {}, 3: {}}
    for f in (gen8.OUT / "legs").glob("gens_*.jsonl"):
        for l in f.read_text().splitlines():
            r = json.loads(l)
            i = r["id"].split("|")[0]
            secs[1][i] = secs[1].get(i, 0.0) + float(r.get("secs") or 0)
    for dpt in (2, 3):
        f = K.LAB / "runs8" / "lattice" / "legs" / f"pool_d{dpt}.jsonl"
        if f.exists():
            for l in f.read_text().splitlines():
                r = json.loads(l)
                i = r["id"].split("|")[0]
                secs[dpt][i] = secs[dpt].get(i, 0.0) + float(r.get("secs") or 0)
    depth_ok = {}
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        if r["id"] in tasks:
            ds = [n["depth"] for n in r["nodes"] if n["status"] == "saturates"]
            depth_ok[r["id"]] = min(ds) if ds else None
    rows = []
    for dpt in (1, 2, 3):
        cost = sum(secs[x].get(i, 0.0) for x in range(1, dpt + 1) for i in tasks)
        st = [i for i, m in depth_ok.items() if m is not None and m <= dpt]
        rows.append({"name": f"enum_d{dpt}", "arm": "enum", "tasks": len(tasks), "settled": len(st),
                     "settled_pool_A": sum(1 for i in st if i[0] == "A"), "checker_secs": round(cost, 1), "total_secs": round(cost, 1),
                     "settled_per_1000s": round(1000 * len(st) / max(cost, 1e-9), 3)})
        print(json.dumps(rows[-1]))
    (OUT / "enum.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=1))
    return 0


def cmd_table(a):
    rows = [json.loads(f.read_text()) for f in sorted(OUT.glob("*/summary.json"))]
    if (OUT / "enum.json").exists():
        rows += json.loads((OUT / "enum.json").read_text())["rows"]
    rows = [s for s in rows if s.get("tag", "") == a.tag or (a.tag == "" and "tag" not in s)]
    print(f"{'run':<20}{'arm':<8}{'tasks':>6}{'cand':>6}{'judged':>7}{'acc.new':>8}{'settled':>8}{'deep':>5}{'poolA':>6}{'open':>5}{'open+':>6}"
          f"{'train s':>8}{'gen s':>7}{'chk s':>7}{'led s':>7}{'total s':>8}{'settled/1000s':>14}{'open/1000s':>11}")
    for s in rows:
        print(f"{s['name']:<20}{s['arm']:<8}{s['tasks']:>6}{s.get('distinct_candidates', 0):>6}{s.get('checker_calls', 0):>7}"
              f"{s.get('accepted_new', 0):>8}{s['settled']:>8}{s.get('settled_deep', 0):>5}{s['settled_pool_A']:>6}{s.get('open_entries', 0):>5}"
              f"{s.get('open_entries_outside_the_earlier_50', 0):>6}{s.get('train_secs', 0):>8.0f}{s.get('gen_secs', 0):>7.0f}"
              f"{s.get('checker_secs', 0):>7.0f}{s.get('ledger_secs', 0):>7.0f}{s['total_secs']:>8.0f}{s['settled_per_1000s']:>14.3f}"
              f"{s.get('open_per_1000s', 0):>11.3f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "buildfam", "buildaus", "run", "enum", "table", "trustrows"])
    ap.add_argument("--tag", default="", help="task file suffix: '' (first split) or _f0, _f1, _f2 (family folds)")
    ap.add_argument("--folds", type=int, default=3)
    ap.add_argument("--name", default="x")
    ap.add_argument("--arm", default="act", choices=["act", "facts", "none", "frozen", "rand"])
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=12, help="prompts per generation call (12 x k "
                    "sequences: 64 overflowed 24 GB next to a training job on 2026-11-17)")
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
