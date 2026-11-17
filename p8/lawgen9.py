"""Phase 8, Level 3 by invention: a LoRA that writes NEW nontrivial laws, trained on certified artifacts with
yield weights (research/PHASE8_CONE_CALCULUS.md Y1, Y4; directive research/LORA_PHASE_DIRECTIVE.md).

Why.  Inside the generalisation menu of a dev law the fixed grammar with cones is complete and cheap (closure
theorem), so a learned proposer can only save checker calls there.  A certified artifact that the grammar cannot
reach is a nontrivial law that is NOT a generalisation of any dev law.  The generator proposes such laws; the judge
certifies them; the ledger then settles every law below them (down-cone), among dev laws the generator never saw and,
automatically, in the frozen open sets (ids only).

Training data (I7): certified artifacts of the TRAINING laws only (nodes of their lattices that saturate with two
distinct elements).  Two row sets:
  uni     every distinct artifact once                                   (plain LoRA)
  yield   multiplicity proportional to the yield Y = 1 + other training laws settled by its down-cone, capped
          (Y4: the certified-only gradient of expected yield is the yield-weighted score)
  python -m p8.lawgen9 build
  python -m p8.lora8b --model Qwen3-0.6B --rows runs8/lawgen/rows_yield.json --dev runs8/lawgen/rows_dev.json --steps 150 --batch 16 --micro 16 --out artifacts/phase8/lawgen_yield_s0
  python -m p8.lawgen9 sample --adapter artifacts/phase8/lawgen_yield_s0 --name yield_s0 --n 4000
  python -m p8.lawgen9 sample --control mutate --name mutate_s0 --n 4000       (random edits of training artifacts)
  python -m p8.lawgen9 table
Proposals are written before the judge runs.  The default guard of p8.saturate8 keeps firewall-class laws away from
the prover.  No answer file is read.
"""
from __future__ import annotations

import argparse
import json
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

OUT = K.LAB / "runs8" / "lawgen"
PROMPT = "A magma law that has a model with two elements.\nLaw:"
ALPHABET = set("xyzwuv*()= ")
CAP = 20


def ledger_data(depth: int = 3):
    menus = CL.load_menus(depth)
    cover = {}
    for p in json.loads((CL.OUT / f"l3_dev_d{depth}.json").read_text())["pairs"]:
        cover.setdefault(p["G"], set()).add(p["settles"])
    train_art, test_art = {}, {}
    for m in menus:
        dst = test_art if m["test"] else train_art
        for i in m["V"]:
            dst.setdefault(m["G"][i], set()).add(m["id"])
    return menus, cover, train_art, test_art


def cmd_build(a):
    OUT.mkdir(parents=True, exist_ok=True)
    menus, cover, train_art, test_art = ledger_data(a.depth)
    rows_uni, rows_y = [], []
    for g in sorted(train_art):
        y = 1 + sum(1 for j in cover.get(g, set()) | train_art[g] if not CL.is_test(j))
        rows_uni.append({"prompt": PROMPT, "target": g})
        rows_y += [{"prompt": PROMPT, "target": g}] * min(CAP, y)
    dev = [{"prompt": PROMPT, "target": g} for g in sorted(test_art) if g not in train_art]
    (OUT / "rows_uni.json").write_text(json.dumps(rows_uni))
    (OUT / "rows_yield.json").write_text(json.dumps(rows_y))
    (OUT / "rows_dev.json").write_text(json.dumps(dev[:400]))
    info = {"written": K.now(), "train_artifacts": len(train_art), "rows_uni": len(rows_uni), "rows_yield": len(rows_y),
            "held_out_artifacts_not_in_training": len(dev), "cap": CAP,
            "sha256": {n: K.sha_file(OUT / f"rows_{n}.json") for n in ("uni", "yield", "dev")}}
    (OUT / "build_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    return 0


def cmd_buildfam(a):
    """rows for the family folds of p8.cgen9 buildfam: the generator of fold f is trained on the accepted artifacts of
    the training families only (uni: once each; yield: multiplicity = training laws entailed, capped)."""
    from p8 import cgen9
    OUT.mkdir(parents=True, exist_ok=True)
    pairs = json.loads((CL.OUT / "l3_dev_d3.json").read_text())["pairs"]
    cover = {}
    for p in pairs:
        cover.setdefault(p["G"], set()).add(p["settles"])
    for m in CL.load_menus(a.depth):
        for i in m["V"]:
            cover.setdefault(m["G"][i], set()).add(m["id"])
    for f in range(a.folds):
        tj = json.loads((cgen9.OUT / f"tasks_f{f}.json").read_text())
        test = set(tj["tasks"])
        art = sorted(tj["train_artifacts"])
        rows_uni = [{"prompt": PROMPT, "target": g} for g in art]
        rows_y = []
        for g in art:
            y = len(cover.get(g, set()) - test)
            rows_y += [{"prompt": PROMPT, "target": g}] * max(1, min(CAP, y))
        (OUT / f"rows_uni_f{f}.json").write_text(json.dumps(rows_uni))
        (OUT / f"rows_yield_f{f}.json").write_text(json.dumps(rows_y))
        print(f"fold {f}: training artifacts {len(art)}, rows uni {len(rows_uni)}, rows yield {len(rows_y)}, held-out laws {len(test)} "
              f"(pool A {sum(1 for i in test if i[0] == 'A')})")
    return 0


def mutate(G, rng):
    """a random edit of a law x = T: one variable occurrence renamed, or one subterm replaced by a variable or by a
    product of two variables (the control 'random edits')."""
    x, Tm = G
    occ = list(cone9._occurrences(Tm))
    vs = sorted({v for _, v in occ} | {x})
    pool = vs + [max(vs) + 1]
    kind = rng.choice(["var", "var", "cut", "grow"])
    if kind == "var":
        p, _ = rng.choice(occ)
        T2 = cone9._put(Tm, p, rng.choice(pool))
    else:
        subs = []

        def walk(t, p=()):
            subs.append(p)
            if not cone9.is_var(t):
                walk(t[0], p + (0,))
                walk(t[1], p + (1,))
        walk(Tm)
        p = rng.choice([q for q in subs if q] or [()])
        T2 = cone9._put(Tm, p, rng.choice(pool) if kind == "cut" else (rng.choice(pool), rng.choice(pool)))
    if cone9.is_var(T2):
        return None
    return canon(x, T2)


def cmd_sample(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    menus, cover, train_art, test_art = ledger_data(a.depth)
    fam_test = None
    if a.tag:                                               # a family fold: held-out families, their artifacts unseen
        from p8 import cgen9
        tj = json.loads((cgen9.OUT / f"tasks{a.tag}.json").read_text())
        fam_test = set(tj["tasks"])
        tr = set(tj["train_artifacts"])
        allart = {**train_art, **test_art}
        train_art = {g: allart.get(g, set()) for g in tr}
        test_art = {g: s for g, s in allart.items() if g not in tr}
    known = {}                                              # every law text with a stored verdict
    for line in (K.LAB / "runs8" / "lattice" / f"pool_d{a.depth}.jsonl").read_text().splitlines():
        r = json.loads(line)
        known.setdefault(r["law"], "saturates" if r["alone"] == "saturates" else ("pool-" + r["alone"]))
        for n in r["nodes"]:
            known.setdefault(n["G"], n["status"])
    pool = {r["id"]: parse_law(r["law"]) for r in gen8.records("")}
    rng = random.Random(a.seed)
    t0 = time.time()
    if a.control == "mutate":
        base = sorted(train_art)
        texts = []
        while len(texts) < a.n:
            G = parse_law(rng.choice(base))
            for _ in range(rng.randint(1, a.edits)):        # --edits 1: one random edit; larger: up to that many
                G2 = mutate(G, rng)
                G = G2 if G2 is not None else G
            texts.append(show_law(G))
    else:
        from src import qwen5
        K.high_priority()
        m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
        texts = []
        for b in range(0, a.n, 256):
            outs = qwen5.generate(m, [PROMPT] * 4, 64, T=a.T, top_p=0.98, max_new=48, seed=a.seed * 1000 + b,
                                  alphabet=ALPHABET, budget=40000)
            texts += [x.strip().split("\n")[0].strip() for o in outs for x in o]
        texts = texts[:a.n]
    gen_secs = round(time.time() - t0, 1)
    tot = {"samples": len(texts), "parsed": 0, "distinct": 0, "train_artifact": 0, "held_out_artifact": 0, "known_collapsed": 0,
           "known_other": 0, "new": 0}
    new, seen = [], set()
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
        if key in train_art:
            tot["train_artifact"] += 1
        elif key in test_art:
            tot["held_out_artifact"] += 1
        elif known.get(key) == "collapses":
            tot["known_collapsed"] += 1
        elif key in known:
            tot["known_other"] += 1
        else:
            new.append(key)
    tot["distinct"] = len(seen)
    new = new[:a.max_judge]
    tot["new"] = len(new)
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "control": a.control, "adapter": a.adapter, "seed": a.seed,
                                                  "new": new, "counts": tot}))          # before the judge
    jobs = [gen8.b_job(f"g{i}", [parse_law(g)], a.t) for i, g in enumerate(new) if not S8.dev_excluded([parse_law(g)])]
    skipped = len(new) - len(jobs)
    res = T.run_batch(jobs, d / "judge.jsonl", a.workers, lambda *x: None) if jobs else {}
    status = {new[int(j["id"][1:])]: gen8.status_of(res.get(j["id"], {})) for j in jobs}
    checker_secs = sum(float(res.get(j["id"], {}).get("secs") or 0.0) for j in jobs)
    cert = [g for g, s in status.items() if s == "saturates"]
    # a held-out artifact that the generator wrote exactly is accepted by its stored verdict (no new call)
    rewritten = [g for g in seen if g in test_art] if fam_test is not None else []
    t_led = time.time()
    train_settled = set()
    for g in train_art:
        train_settled |= cover.get(g, set()) | train_art[g]
    test_ids = {m["id"] for m in menus if m["test"]}
    rows, newly = [], set()
    for g in cert:
        G = parse_law(g)
        s = {j for j, B in pool.items() if cone9.settles(G, B)}
        rows.append({"G": g, "settles": sorted(s), "new_for_ledger": sorted(s - train_settled)})
        newly |= s - train_settled
    led = []
    for sname, laws in cone9.open_sets().items():
        for g in cert:
            G = parse_law(g)
            for j, B in laws.items():
                how = cone9.settles(G, B)
                if how:
                    led.append({"set": sname, "open_id": j, "G": g, "how": how})
    prev = set()
    f = CL.OUT / "ledger_confirmed.json"
    if f.exists():
        prev = {(r["set"], r["open_id"]) for r in json.loads(f.read_text())["rows"] if r["certified"]}
    open_new = sorted({(x["set"], x["open_id"]) for x in led} - prev)
    fam = {}
    if fam_test is not None:                                # held-out families: laws settled by accepted artifacts
        hit = set()
        for g in cert + rewritten:
            G = parse_law(g)
            hit |= {j for j in fam_test if cone9.settles(G, pool[j])}
        train_secs = 0.0
        if a.adapter not in (None, "none") and (K.LAB / a.adapter / "train_info.json").exists():
            train_secs = float(json.loads((K.LAB / a.adapter / "train_info.json").read_text())["seconds_total"])
        ledger_secs = time.time() - t_led
        total = train_secs + gen_secs + checker_secs + ledger_secs
        opened = {(x["set"], x["open_id"]) for x in led}
        fam = {"tag": a.tag, "held_out_laws": len(fam_test), "held_out_pool_A": sum(1 for j in fam_test if j[0] == "A"),
               "held_out_artifacts_rewritten": len(rewritten), "settled_held_out": len(hit),
               "settled_held_out_pool_A": sum(1 for j in hit if j[0] == "A"), "train_secs": round(train_secs, 1),
               "checker_secs": round(checker_secs, 1), "ledger_secs": round(ledger_secs, 1), "total_secs": round(total, 1),
               "settled_per_1000s": round(1000 * len(hit) / max(total, 1e-9), 3),
               "open_per_1000s": round(1000 * len(opened) / max(total, 1e-9), 3)}
    summ = {"name": a.name, "control": a.control or "lora", "adapter": a.adapter, **tot, **fam, "judged": len(jobs), "skipped_firewall": skipped,
            "certified_new": len(cert), "collapsed_new": sum(1 for s in status.values() if s == "collapses"),
            "open_new": sum(1 for s in status.values() if s == "open"),
            "artifacts_settling_a_pool_law": sum(1 for r in rows if r["settles"]),
            "pool_laws_settled_beyond_training_artifacts": len(newly),
            "of_these_held_out_test_laws": len(newly & test_ids),
            "open_entries_matched": len({(x["set"], x["open_id"]) for x in led}), "open_entries_not_in_the_earlier_50": len(open_new),
            "gen_secs": gen_secs, "finished": K.now()}
    (d / "certified.json").write_text(json.dumps({"written": K.now(), "artifacts": rows, "ledger_matches": led,
                                                  "open_new": open_new, "newly_settled_pool_laws": sorted(newly)}, indent=0))
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def cmd_famtable(a):
    rows = [json.loads(f.read_text()) for f in sorted(OUT.glob("*/summary.json"))]
    rows = [s for s in rows if s.get("tag")]
    print(f"{'run':<18}{'fold':>5}{'held-out':>9}{'poolA':>6}{'judged':>7}{'acc.new':>8}{'rewritten':>10}{'settled':>8}{'poolA':>6}"
          f"{'open':>5}{'open+':>6}{'train s':>8}{'gen s':>7}{'chk s':>7}{'led s':>7}{'total s':>8}{'settled/1000s':>14}{'open/1000s':>11}")
    for s in sorted(rows, key=lambda s: (s["tag"], s["name"])):
        print(f"{s['name']:<18}{s['tag']:>5}{s['held_out_laws']:>9}{s['held_out_pool_A']:>6}{s['judged']:>7}{s['certified_new']:>8}"
              f"{s['held_out_artifacts_rewritten']:>10}{s['settled_held_out']:>8}{s['settled_held_out_pool_A']:>6}"
              f"{s['open_entries_matched']:>5}{s['open_entries_not_in_the_earlier_50']:>6}{s['train_secs']:>8.0f}{s['gen_secs']:>7.0f}"
              f"{s['checker_secs']:>7.0f}{s['ledger_secs']:>7.0f}{s['total_secs']:>8.0f}{s['settled_per_1000s']:>14.3f}{s['open_per_1000s']:>11.3f}")
    return 0


def cmd_table(a):
    cols = ["samples", "parsed", "distinct", "train_artifact", "held_out_artifact", "known_collapsed", "new", "judged", "certified_new",
            "pool_laws_settled_beyond_training_artifacts", "of_these_held_out_test_laws", "open_entries_matched",
            "open_entries_not_in_the_earlier_50"]
    short = ["samples", "parsed", "distinct", "train-art", "heldout-art", "known-coll", "new", "judged", "cert-new", "pool-new",
             "test-new", "open", "open-new"]
    print(f"{'run':<14}" + "".join(f"{c:>12}" for c in short))
    for f in sorted(OUT.glob("*/summary.json")):
        s = json.loads(f.read_text())
        print(f"{s['name']:<14}" + "".join(f"{s.get(c, 0):>12}" for c in cols))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["build", "buildfam", "sample", "table", "famtable"])
    ap.add_argument("--tag", default="", help="family fold of p8.cgen9 buildfam: _f0, _f1, _f2")
    ap.add_argument("--folds", type=int, default=3)
    ap.add_argument("--edits", type=int, default=1, help="control mutate: up to this many random edits per law")
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--name", default="x")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--control", default="", choices=["", "mutate"])
    ap.add_argument("--n", type=int, default=4000)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-judge", dest="max_judge", type=int, default=3000)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
