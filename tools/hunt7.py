"""Phase 7 discovery hunt (the user's instruction of 2026-11-12, recorded in frontier.md section 1).
The clause LoRA on Qwen3-8B proposes clause programs for OPEN entries; the lab's exact clause checker
(protected/phase6/clause6.check_law) accepts candidates; a Lean certificate turns a candidate into a settlement.
Rules in force: proposers propose and exact checkers accept; provenance is written to disk BEFORE any check;
training rows are certified programs of non-target laws only; no file that contains answers is read; every
certified structure is checked against the whole frozen open list (serendipity channel). Run from lab/:
  python -m tools.hunt7 freeze                                   dated open list: law texts and status only
  python -m tools.hunt7 sample --part order5 --k 256 --adapter artifacts/phase7/L2c-8B        GPU; provenance file
  python -m tools.hunt7 sample --part alps --start 0 --count 1000 --k 32 --adapter ...        GPU; provenance file
  python -m tools.hunt7 check --batch NAME                       CPU: exact checker, hits, serendipity
  python -m tools.hunt7 status
The agent writes no program, hint or example for any open entry: prompt p6clause-v1 and its three in-context
examples (Table-20.1 laws) are those frozen in phase 6."""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, dual, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from protected.phase6 import record6
from tools import ladder7 as L

OUT = Path("runs7h")
LIST_F = Path("research") / "hunt_open_list.json"
HITS_F, SER_F = OUT / "hits.jsonl", OUT / "serendipity.jsonl"
MB = L.MB
log = L.log
now = lambda: time.strftime("%Y-%m-%d %H:%M:%S")
key = lambda law: str(class_key(law))


def sha(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


# ------------------------------------------------------------------ the frozen open list
def cmd_freeze(a):
    if LIST_F.exists():
        sys.exit("the open list is already frozen; it is never rewritten")
    train_keys = {key(parse_law(t)) for t in L.train_law_texts()}
    entries, seen = [], {}
    c68 = [k for k in record5.CANDIDATE_96 if k not in record5.TT_NEW_28]
    extra = [k for k in record6.OPEN_EVERYWHERE_INFINITE if k not in c68]

    def o5(k, text, source):
        if k in record5.TT_KNOWN_4:
            st, tg = "already known to ALPS; a calibration unit of the ladder", False
        elif k in record5.ALPS_RESOLVED:
            st, tg = "resolved by ALPS (Austin)", False
        elif k in set(record6.RESOLVED_TRIVIAL_TWEE) | set(record6.ORDER5_REPO_IMPOSSIBLE):
            st, tg = "trivial (forces x = y) per the lab's record of 2026-11-09", False
        elif k in record6.SYMBOLIC_VERIFIED:
            st, tg = "infinite model found by the lab's symbolic arms in phase 6 (Lean-verified; re-derivation of an unrefereed claim)", False
        elif k in record6.OPEN_EVERYWHERE_INFINITE:
            st, tg = "OPEN in every record the lab checked on 2026-11-09 (no infinite model anywhere)", True
        else:
            st, tg = ("unresolved in Trace-Tree v3 and the ETP blueprint; an infinite model is CLAIMED in the unrefereed repository "
                      "YanbiaoLab/Order5-Austin-Law-Proofs (Sep 2026; status only, read 2026-11-09)"), True
        return {"id": f"E{k}", "source": source, "law": text, "status": st, "target": tg}
    for k in c68:
        entries.append(o5(k, record5.CANDIDATE_96[k], "Trace-Tree v3 unresolved (68)"))
    for k in extra:
        entries.append(o5(k, record5.UNKNOWN_FINITE_24[k], "ETP Table 20.3, added by the agent: open on the infinite side"))
    for e in entries:
        seen[key(parse_law(e["law"]))] = e["id"]
    san = json.loads(L.ALPS_F.read_text())
    hard = sorted((p["law"].replace("◇", "*") for p in san["pool"] if p["tier"] == "hard"),
                  key=lambda t: hashlib.sha256(("hunt|" + t).encode()).hexdigest())
    for i, t in enumerate(hard):
        law = parse_law(t)
        k = key(law)
        if k in train_keys:
            st, tg = "a clause program certified by the lab's symbolic generator in phase 6 is in the LoRA training rows", False
        elif k in seen and not seen[k].startswith("H"):
            st, tg = f"same duality class as order-five entry {seen[k]}", False
        elif not D.x_ok(law):
            st, tg = "not of the clause-channel shape", False
        else:
            st, tg = "admissible and unresolved in the ALPS release of 2026-08-16 (hard tier); later records not checked", True
        entries.append({"id": f"H{i:04d}", "source": "ALPS hard tier", "law": show_law(law), "status": st, "target": tg,
                        "ops": len(C.internal_nodes(law[1]))})
        seen.setdefault(k, f"H{i:04d}")
    out = {"frozen_at": now(), "rule": "law texts and status only; no witness, certificate or construction was read",
           "sources": {"order5": f"lab record5 ({record5.SNAPSHOT}) and record6 (status snapshot 2026-11-09)",
                       "alps": {"repo": san["source"], "commit": "e831af76da026edfa1697c970aeebb8098507b6d", "corpus_sha256": san["corpus_sha256"]}},
           "counts": {"entries": len(entries), "targets": sum(e["target"] for e in entries),
                      "order5_entries": sum(1 for e in entries if e["id"].startswith("E")),
                      "order5_targets": sum(1 for e in entries if e["id"].startswith("E") and e["target"]),
                      "order5_open_everywhere": [e["id"] for e in entries if e["status"].startswith("OPEN")],
                      "alps_entries": sum(1 for e in entries if e["id"].startswith("H")),
                      "alps_targets": sum(1 for e in entries if e["id"].startswith("H") and e["target"]),
                      "alps_in_training_rows": [e["id"] for e in entries if "training rows" in e["status"]]},
           "entries": entries}
    LIST_F.write_text(json.dumps(out, indent=0))
    print(json.dumps(out["counts"]))
    print("frozen at", out["frozen_at"], "sha256", sha(LIST_F))


def open_list() -> dict:
    return json.loads(LIST_F.read_text())


def targets(part) -> list:
    es = [e for e in open_list()["entries"] if e["target"]]
    return [e for e in es if e["id"].startswith("E" if part == "order5" else "H")]


# ------------------------------------------------------------------ sampling (GPU); provenance before any check
def cmd_sample(a):
    from src import ret7 as R
    from src.clausearm6 import DSL_CHARS, prompt_clause
    OUT.mkdir(exist_ok=True)
    es = targets(a.part)
    if a.part == "alps":
        es = es[a.start:a.start + a.count]
    name = a.batch or (f"{a.name}_order5_k{a.k}_s{a.seed}" if a.part == "order5" else f"{a.name}_alps_{a.start:05d}_{a.start + len(es):05d}_k{a.k}_s{a.seed}")
    tf = OUT / f"{name}.texts.json"
    shots = [tuple(x) for x in json.loads(Path("specs6/clause_shots.json").read_text())]
    prov = json.loads(tf.read_text()) if tf.exists() else {
        "batch": name, "part": a.part, "arm": a.name, "model": a.model, "adapter": a.adapter,
        "adapter_sha256": sha(Path(a.adapter) / "lora.pt") if a.adapter else None, "seed": a.seed, "k": a.k, "T": 1.0, "top_p": 0.95,
        "max_new": 96, "prompt": "p6clause-v1", "shots": shots, "open_list_sha256": sha(LIST_F), "started": now(), "gen_secs": 0.0, "texts": {}}
    todo = [e for e in es if e["id"] not in prov["texts"]]
    log(f"hunt sample {name}: {len(todo)} entries to sample of {len(es)}")
    if not todo:
        return
    if not R.on_ac():
        log("on battery: stop")
        sys.exit(2)
    from src import qwen5
    m = qwen5.load(a.model, a.adapter)
    for i in range(0, len(todo), a.chunk):
        chunk = todo[i:i + a.chunk]
        t0 = time.time()
        prompts = [prompt_clause(e["law"], shots) for e in chunk]
        outs = qwen5.generate(m, prompts, a.k, T=1.0, top_p=0.95, max_new=96, seed=a.seed, alphabet=DSL_CHARS, budget=20000)
        for e, o in zip(chunk, outs):
            prov["texts"][e["id"]] = list(o)
        prov["gen_secs"] = round(prov["gen_secs"] + time.time() - t0, 1)
        prov["last_written"] = now()
        tf.write_text(json.dumps(prov))                        # provenance on disk before any checker sees a sample
        log(f"  {len(prov['texts'])}/{len(es)} entries sampled, {prov['gen_secs']:.0f}s of generation")
        if not R.on_ac():
            log("on battery: stop (resumable)")
            sys.exit(2)
    prov["finished"] = now()
    tf.write_text(json.dumps(prov))


# ------------------------------------------------------------------ checking (CPU), hits, serendipity
def ser_job(args):
    """one certified program against one open entry: cheap concrete tests first, the exact checker only if they pass."""
    oid, otext, prog_text = args
    law = parse_law(otext)
    try:
        prog = D.parse_program(prog_text, D.nvars(law))
        if C.semantic_test(law, prog, trials=4)[1] or C.semantic_test(law, prog, trials=40, seed=1)[1]:
            return oid, False
        return oid, bool(C.check_law(law, prog, max_branches=MB)[0])
    except Exception:
        return oid, False


def hunt_check_job(args):
    name, law_text, k, mb = args
    law = parse_law(law_text)
    try:
        ok = bool(C.check_law(law, D.parse_program(k, D.nvars(law)), max_branches=mb)[0])
    except Exception as e:                       # a proposal the checker cannot process is simply not accepted
        return name, k, False, type(e).__name__
    return name, k, ok, None


def cmd_check(a):
    """--mb sets the checker's branch limit (default 20000). A lower limit is a faster first pass: it can only miss
    a certificate, never accept a wrong one; a later pass with a higher limit re-checks what the lower one rejected."""
    tf = OUT / f"{a.batch}.texts.json"
    prov = json.loads(tf.read_text())
    ol = open_list()
    by_id = {e["id"]: e for e in ol["entries"]}
    cf = OUT / f"{a.batch}.checks.jsonl"
    cache = {}
    if cf.exists():
        for l in cf.read_text().splitlines():
            r = json.loads(l)
            old = cache.get((r["law"], r["program"]))
            if old is None or r["ok"] or r.get("mb", MB) >= old.get("mb", MB):
                cache[(r["law"], r["program"])] = r
    per = {i: L.distinct_programs(by_id[i]["law"], t) for i, t in prov["texts"].items()}
    need = lambda i, k: (i, k) not in cache or (not cache[(i, k)]["ok"] and cache[(i, k)].get("mb", MB) < a.mb)
    jobs = [(i, by_id[i]["law"], k, a.mb) for i in per for k in per[i][1] if need(i, k)]
    log(f"hunt check {a.batch} (branch limit {a.mb}): {len(jobs)} programs to check ({sum(len(p[1]) for p in per.values())} distinct, {len(per)} entries)")
    t1 = time.time()
    with mp.get_context("spawn").Pool(a.workers) as pool, cf.open("a") as fh:
        for j, (n, k, ok, err) in enumerate(pool.imap_unordered(hunt_check_job, jobs, chunksize=4)):
            r = {"law": n, "program": k, "ok": ok, "err": err, "mb": a.mb}
            cache[(n, k)] = r
            fh.write(json.dumps(r) + "\n")
            if ok:
                fh.flush()
                log("CHECKER-CERTIFIED", n, k)
            if j % 2000 == 0:
                fh.flush()
                log(f"  checked {j + 1}/{len(jobs)} {time.time() - t1:.0f}s")
    known = set()
    if HITS_F.exists():
        known = {(json.loads(l)["id"], json.loads(l)["program"]) for l in HITS_F.read_text().splitlines()}
    new_hits, res = [], {}
    for i, (parsed, progs) in per.items():
        oks = [k for k in progs if cache[(i, k)]["ok"]]
        res[i] = {"samples": len(prov["texts"][i]), "parsed": parsed, "distinct": len(progs), "certified": len(oks),
                  "first_call": (progs.index(oks[0]) + 1) if oks else None}
        law = parse_law(by_id[i]["law"])
        for k in oks[:3]:                                      # at most three distinct certified programs per entry are kept
            if (i, k) in known:
                continue
            ok_, bad_, _ = C.semantic_test(law, D.parse_program(k, D.nvars(law)), trials=200)
            h = {"id": i, "law": by_id[i]["law"], "status_in_frozen_list": by_id[i]["status"], "program": k,
                 "distinct_index": progs.index(k) + 1, "batch": a.batch, "arm": prov["arm"], "model": prov["model"],
                 "adapter_sha256": prov["adapter_sha256"], "sampled": prov.get("last_written"), "checked_at": now(),
                 "concrete_ok_bad": [ok_, bad_], "lean_certificate": None}
            new_hits.append(h)
    with HITS_F.open("a") as fh:
        for h in new_hits:
            fh.write(json.dumps(h) + "\n")
    (OUT / f"{a.batch}.results.json").write_text(json.dumps(
        {"batch": a.batch, "checked_at": now(), "check_secs": round(time.time() - t1, 1), "max_branches": a.mb, "gen_secs": prov["gen_secs"],
         "entries": len(per), "entries_with_certified_program": sum(1 for r in res.values() if r["certified"]),
         "samples": sum(r["samples"] for r in res.values()), "parsed": sum(r["parsed"] for r in res.values()),
         "checker_calls": sum(r["distinct"] for r in res.values()), "results": res}, indent=0))
    log(f"hunt check {a.batch}: {sum(1 for r in res.values() if r['certified'])} of {len(per)} entries have a checker-certified program; "
        f"{len(new_hits)} new hit records")
    # ---- serendipity channel: every new certified structure against the whole frozen list
    done = set()
    if SER_F.exists():
        done = {(json.loads(l)["from"], json.loads(l)["program"]) for l in SER_F.read_text().splitlines()}
    t2 = time.time()
    with mp.get_context("spawn").Pool(a.workers) as pool, SER_F.open("a") as fh:
        for h in new_hits:
            if (h["id"], h["program"]) in done:
                continue
            jobs = [(e["id"], e["law"], h["program"]) for e in ol["entries"] if e["id"] != h["id"]]
            also = [oid for oid, ok in pool.imap_unordered(ser_job, jobs, chunksize=64) if ok]
            fh.write(json.dumps({"from": h["id"], "program": h["program"], "also_satisfied_by": sorted(also), "checked_at": now()}) + "\n")
            fh.flush()
            if also:
                log("SERENDIPITY", h["id"], "program also certified for", also)
    log(f"serendipity pass over {len(new_hits)} structures: {time.time() - t2:.0f}s")
    # ---- every hit of this batch, before it is reported: Trace-Tree check (quarantined) and the ALPS judge
    if new_hits:
        cmd_postcheck(argparse.Namespace(count=10 ** 6, judge_timeout=30, workers=4, batch=a.batch))


# ------------------------------------------------------------------ after a hit: Trace-Tree check and ALPS judge
POST_F = OUT / "post.jsonl"
WSL_LAB = "/mnt/d/Claude/Project_LoRA/lab"
VARS = "xyzwuv"


def to_alps(t) -> str:
    return VARS[t] if isinstance(t, int) else "(" + to_alps(t[0]) + " ◇ " + to_alps(t[1]) + ")"


def alps_eq(l, r) -> str:
    strip = lambda s: s[1:-1] if s.startswith("(") else s
    return strip(to_alps(l)) + " = " + strip(to_alps(r))


def model_identities(law, prog, trials=24, seed=0) -> list:
    """identities between small terms (at most two operations, two variables) that hold on random trees in the
    lab's clause model; offered to the ALPS judge next to the law. The judge alone decides whether E is acceptable."""
    import random
    rng = random.Random(seed)
    cm = C.Concrete(prog)
    v = [0, 1]
    t1 = [(a, b) for a in v for b in v]
    terms = v + t1 + [(a, b) for a in t1 for b in v] + [(a, b) for a in v for b in t1]
    envs = [{i: C._rand_tree(rng, rng.randint(0, 3), ["a", "b", "c"]) for i in v} for _ in range(trials)]

    def ev(u, env):
        return env[u] if isinstance(u, int) else cm.op(ev(u[0], env), ev(u[1], env))
    groups = {}
    for t in terms:
        try:
            groups.setdefault(tuple(repr(ev(t, e)) for e in envs), []).append(t)
        except (RecursionError, ValueError):
            pass
    size = lambda t: 0 if isinstance(t, int) else 1 + size(t[0]) + size(t[1])
    out = []
    for g in groups.values():
        g = sorted(g, key=lambda t: (size(t), repr(t)))
        out += [alps_eq(t, g[0]) for t in g[1:]]
    return out[:12]


def cmd_postcheck(a):
    """every hit, before it is reported: (1) is the law settled in Trace-Tree's results (quarantined, blind check);
    (2) does the ALPS automated judge accept it (independent acceptor)."""
    import subprocess
    from tools import tt_check
    if not HITS_F.exists():
        print("no hits yet")
        return
    hits = [json.loads(l) for l in HITS_F.read_text().splitlines()]
    done = {json.loads(l)["id"] for l in POST_F.read_text().splitlines()} if POST_F.exists() else set()
    first = {}
    for h in hits:
        first.setdefault(h["id"], h)
    batch = getattr(a, "batch", None)
    todo = [h for i, h in first.items() if i not in done and (batch is None or h.get("batch") == batch)][:a.count]
    if not todo:
        print("every hit has been post-checked")
        return
    more = len(todo) > 40                                # in blocks of 40, so that the first verdicts are on disk early
    todo = todo[:40]
    tt = tt_check.TT()
    jobs = []
    for h in todo:
        law = parse_law(h["law"])
        prog = D.parse_program(h["program"], D.nvars(law))
        eq = alps_eq(law[0], law[1])
        cands = [["law_only", [eq]]]
        try:
            ids = model_identities(law, prog)
        except Exception:
            ids = []
        if ids:
            cands.append(["law_plus_model_identities", [eq] + ids])
        jobs.append({"id": h["id"], "law": eq, "candidates": cands})
    tagname = (batch or "all") + "_" + time.strftime("%H%M%S")
    jf, of = OUT / f"alps_jobs_{tagname}.json", OUT / f"alps_out_{tagname}.json"
    jf.write_text(json.dumps(jobs, ensure_ascii=False), encoding="utf-8")
    t0 = time.time()
    r = subprocess.run(["wsl", "-d", "Ubuntu", "--", "python3", f"{WSL_LAB}/tools/alps_judge.py", f"{WSL_LAB}/external/ALPS",
                        f"{WSL_LAB}/external/vampire_linux/vampire", f"{WSL_LAB}/runs7h/{jf.name}", f"{WSL_LAB}/runs7h/{of.name}",
                        str(a.judge_timeout), str(min(a.workers, 4))], capture_output=True, text=True)
    log("ALPS judge:", (r.stdout or r.stderr).strip()[-200:], f"{time.time() - t0:.0f}s")
    judged = {x["id"]: x for x in json.loads(of.read_text(encoding="utf-8"))["results"]} if of.exists() else {}
    with POST_F.open("a") as fh:
        for h in todo:
            j = judged.get(h["id"])
            rec = {"id": h["id"], "trace_tree": tt.verdict(h["law"]), "alps_judge_accepted": bool(j and j["accepted"]),
                   "alps_tries": j["tries"] if j else None, "alps_timeout_s": a.judge_timeout, "checked_at": now()}
            rec["label"] = ("lab checker + ALPS judge accepted" if rec["alps_judge_accepted"] else "lab checker accepted; ALPS judge did not certify")
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    post = [json.loads(l) for l in POST_F.read_text().splitlines()]
    print(f"post-checked {len(todo)} new hits; in all {len(post)}: Trace-Tree", dict(__import__('collections').Counter(p["trace_tree"] for p in post)),
          "| ALPS judge accepted", sum(p["alps_judge_accepted"] for p in post), "of", len(post), flush=True)
    if more:
        cmd_postcheck(a)


def cmd_status(a):
    ol = open_list()
    by_id = {e["id"]: e for e in ol["entries"]}
    print("open list frozen at", ol["frozen_at"], "sha256", sha(LIST_F), json.dumps({k: v for k, v in ol["counts"].items() if not isinstance(v, list)}))
    gen = samples = calls = 0
    for f in sorted(OUT.glob("*.results.json")):
        r = json.loads(f.read_text())
        gen, samples, calls = gen + r["gen_secs"], samples + r["samples"], calls + r["checker_calls"]
        print(f"  {r['batch']:44s} entries {r['entries']:5d}  with a certified program {r['entries_with_certified_program']:5d}  samples {r['samples']:7d}  "
              f"checker calls {r['checker_calls']:7d}  GPU {r['gen_secs'] / 60:5.1f} min  CPU-check {r['check_secs'] / 60:5.1f} min")
    pend = [f.name for f in OUT.glob("*.texts.json") if not (OUT / f.name.replace(".texts.json", ".results.json")).exists()]
    print(f"hunt totals: GPU {gen / 3600:.2f} h, samples {samples}, checker calls {calls}; batches sampled but not yet checked: {pend}")
    hits = [json.loads(l) for l in HITS_F.read_text().splitlines()] if HITS_F.exists() else []
    ids = sorted({h["id"] for h in hits})
    cat = {}
    for i in ids:
        s = by_id[i]["status"]
        c = "OPEN everywhere (order five)" if s.startswith("OPEN") else "order five, claimed in an unrefereed repository" if i.startswith("E") else "ALPS hard tier"
        cat.setdefault(c, []).append(i)
    print("entries with a checker-certified program, by status in the frozen list:", {c: len(v) for c, v in cat.items()})
    for c, v in cat.items():
        print(f"  {c}: {v[:24]}{' ...' if len(v) > 24 else ''}")
    print("Lean certificates:", sum(1 for h in hits if h.get("lean_certificate")), "of", len(ids), "entries")
    if POST_F.exists():
        post = {json.loads(l)["id"]: json.loads(l) for l in POST_F.read_text().splitlines()}
        import collections
        print(f"post-checked hits: {len(post)} of {len(ids)} | Trace-Tree:", dict(collections.Counter(p["trace_tree"] for p in post.values())),
              "| labels:", dict(collections.Counter(p["label"] for p in post.values())))
        for c, v in cat.items():
            print(f"  {c}: " + "; ".join(f"{i} [TT {post[i]['trace_tree']}, ALPS {'accepted' if post[i]['alps_judge_accepted'] else 'not certified'}]" for i in v[:12] if i in post))
    if SER_F.exists():
        ser = [json.loads(l) for l in SER_F.read_text().splitlines()]
        cross = [s for s in ser if s["also_satisfied_by"]]
        print(f"serendipity: {len(ser)} structures checked against the list; {len(cross)} also certified for another entry:",
              [(s["from"], s["also_satisfied_by"][:6]) for s in cross[:12]])


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["freeze", "sample", "check", "status", "postcheck"])
    ap.add_argument("--judge-timeout", type=int, default=30)
    ap.add_argument("--mb", type=int, default=MB)
    ap.add_argument("--part", default="order5", choices=["order5", "alps"])
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--chunk", type=int, default=16)
    ap.add_argument("--name", default="L2")
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--batch", default=None)
    ap.add_argument("--workers", type=int, default=10)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
