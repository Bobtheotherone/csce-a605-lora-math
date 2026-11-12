"""Phase 7, Stage 0: calibration ladder on Trace-Tree's 32 order-five classifications, clause channel.
Pre-registration: research/prereg/PHASE7_STAGE0_LADDER_PREREG.md (rule K1 is also in NOTEBOOK.md with a clock time).
Uses the frozen phase-6 engine (protected/phase6) and proposer prompt (src/clausearm6.py) unchanged. Run from lab/:
  python -m tools.ladder7 sym --mult 1|10                       symbolic stream, 128*mult checker calls per law (CPU)
  python -m tools.ladder7 llm --name L0 --model Qwen3-8B        untrained proposer, 128 samples per law (GPU, resumable)
  python -m tools.ladder7 llm --name L2 --model Qwen3-8B --adapter artifacts/phase7/L2c-8B
  python -m tools.ladder7 report                                 table, K1 -> research/stage0_ladder.json
Proposers only propose: clause6.check_law accepts."""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import sys
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, dual, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D

K = 128                      # checker calls (symbolic) or samples (LLM) per law
MB = 20000                   # check_law branch limit, the same for every arm
OUT = Path("runs7s0")


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def calib() -> dict:
    return {f"E{k}": record5.CANDIDATE_96[k] for k in record5.CALIBRATION_32}


# ------------------------------------------------------------------ extra units: ALPS proven-Austin laws (amendment S0-A1)
ALPS_F = OUT / "alps_sanitized.json"            # written by tools/alps_extract.py (law text and class id only)
UNITS_F = OUT / "units_alps.json"
MAX_ALPS_UNITS = 128


def cmd_units(a):
    """builds the ALPS unit list by the mechanical rule of amendment S0-A1; no arm is run and no answer is read."""
    import hashlib
    d = json.loads(ALPS_F.read_text())
    key = lambda L: str(class_key(L))
    train = json.loads(Path("runs6/sft/clause_rows.json").read_text())
    pf = Path("runs6/sft/clause_rows_patch.json")
    if pf.exists():
        train += json.loads(pf.read_text())
    shots = json.loads(Path("specs6/clause_shots.json").read_text())
    train_keys = {key(parse_law(r["law"])) for r in train} | {key(parse_law(s[0])) for s in shots}
    listed = {key(parse_law(s)) for s in record5.all_order5_listed().values()}
    by_class, bad = {}, 0
    for r in d["austin"]:
        try:
            L = parse_law(r["law"].replace("◇", "*"))
        except Exception:
            bad += 1
            continue
        by_class.setdefault(r["class_id"], []).append((r["rep"], L))
    parent = {c: c for c in by_class}                     # ALPS logical classes that share a duality class are one unit

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c
    owner = {}
    for c, v in by_class.items():
        for _, L in v:
            k = key(L)
            if k in owner:
                parent[find(c)] = find(owner[k])
            else:
                owner[k] = c
    groups = {}
    for c in by_class:
        groups.setdefault(find(c), []).append(c)
    units, excl = [], {"in_training_rows_or_shots": 0, "order5_listed": 0, "not_clause_shape": 0}
    for g in groups.values():
        cid = min(g)
        laws = [L for c in g for _, L in by_class[c]]
        keys = {key(L) for L in laws}
        rep = next((L for r_, L in by_class[cid] if r_), by_class[cid][0][1])
        if keys & train_keys:
            excl["in_training_rows_or_shots"] += 1
        elif keys & listed:
            excl["order5_listed"] += 1
        elif not (D.x_ok(rep) and D.x_ok(dual(rep))):
            excl["not_clause_shape"] += 1
        else:
            units.append({"unit": f"A{cid}", "alps_classes": sorted(g), "n_member_laws": len(laws),
                          "order": len(C.internal_nodes(rep[1])),
                          "laws": {f"A{cid}": show_law(rep), f"A{cid}d": show_law(dual(rep))}})
    units.sort(key=lambda u: hashlib.sha256(("s0|alps|" + u["laws"][u["unit"]]).encode()).hexdigest())
    eligible = len(units)
    units = units[:MAX_ALPS_UNITS]
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "source": d["source"], "corpus_sha256": d["corpus_sha256"],
           "alps_austin_laws": len(d["austin"]), "alps_classes": len(by_class), "unparsed": bad, "merged_units": len(groups),
           "excluded": excl, "eligible_units": eligible, "cap": MAX_ALPS_UNITS, "units": units}
    UNITS_F.write_text(json.dumps(out, indent=1))
    orders = {}
    for u in units:
        orders[u["order"]] = orders.get(u["order"], 0) + 1
    print(json.dumps({k: v for k, v in out.items() if k != "units"}))
    print("units used:", len(units), "| by order (number of operations):", dict(sorted(orders.items())))


def alps_units() -> list:
    return json.loads(UNITS_F.read_text())["units"] if UNITS_F.exists() else []


def law_set(name) -> dict:
    al = {n: t for u in alps_units() for n, t in u["laws"].items()}
    return calib() if name == "tt32" else al if name == "alps" else {**calib(), **al}


# ------------------------------------------------------------------ symbolic arm
def sym_job(args):
    name, text, budget = args
    L0 = parse_law(text)
    out = {"law": name, "certified": None, "calls": 0}
    t0 = time.time()

    def done(arm, variant, prog):
        out["certified"] = {"arm": arm, "variant": show_law(variant), "program": D.show_program(prog, D.nvars(variant)),
                            "calls": out["calls"], "concrete": list(C.semantic_test(variant, prog, trials=200)[:2])}
    for variant, prog, note in D.symbolic_candidates(L0, with_dual=True, gen_limit=20):
        if out["calls"] >= budget:
            break
        out["calls"] += 1
        if C.check_law(variant, prog, max_branches=MB)[0]:
            done("S-" + note.split(":")[1], variant, prog)
            break
    if out["certified"] is None and budget > K:              # reach audit only: greedy patching (tools/symbase6.py)
        for L in (L0, dual(L0)):
            for wp in (True, False):
                for c in D.masks(L):
                    if out["certified"] is not None or out["calls"] >= budget:
                        break
                    prog, calls = D.patch_program(L, [c], max_extra=2, with_premises=wp)
                    out["calls"] += calls
                    if prog:
                        done("S-patch", L, prog)
    out["secs"] = round(time.time() - t0, 1)
    return out


def cmd_sym(a):
    OUT.mkdir(exist_ok=True)
    f = OUT / (f"sym_x{a.mult}.json" if a.set == "tt32" else f"sym_x{a.mult}_{a.set}.json")
    jobs = [(n, t, K * a.mult) for n, t in law_set(a.set).items()]
    t0 = time.time()
    res = []
    with mp.get_context("spawn").Pool(a.workers) as pool:
        for r in pool.imap_unordered(sym_job, jobs):
            res.append(r)
            log("sym", r["law"], "calls", r["calls"], "secs", r["secs"], (r["certified"] or {}).get("arm"))
    res.sort(key=lambda r: r["law"])
    f.write_text(json.dumps({"arm": f"S-sym x{a.mult}", "budget_per_law": K * a.mult, "max_branches": MB,
                             "secs": round(time.time() - t0, 1), "results": res}, indent=1))
    log(sum(1 for r in res if r["certified"]), "of", len(res), "laws certified")


# ------------------------------------------------------------------ LLM arms
def distinct_programs(law_text, texts):
    """distinct parsed programs in sampling order (canonical text), and the number of samples that parsed."""
    law = parse_law(law_text)
    nv = D.nvars(law)
    seen, progs, parsed = set(), [], 0
    for tx in texts:
        try:
            prog = D.parse_program(tx, nv)
        except (D.ParseError, IndexError, RecursionError):
            continue
        parsed += 1
        key = D.show_program(prog, nv)
        if key not in seen:
            seen.add(key)
            progs.append(key)
    return parsed, progs


def check_job(args):
    name, law_text, key = args
    law = parse_law(law_text)
    try:
        ok = bool(C.check_law(law, D.parse_program(key, D.nvars(law)), max_branches=MB)[0])
    except Exception as e:                       # a proposal the checker cannot process is simply not accepted
        return name, key, False, type(e).__name__
    return name, key, ok, None


def cmd_llm(a):
    from src import ret7 as R
    from src.clausearm6 import DSL_CHARS, prompt_clause
    OUT.mkdir(exist_ok=True)
    laws = law_set("all")                        # the 32 calibration laws and the ALPS units (amendment S0-A1)
    names = list(laws)
    shots = [tuple(x) for x in json.loads(Path("specs6/clause_shots.json").read_text())]
    tf = OUT / f"{a.name}_s{a.seed}.texts.json"
    texts = json.loads(tf.read_text()) if tf.exists() else {}
    todo = [n for n in names if n not in texts]
    t0 = time.time()
    if todo:
        if not R.on_ac():
            log("on battery: stop")
            sys.exit(2)
        from src import qwen5
        m = qwen5.load(a.model, a.adapter)
        for i in range(0, len(todo), 8):
            chunk = todo[i:i + 8]
            prompts = [prompt_clause(show_law(parse_law(laws[n])), shots) for n in chunk]
            outs = qwen5.generate(m, prompts, K, T=1.0, top_p=0.95, max_new=96, seed=a.seed, alphabet=DSL_CHARS, budget=20000)
            for n, o in zip(chunk, outs):
                texts[n] = list(o)
            tf.write_text(json.dumps(texts))
            log(a.name, f"sampled {len(texts)}/{len(names)} laws", f"{time.time() - t0:.0f}s")
        del m
    gen_s = round(time.time() - t0, 1)
    if a.gen_only:                               # sampling only: the checks run in a second, CPU-only invocation
        log(a.name, "sampling done; checks not run in this invocation")
        return
    cf = OUT / f"{a.name}_s{a.seed}.checks.jsonl"
    cache = {}
    if cf.exists():
        for l in cf.read_text().splitlines():
            r = json.loads(l)
            cache[(r["law"], r["program"])] = r
    per = {n: distinct_programs(laws[n], texts[n]) for n in names}
    jobs = [(n, laws[n], key) for n in names for key in per[n][1] if (n, key) not in cache]
    log(a.name, f"{len(jobs)} programs to check ({sum(len(p[1]) for p in per.values())} distinct in all)")
    t1 = time.time()
    with mp.get_context("spawn").Pool(a.workers) as pool, cf.open("a") as fh:
        for j, (n, key, ok, err) in enumerate(pool.imap_unordered(check_job, jobs, chunksize=2)):
            r = {"law": n, "program": key, "ok": ok, "err": err}
            cache[(n, key)] = r
            fh.write(json.dumps(r) + "\n")
            if ok:
                log("CERTIFIED", n, key)
            if j % 200 == 0:
                fh.flush()
                log(a.name, f"checked {j + 1}/{len(jobs)}", f"{time.time() - t1:.0f}s")
    res = []
    for n in names:
        parsed, progs = per[n]
        oks = [cache[(n, k)]["ok"] for k in progs]
        first = oks.index(True) + 1 if any(oks) else None
        cert = None
        if first:
            law = parse_law(laws[n])
            cert = {"program": progs[first - 1], "calls": first, "n_certified": int(sum(oks)),
                    "concrete": list(C.semantic_test(law, D.parse_program(progs[first - 1], D.nvars(law)), trials=200)[:2])}
        res.append({"law": n, "samples": len(texts[n]), "parsed": parsed, "distinct": len(progs), "calls": len(progs),
                    "errors": int(sum(1 for k in progs if cache[(n, k)]["err"])), "certified": cert})
    (OUT / f"{a.name}_s{a.seed}.json").write_text(json.dumps(
        {"arm": a.name, "model": a.model, "adapter": a.adapter, "seed": a.seed, "k": K, "max_branches": MB, "shots": shots,
         "gen_secs": gen_s, "check_secs": round(time.time() - t1, 1), "results": res}, indent=1))
    log(a.name, sum(1 for r in res if r["certified"]), "of", len(res), "laws certified; parse rate",
        round(sum(r["parsed"] for r in res) / max(1, sum(r["samples"] for r in res)), 3),
        "distinct per law", round(sum(r["distinct"] for r in res) / len(res), 1))


# ------------------------------------------------------------------ amendment S0-A2: distance, retrieval arm, flags
FLAGS_F, STRATA_F = OUT / "unit_flags.json", OUT / "unit_strata.json"
ETP_PRIMARY, ETP_SECONDARY = "a91a9022", "28496782"      # last ETP commits before the revision in use / the model repo


def all_units() -> list:
    """the 144 units: [{unit, source, members: {name: law text}}]."""
    tt = calib()
    cls = {n: str(class_key(parse_law(t))) for n, t in tt.items()}
    units = []
    for c in sorted(set(cls.values()), key=lambda c: sorted(n for n in cls if cls[n] == c)[0]):
        mem = sorted(n for n in cls if cls[n] == c)
        units.append({"unit": "/".join(mem), "source": "TT32", "members": {n: tt[n] for n in mem},
                      "tt_new": bool({int(n[1:]) for n in mem} & set(record5.TT_NEW_28))})
    for u in alps_units():
        units.append({"unit": u["unit"], "source": "ALPS", "members": dict(u["laws"]), "tt_new": None, "order": u["order"],
                      "alps_classes": u["alps_classes"]})
    return units


def train_rows() -> list:
    rows = json.loads(Path("runs6/sft/clause_rows.json").read_text())
    pf = Path("runs6/sft/clause_rows_patch.json")
    if pf.exists():
        rows += json.loads(pf.read_text())
    return rows


def train_law_texts() -> list:
    shots = json.loads(Path("specs6/clause_shots.json").read_text())
    return sorted({r["law"] for r in train_rows()} | {s[0] for s in shots})


def canon_tokens(law) -> tuple:
    """prefix string of the right-hand side; variables numbered by first occurrence, the left-hand variable is 0."""
    idx, out = {law[0]: 0}, []

    def walk(u):
        if isinstance(u, int):
            if u not in idx:
                idx[u] = len(idx)
            out.append(idx[u])
        else:
            out.append("*")
            walk(u[0])
            walk(u[1])
    walk(law[1])
    return tuple(out)


def lev(a, b) -> int:
    prev = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        cur = [i]
        for j, y in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (x != y)))
        prev = cur
    return prev[-1]


def law_dist(A, B) -> int:
    """canonical distance: edit distance between the canonical prefix strings, minimised over duality."""
    ca, cb = (canon_tokens(A), canon_tokens(dual(A))), (canon_tokens(B), canon_tokens(dual(B)))
    return min(lev(x, y) for x in ca for y in cb)


def cmd_strata(a):
    """distance of every unit to the nearest L2 training law (or in-context example) and its tercile stratum."""
    T = [parse_law(t) for t in train_law_texts()]
    units = all_units()
    d = {u["unit"]: min(law_dist(parse_law(t), S) for t in u["members"].values() for S in T) for u in units}
    vals = sorted(d.values())
    n = len(vals)
    c1, c2 = vals[-(-n // 3) - 1], vals[-(-2 * n // 3) - 1]
    strat = {k: ("near" if v <= c1 else "mid" if v <= c2 else "far") for k, v in d.items()}
    hist = {}
    for v in vals:
        hist[v] = hist.get(v, 0) + 1
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "n_training_laws": len(T), "rule": "terciles of the distance over all units; ties go to the nearer stratum",
           "cut_near": c1, "cut_mid": c2, "histogram": hist, "d_train": d, "stratum": strat,
           "sizes": {s: sum(1 for x in strat.values() if x == s) for s in ("near", "mid", "far")}}
    STRATA_F.write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k not in ("d_train", "stratum")}))
    for src in ("TT32", "ALPS"):
        dd = [d[u["unit"]] for u in units if u["source"] == src]
        print(src, "units", len(dd), "distance min/median/max", min(dd), sorted(dd)[len(dd) // 2], max(dd),
              "strata", {s: sum(1 for u in units if u["source"] == src and strat[u["unit"]] == s) for s in ("near", "mid", "far")})


_NN = {}


def _nn_data():
    if not _NN:
        rows = []
        for r in train_rows():
            S = parse_law(r["law"])
            n = len(C.internal_nodes(S[1])) - 1
            mask = None
            if " ; " not in r["program"]:
                from itertools import combinations
                for size in range(0, n + 1):
                    for m in combinations(range(n), size):
                        if D.show_program([C.mask_clause(S, set(m))], D.nvars(S)) == r["program"]:
                            mask = m
                            break
                    if mask is not None:
                        break
            rows.append((S, r["program"], mask))
        _NN["rows"] = rows
    return _NN["rows"]


def nn_job(args):
    """retrieval control: programs of the nearest training laws, transferred by mask index or copied verbatim."""
    name, text, budget = args
    rows = _nn_data()
    T = parse_law(text)
    variants = [T, dual(T)]
    order = sorted(range(len(rows)), key=lambda i: (law_dist(T, rows[i][0]), i))
    out = {"law": name, "certified": None, "calls": 0, "nearest_distance": law_dist(T, rows[order[0]][0])}
    t0, seen = time.time(), set()
    for i in order:
        S, P, mask = rows[i]
        cands = []
        if mask is not None:
            for V in variants:
                if (max(mask) if mask else -1) < len(C.internal_nodes(V[1])) - 1:
                    cands.append((V, [C.mask_clause(V, set(mask))], "mask"))
        for V in variants:
            try:
                cands.append((V, D.parse_program(P, D.nvars(V)), "verbatim"))
            except (D.ParseError, IndexError, RecursionError):
                pass
        for V, prog, how in cands:
            try:
                key = (show_law(V), D.show_program(prog, D.nvars(V)))
            except Exception:
                continue
            if key in seen:
                continue
            seen.add(key)
            out["calls"] += 1
            try:
                ok = C.check_law(V, prog, max_branches=MB)[0]
            except Exception:
                ok = False
            if ok:
                out["certified"] = {"arm": "S-nn-" + how, "variant": key[0], "program": key[1], "calls": out["calls"],
                                    "neighbour_distance": law_dist(T, S), "concrete": list(C.semantic_test(V, prog, trials=200)[:2])}
                break
            if out["calls"] >= budget:
                break
        if out["certified"] is not None or out["calls"] >= budget:
            break
    out["secs"] = round(time.time() - t0, 1)
    return out


def cmd_nn(a):
    OUT.mkdir(exist_ok=True)
    jobs = [(n, t, K) for n, t in law_set("all").items()]
    t0, res = time.time(), []
    with mp.get_context("spawn").Pool(a.workers) as pool:
        for r in pool.imap_unordered(nn_job, jobs):
            res.append(r)
            log("nn", r["law"], "calls", r["calls"], "secs", r["secs"], (r["certified"] or {}).get("arm"))
    res.sort(key=lambda r: r["law"])
    (OUT / "nn_x1.json").write_text(json.dumps({"arm": "S-nn", "budget_per_law": K, "max_branches": MB,
                                                "n_training_rows": len(_nn_data()), "secs": round(time.time() - t0, 1), "results": res}, indent=1))
    log(sum(1 for r in res if r["certified"]), "of", len(res), "laws certified")


def _match(p, t, s) -> bool:
    if isinstance(p, int):
        if p in s:
            return s[p] == t
        s[p] = t
        return True
    return (not isinstance(t, int)) and _match(p[0], t[0], s) and _match(p[1], t[1], s)


def is_instance(U, P) -> bool:
    """U is P under a substitution of P's variables by terms (then every model of P is a model of U)."""
    return any(_match(Q[1], U[1], {Q[0]: U[0]}) for Q in (P, dual(P)))


def cmd_flags(a):
    """what was public in the ETP repository before Qwen3-8B: law texts only (tools/etp_scan.py output)."""
    key = lambda L: str(class_key(L))
    known = {n: parse_law(s) for n, s in record5.KNOWN_AUSTIN_10.items()}
    cand = {**{n: parse_law(s) for n, s in record5.CANDIDATE_96.items()}, **{n: parse_law(s) for n, s in record5.UNKNOWN_FINITE_24.items()}}
    members = {}
    san = json.loads(ALPS_F.read_text())
    for u in all_units():
        if u["source"] == "TT32":
            members[u["unit"]] = [parse_law(t) for t in u["members"].values()]
        else:
            members[u["unit"]] = [parse_law(r["law"].replace("◇", "*")) for r in san["austin"] if r["class_id"] in u["alps_classes"]]
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "model_repo_created": "2025-04-27T03:42:21Z", "model_revision_in_use_modified": "2025-07-26T03:49:13Z",
           "scans": {}}
    for commit in (ETP_PRIMARY, ETP_SECONDARY):
        scan = json.loads((OUT / f"etp_{commit}.json").read_text(encoding="utf-8"))
        pre, bad = {}, 0
        for e in scan["equations"]:
            try:
                L = parse_law(e["eq"].replace("◇", "*"))
                assert isinstance(L[0], int) and not isinstance(L[1], int)
                pre[key(L)] = e
            except Exception:
                bad += 1
        pre_known = {n: L for n, L in known.items() if key(L) in pre}
        pre_cand = {n for n, L in cand.items() if key(L) in pre}
        special = {key(L) for L in known.values()} | {key(L) for L in cand.values()}
        flags = {}
        for unit, laws in members.items():
            ks = {key(L) for L in laws}
            f = {"austin_known_pre_release": bool(ks & {key(L) for L in pre_known.values()}),
                 "instance_of_known_austin_pre_release": any(is_instance(U, P) for U in laws for P in pre_known.values()),
                 "known_austin_is_instance_of_unit": any(is_instance(P, U) for U in laws for P in pre_known.values()),
                 "listed_open_candidate_pre_release": bool(ks & {key(cand[n]) for n in pre_cand}),
                 "text_elsewhere_pre_release": bool(ks & (set(pre) - special))}
            f["public_before_release"] = f["austin_known_pre_release"] or f["instance_of_known_austin_pre_release"]
            flags[unit] = f
        num = scan.get("numbers_in_austin_files", {})
        out["scans"][commit] = {"commit_time": scan["commit_time"], "equations_parsed": len(pre), "unparsed_or_other_shape": bad,
                                "known_austin_10_present": len(pre_known), "candidates_120_present": len(pre_cand),
                                "calibration_numbers_in_austin_files": sum(1 for v in num.values() if v),
                                "calibration_number_files": sorted({p for v in num.values() for p in v}),
                                "counts": {k: {s: sum(1 for u in all_units() if u["source"] == s and flags[u["unit"]][k]) for s in ("TT32", "ALPS")}
                                           for k in next(iter(flags.values()))},
                                "flags": flags}
    FLAGS_F.write_text(json.dumps(out, indent=1))
    for commit, s in out["scans"].items():
        print(commit, s["commit_time"], "| equations parsed", s["equations_parsed"], "| the ten known Austin laws present:", s["known_austin_10_present"],
              "| open candidates present:", s["candidates_120_present"], "of 120 | calibration numbers in Austin-mentioning files:",
              s["calibration_numbers_in_austin_files"], s["calibration_number_files"])
        print("   units flagged, by source:", json.dumps(s["counts"]))


# ------------------------------------------------------------------ report and K1
def k1_power_table(max_against=3) -> list:
    """smallest number of units on which the LLM arm alone must settle, for each number b of units that only the
    symbolic arm settles, so that the exact one-sided sign test gives p <= 0.05 (rule K1)."""
    from scipy.stats import binomtest
    out = []
    for b in range(max_against + 1):
        a = b + 1
        while binomtest(a, a + b, 0.5, alternative="greater").pvalue > 0.05:
            a += 1
        out.append({"only_symbolic": b, "only_llm_needed": a, "p": float(binomtest(a, a + b, 0.5, alternative="greater").pvalue)})
    return out


def cmd_report(a):
    """all units (16 calibration classes + ALPS units, amendment S0-A1); arms merged over their result files."""
    from scipy.stats import binomtest
    tt = calib()
    cls = {n: str(class_key(parse_law(t))) for n, t in tt.items()}
    new = {f"E{k}" for k in record5.TT_NEW_28}
    units = []
    for c in sorted(set(cls.values()), key=lambda c: sorted(n for n in cls if cls[n] == c)[0]):
        mem = sorted(n for n in cls if cls[n] == c)
        units.append({"unit": "/".join(mem), "source": "TT32", "members": mem, "tt_new": bool(set(mem) & new)})
    for u in alps_units():
        units.append({"unit": u["unit"], "source": "ALPS", "members": list(u["laws"]), "tt_new": None, "order": u["order"]})
    arms = {}
    for f in sorted(OUT.glob("*.json")):
        if f.name.endswith(".texts.json") or f.name in (UNITS_F.name, ALPS_F.name):
            continue
        d = json.loads(f.read_text())
        if "results" not in d:
            continue
        base = f.stem[:-5] if f.stem.endswith("_alps") else f.stem
        x = arms.setdefault(base, {"meta": {}, "by_law": {}})
        x["meta"][f.stem] = {k: v for k, v in d.items() if k != "results"}
        x["by_law"].update({r["law"]: r for r in d["results"]})
    names = sorted(arms, key=lambda n: (not n.startswith("sym"), n))
    table = []
    for u in units:
        row = {"unit": u["unit"], "source": u["source"], "tt_new": u["tt_new"]}
        for arm in names:
            bl = arms[arm]["by_law"]
            if not all(n in bl for n in u["members"]):
                row[arm] = "n/a"                                  # the arm has not been run on this unit
                continue
            certs = [bl[n]["certified"]["calls"] for n in u["members"] if bl[n]["certified"]]
            row[arm] = min(certs) if certs else None             # checker calls to the first certified program
        table.append(row)
    ok = lambda r, arm: r[arm] not in (None, "n/a")
    res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "k_per_law": K, "max_branches": MB,
           "n_units": {s: sum(1 for r in table if r["source"] == s) for s in ("TT32", "ALPS")}, "table": table,
           "settled": {arm: {s: [sum(1 for r in table if r["source"] == s and ok(r, arm)),
                                 sum(1 for r in table if r["source"] == s and r[arm] != "n/a")] for s in ("TT32", "ALPS")} for arm in names},
           "arms": {arm: x["meta"] for arm, x in arms.items()}, "per_arm": {}, "K1_power_table": k1_power_table()}
    for arm, x in arms.items():
        rs = list(x["by_law"].values())
        pa = {"laws": len(rs), "laws_certified": sum(1 for r in rs if r["certified"]), "checker_calls": sum(r["calls"] for r in rs)}
        if "samples" in rs[0]:
            pa.update(parse_rate=sum(r["parsed"] for r in rs) / max(1, sum(r["samples"] for r in rs)),
                      distinct_per_law=sum(r["distinct"] for r in rs) / len(rs))
        else:
            pa["by_component"] = {k: sum(1 for r in rs if r["certified"] and r["certified"]["arm"] == k)
                                  for k in sorted({r["certified"]["arm"] for r in rs if r["certified"]})}
        res["per_arm"][arm] = pa
    # ---- amendment S0-A2: strata by canonical distance to training, pre-release flags, two non-LLM arms
    strata = json.loads(STRATA_F.read_text()) if STRATA_F.exists() else None
    flags = json.loads(FLAGS_F.read_text())["scans"][ETP_PRIMARY]["flags"] if FLAGS_F.exists() else None
    for r in table:
        r["d_train"] = strata["d_train"][r["unit"]] if strata else None
        r["stratum"] = strata["stratum"][r["unit"]] if strata else None
        r["public_before_release"] = flags[r["unit"]]["public_before_release"] if flags else None
        r["listed_open_candidate"] = flags[r["unit"]]["listed_open_candidate_pre_release"] if flags else None
    NL = [x for x in ("sym_x1", "nn_x1") if x in arms]
    groups = {"all": lambda r: True, "TT32": lambda r: r["source"] == "TT32", "ALPS": lambda r: r["source"] == "ALPS"}
    if strata:
        groups.update({f"stratum {s}": (lambda r, s=s: r["stratum"] == s) for s in ("near", "mid", "far")})
        groups.update({f"distance {d}": (lambda r, d=d: r["d_train"] == d) for d in sorted({r["d_train"] for r in table})})
    if flags:
        groups.update({"public before release": lambda r: r["public_before_release"], "not public before release": lambda r: not r["public_before_release"]})

    def disc(L, S, rows):
        both = [r for r in rows if r[L] != "n/a" and r[S] != "n/a"]
        a_ = [r["unit"] for r in both if ok(r, L) and not ok(r, S)]
        b_ = [r["unit"] for r in both if ok(r, S) and not ok(r, L)]
        n = len(a_) + len(b_)
        p = float(binomtest(len(a_), n, 0.5, alternative="greater").pvalue) if n else 1.0
        return {"units": len(both), "a_only_first": len(a_), "b_only_second": len(b_), "p": p, "passed": bool(len(a_) > len(b_) and p <= 0.05),
                "only_first": a_, "only_second": b_}
    res["by_group"] = {g: {"units": sum(1 for r in table if f(r)),
                           "settled": {arm: [sum(1 for r in table if f(r) and ok(r, arm)), sum(1 for r in table if f(r) and r[arm] != "n/a")] for arm in names}}
                       for g, f in groups.items()}
    if NL:
        open_all = [r for r in table if all(r[x] is None for x in NL)]
        res["left_open_by_every_non_llm_arm_at_matched_budget"] = {
            "n": len(open_all), "units": [r["unit"] for r in open_all],
            "by_group": {g: sum(1 for r in open_all if f(r)) for g, f in groups.items()},
            "non_llm_arms": NL, "complete": all(all(r[x] != "n/a" for r in table) for x in NL)}
        if len(NL) == 2:
            res["nn_vs_sym"] = disc("nn_x1", "sym_x1", table)
    for L in [k for k in names if k.startswith("L")]:
        if not NL:
            continue
        cnt = {S: sum(1 for r in table if ok(r, S) and r[L] != "n/a") for S in NL}
        best = [S for S in NL if cnt[S] == max(cnt.values())]
        k1 = {"best_non_llm_arm": best, "against": {S: {g: disc(L, S, [r for r in table if f(r)]) for g, f in groups.items()} for S in NL}}
        k1["passed"] = all(k1["against"][S]["all"]["passed"] for S in best)
        k1["triggered"] = not k1["passed"]
        solo = [r for r in table if ok(r, L) and all(not ok(r, S) for S in NL) and all(r[S] != "n/a" for S in NL)]
        k1["units_only_this_arm"] = [{"unit": r["unit"], "stratum": r["stratum"], "d_train": r["d_train"], "public_before_release": r["public_before_release"]} for r in solo]
        k1["explained_by_proximity_or_publication"] = bool(solo) and (all(r["stratum"] == "near" for r in solo) or all(r["public_before_release"] for r in solo))
        if "sym_x10" in arms:
            k1["reach_audit_10x"] = {r["unit"]: (r["sym_x10"] if r["sym_x10"] != "n/a" else "not run") for r in solo}
        res.setdefault("K1", {})[L] = k1
    (Path("research") / "stage0_ladder.json").write_text(json.dumps(res, indent=1))
    show = lambda v: "-" if v is None else str(v)
    print(f"{'unit':16s}{'src':>6s}{'new':>5s}" + "".join(f"{n:>10s}" for n in names) + "    (checker calls to the first certified program; - = not settled)")
    for r in table:                                              # every calibration row; ALPS rows that are not 'all arms settle'
        if r["source"] == "TT32" or any(not ok(r, n) for n in names):
            print(f"{r['unit']:16s}{r['source']:>6s}{({True: 'yes', False: 'no', None: ''}[r['tt_new']]):>5s}" + "".join(f"{show(r[n]):>10s}" for n in names))
    print("ALPS units settled by every arm run on them (rows not printed):", sum(1 for r in table if r["source"] == "ALPS" and all(ok(r, n) for n in names)))
    print("settled [units settled, units run] by source:", json.dumps(res["settled"]))
    print("per arm:", json.dumps(res["per_arm"]))
    print("\nby group: units | settled [n settled, n run] per arm")
    for g, x in res["by_group"].items():
        print(f"  {g:28s}{x['units']:>5d}  " + "  ".join(f"{arm} {v[0]}/{v[1]}" for arm, v in x["settled"].items()))
    lo = res.get("left_open_by_every_non_llm_arm_at_matched_budget")
    if lo:
        print(f"\nleft open by every non-LLM arm at matched budget ({lo['non_llm_arms']}; complete: {lo['complete']}): {lo['n']} units", json.dumps(lo["by_group"]))
        print("  units:", lo["units"])
    if "nn_vs_sym" in res:
        x = res["nn_vs_sym"]
        print(f"retrieval arm against symbolic arm: only S-nn {x['a_only_first']}, only S-sym {x['b_only_second']}")
    print("K1 power table (units only the control settles -> units the LLM arm alone must settle):", json.dumps(res["K1_power_table"]))
    for L, k1 in res.get("K1", {}).items():
        print(f"\nK1 for {L}: best non-LLM arm {k1['best_non_llm_arm']}; PASSED: {k1['passed']}; explained by proximity or publication: {k1['explained_by_proximity_or_publication']}")
        for S, by in k1["against"].items():
            for g, x in by.items():
                print(f"  vs {S:7s} {g:28s} units {x['units']:>4d}  a (only {L}) {x['a_only_first']:>3d}  b (only {S}) {x['b_only_second']:>3d}  p {x['p']:.4f}")
        print("  units settled only by this arm:", json.dumps(k1["units_only_this_arm"]), "| 10x audit:", json.dumps(k1.get("reach_audit_10x")))


def _cmd_report_tt32_only(a):
    from scipy.stats import binomtest
    laws = calib()
    cls = {n: str(class_key(parse_law(t))) for n, t in laws.items()}
    new = {f"E{k}" for k in record5.TT_NEW_28}
    classes = sorted(set(cls.values()), key=lambda c: sorted(n for n in cls if cls[n] == c)[0])
    arms = {}
    for f in sorted(OUT.glob("*.json")):
        if f.name.endswith(".texts.json"):
            continue
        d = json.loads(f.read_text())
        arms[f.stem] = {"meta": {k: v for k, v in d.items() if k != "results"}, "by_law": {r["law"]: r for r in d["results"]}}
    table, settled = [], {arm: set() for arm in arms}
    for c in classes:
        members = sorted(n for n in cls if cls[n] == c)
        row = {"class": "/".join(members), "tt_new": bool(set(members) & new)}
        for arm, x in arms.items():
            certs = [(x["by_law"][n]["certified"]["calls"], n) for n in members if x["by_law"][n]["certified"]]
            row[arm] = min(certs)[0] if certs else None           # checker calls to the first certified program
            if certs:
                settled[arm].add(row["class"])
        table.append(row)
    res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "k_per_law": K, "max_branches": MB, "n_classes": len(classes),
           "n_new_classes": sum(r["tt_new"] for r in table), "table": table,
           "settled": {arm: len(s) for arm, s in settled.items()},
           "settled_new": {arm: sum(1 for r in table if r["tt_new"] and r["class"] in s) for arm, s in settled.items()},
           "arms": {arm: x["meta"] for arm, x in arms.items()}, "per_arm": {}}
    for arm, x in arms.items():
        rs = list(x["by_law"].values())
        if "samples" in rs[0]:
            res["per_arm"][arm] = {"laws_certified": sum(1 for r in rs if r["certified"]),
                                   "parse_rate": sum(r["parsed"] for r in rs) / max(1, sum(r["samples"] for r in rs)),
                                   "distinct_per_law": sum(r["distinct"] for r in rs) / len(rs),
                                   "checker_calls": sum(r["calls"] for r in rs)}
        else:
            res["per_arm"][arm] = {"laws_certified": sum(1 for r in rs if r["certified"]), "checker_calls": sum(r["calls"] for r in rs),
                                   "by_component": {k: sum(1 for r in rs if r["certified"] and r["certified"]["arm"] == k)
                                                    for k in sorted({r["certified"]["arm"] for r in rs if r["certified"]})}}
    S = "sym_x1"
    for L in [k for k in arms if k.startswith("L")]:
        if S not in arms:
            continue
        only_l, only_s = settled[L] - settled[S], settled[S] - settled[L]
        n = len(only_l) + len(only_s)
        p = float(binomtest(len(only_l), n, 0.5, alternative="greater").pvalue) if n else 1.0
        dd = len(settled[L]) - len(settled[S])
        res.setdefault("K1", {})[L] = {"D": dd, "only_llm": sorted(only_l), "only_symbolic": sorted(only_s), "sign_test_p": p,
                                       "triggered": not (dd > 0 and p <= 0.05)}
        if "sym_x10" in arms:
            res.setdefault("proposer_unique_vs_10x", {})[L] = sorted(settled[L] - settled["sym_x10"] - settled[S])
    (Path("research") / "stage0_ladder.json").write_text(json.dumps(res, indent=1))
    names = list(arms)
    print(f"{'class':16s}{'new':>5s}" + "".join(f"{n:>10s}" for n in names) + "    (checker calls to the first certified program; - = not settled)")
    for r in table:
        print(f"{r['class']:16s}{('yes' if r['tt_new'] else 'no'):>5s}" + "".join(f"{(str(r[n]) if r[n] is not None else '-'):>10s}" for n in names))
    print("settled classes:", res["settled"], "| of the", res["n_new_classes"], "new classes:", res["settled_new"])
    print("per arm:", json.dumps(res["per_arm"]))
    print("K1:", json.dumps(res.get("K1")), "| proposer-unique vs symbolic at 10x:", json.dumps(res.get("proposer_unique_vs_10x")))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["sym", "llm", "report", "units", "strata", "nn", "flags"])
    ap.add_argument("--set", default="tt32", choices=["tt32", "alps"])
    ap.add_argument("--mult", type=int, default=1)
    ap.add_argument("--name", default="L0")
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--gen-only", action="store_true")
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
