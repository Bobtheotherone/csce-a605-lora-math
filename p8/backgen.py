"""Phase 8: backward generation of HARD trivial laws with KNOWN lemma chains (generate the solution first, then a
problem that needs it).

Source: a non-target law A = 'x = T' that is trivial with a stored clean Vampire proof (runs8/data/proof_rows.json).
A syntactic operator turns A into a different law L = 'x = T2' (5 to 8 operations).  Two families:
  GEN  (L is more general than A; L |- A is ONE instantiation step, checked here by matching):
       gen_split   one occurrence of a repeated variable of T becomes a fresh variable
       gen_abs     a proper non-variable subterm of T becomes a fresh variable
  SPEC (A |- L holds by construction; L |- A is a real derivation that the prover has to find):
       inst_merge  a variable of T is identified with another variable of the law
       inst_prod   a variable v of T is replaced by v*v, v*f or f*v (f fresh)
       rewrite     one subterm of T is rewritten by a lemma of A's stored proof, in either direction
Nothing is believed syntactically: every L goes to the prover (clean strategy D10, see p8.tptp.CLEAN):
  P1  L |- A               (2 s)      the backward step
  D   L |- x = y  direct   (5 s)
  A   A |- x = y           (2 s)      re-measured in the same batch as D, under the same machine load
chain cost = secs(P1) + secs(A).  L is HARD when P1 and A succeed and (D fails at 5 s, or secs(D) >= 5 * chain cost).
For those, the chain lemmas (lemmas of the P1 proof, then A, then A's stored lemmas, ending in x = y) are written as
training rows in the prompt format of p8.steps8 (p8step-v1).

Every L passes: shape x = T with x in T, 5..8 operations, class key not in p8.common.firewall_keys(), not in the
phase-5 pools (all splits, keys only), not in runs8/alps_status.json (keys only), not a stored proof_rows law, not
one of the first 300 development laws of runs8/sets/dev.json.  Sources A that steps8.is_dev() holds out are skipped.

  python -m p8.backgen gen  [--n-sources 300] [--seed 0]     -> runs8/agents/backgen/candidates.json
  python -m p8.backgen p1   --round 1 [--n 60]               -> p1_r1.jsonl        (60 problems x 2 s, 2 workers)
  python -m p8.backgen p2   --round 1 [--chunk 0]            -> p2_r1_c0.jsonl     (<= 28 direct x 5 s + their A's)
  python -m p8.backgen rows                                  -> results.json, table.txt, hard_chains.json,
                                                                hard_rows.json, all_chains.json
No GPU, no target law.  Human-written machinery: the operators above; the prover decides everything else."""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
from collections import Counter, defaultdict

from protected.phase5.rewrite5 import match, replace, subst
from protected.phase5.terms5 import NAMES, canon, is_var, order, parse_law, show_law, size, variables
from p8 import common as K
from p8 import steps8 as S
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "backgen"
MIN_OPS, MAX_OPS = 5, 8
STRATEGY = "D10"
WORKERS = 2
GEN_OPS = ("gen_split", "gen_abs")
SPEC_OPS = ("inst_merge", "inst_prod", "rewrite")


# ------------------------------------------------------------------ syntax
def all_positions(t, path=()):
    """every position of t (variables included) with its subterm."""
    yield path, t
    if not is_var(t):
        yield from all_positions(t[0], path + (0,))
        yield from all_positions(t[1], path + (1,))


def shape_ok(law) -> bool:
    """the ALPS shape x = T with 5..8 operations; x must occur in T (otherwise the law collapses in one step)."""
    lhs, rhs = law
    return is_var(lhs) and not is_var(rhs) and MIN_OPS <= order(rhs) <= MAX_OPS and lhs in variables(rhs)


def instance_of(general, special) -> bool:
    """special = general.sigma for a substitution sigma (sides in the same order)."""
    return match((general[0], general[1]), (special[0], special[1]), {}) is not None


def _fresh(law) -> int:
    return max(variables(law[0]) | variables(law[1])) + 1


def gen_split(A):
    x, t = A
    f = _fresh(A)
    occ = defaultdict(list)
    for p, u in all_positions(t):
        if is_var(u):
            occ[u].append(p)
    out = []
    for v, ps in occ.items():
        if len(ps) + (v == x) < 2:
            continue
        for p in ps:
            out.append((canon(x, replace(t, p, f)), f"{NAMES[v]} at {''.join(map(str, p))} -> fresh"))
    return out


def gen_abs(A):
    x, t = A
    f = _fresh(A)
    return [(canon(x, replace(t, p, f)), f"subterm at {''.join(map(str, p))} -> fresh")
            for p, u in all_positions(t) if p and not is_var(u)]


def inst_merge(A):
    x, t = A
    vs = sorted(variables(t) | {x})
    return [(canon(x, subst(t, {v: u})), f"{NAMES[v]} := {NAMES[u]}") for v in vs if v != x for u in vs if u != v]


def inst_prod(A):
    x, t = A
    f = _fresh(A)
    out = []
    for v in sorted(variables(t) - {x}):
        for r, nm in (((v, v), "v*v"), ((v, f), "v*f"), ((f, v), "f*v")):
            out.append((canon(x, subst(t, {v: r})), f"{NAMES[v]} := {nm}"))
    return out


def rewrite(A, lemma_texts, max_factor=2.0):
    """one rewrite step of T by a lemma of A's stored proof (a consequence of A), in either direction."""
    x, t = A
    lim = max_factor * (1 + size(t))
    out = []
    for w in lemma_texts:
        if w == "x = y":
            continue
        l, r = parse_law(w)
        if size(l) + size(r) > lim:
            continue
        for a, b, d in ((l, r, "lr"), (r, l, "rl")):
            if is_var(a) or not variables(b) <= variables(a):
                continue
            for p, u in all_positions(t):
                if is_var(u):
                    continue
                th = match(a, u, {})
                if th is None:
                    continue
                t2 = replace(t, p, subst(b, th))
                if t2 != t:
                    out.append((canon(x, t2), f"at {''.join(map(str, p))} by [{w}] {d}"))
    return out


def candidates_of(A, lemma_texts) -> list:
    """[(op, L, detail)] for one source law, shape-filtered, with the direction that holds by construction checked."""
    out = []
    for op, fn in (("gen_split", gen_split), ("gen_abs", gen_abs), ("inst_merge", inst_merge), ("inst_prod", inst_prod)):
        for L, det in fn(A):
            if not shape_ok(L):
                continue
            if op in GEN_OPS:
                assert instance_of(L, A), (op, show_law(L), show_law(A))
            else:
                assert instance_of(A, L), (op, show_law(L), show_law(A))
            out.append((op, L, det))
    out += [("rewrite", L, det) for L, det in rewrite(A, lemma_texts) if shape_ok(L)]
    return out


# ------------------------------------------------------------------ filters
def exclusion_keys() -> dict:
    """class keys a generated law must not have, by reason (key comparison only; no law text leaves this function)."""
    ex = {"firewall": set(K.firewall_keys())}
    ex["pool5"] = {K.key(parse_law(r["law"])) for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json")
                   for r in json.loads((K.LAB / p).read_text())["laws"]}
    ex["alps"] = {K.key(parse_law(r["law"])) for r in json.loads((K.LAB / "runs8" / "alps_status.json").read_text())["rows"]}
    ex["proof_rows"] = {K.key(parse_law(r["law"])) for r in json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())}
    dev = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    ex["dev_lt300"] = set()
    for i, v in dev.items():
        if i < "L0300":
            ex["dev_lt300"].add(K.key(parse_law(v if isinstance(v, str) else v["law"])))
    return ex


def cid(law_text: str) -> str:
    return "B" + hashlib.sha1(law_text.encode()).hexdigest()[:10]


def generate(n_sources=300, seed=0, max_source_secs=0.5, ex=None, sources=None, seen=None, depth=1, min_source_secs=0.0):
    """sources: rows {law, lemmas, secs} with a known chain to x = y (default: the stored proofs).  With depth 2 the
    sources are laws this module generated and whose backward step the prover proved (all_chains.json)."""
    rows = json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text()) if sources is None else sources
    ex = exclusion_keys() if ex is None else ex
    src = [r for r in rows if min_source_secs <= r["secs"] <= max_source_secs and not S.is_dev(r["law"])]
    random.Random(seed).shuffle(src)
    src = src[:n_sources]
    counts, seen, cands = Counter(), set(seen or ()), []
    for r in src:
        A = parse_law(r["law"])
        assert K.key(A) not in ex["firewall"], "a source law is behind the firewall"
        for op, L, det in candidates_of(A, r["lemmas"]):
            counts[f"raw:{op}"] += 1
            k = K.key(L)
            why = next((n for n, s in ex.items() if k in s), None)
            if why:
                counts[f"excluded:{why}"] += 1
                continue
            if k in seen:
                counts["duplicate"] += 1
                continue
            seen.add(k)
            text = show_law(L)
            counts[f"kept:{op}"] += 1
            cands.append({"id": cid(text), "L": text, "A": r["law"], "op": op, "detail": det, "ops": order(L[1]),
                          "A_secs_stored": r["secs"], "L_is_dev": S.is_dev(text), "depth": depth})
    return src, cands, counts


# ------------------------------------------------------------------ commands
def _load_cands():
    return json.loads((OUT / "candidates.json").read_text())["cands"]


def _read_jsonl(p):
    return [json.loads(x) for x in p.read_text().splitlines() if x.strip()] if p.exists() else []


def cmd_gen(a):
    OUT.mkdir(parents=True, exist_ok=True)
    if a.from_chains:                                   # depth 2: one more backward step from proved depth-1 laws
        old = json.loads((OUT / "candidates.json").read_text())
        ch = json.loads((OUT / "all_chains.json").read_text())
        srcs = [{"law": c["law"], "lemmas": c["lemmas"], "secs": c["chain_secs"] or c["p1_secs"]} for c in ch
                if c["source"].split(":")[1] in (a.ops.split(",") if a.ops else SPEC_OPS) and c.get("depth", 1) == 1]
        seen = {K.key(parse_law(c["L"])) for c in old["cands"]}
        src, cands, counts = generate(a.n_sources, a.seed, sources=srcs, seen=seen, depth=2)
        ids = {c["id"] for c in old["cands"]}
        cands = [c for c in cands if c["id"] not in ids]
        old["cands"] += cands
        old.setdefault("depth2", []).append({"time": K.now(), "n_sources": len(src), "n_candidates": len(cands),
                                             "counts": dict(sorted(counts.items()))})
        (OUT / "candidates.json").write_text(json.dumps(old, indent=0))
        print(json.dumps(old["depth2"][-1], indent=1))
        return
    if a.append:                                        # more depth-1 candidates, e.g. from slower sources (--min-secs)
        old = json.loads((OUT / "candidates.json").read_text())
        seen = {K.key(parse_law(c["L"])) for c in old["cands"]}
        src, cands, counts = generate(a.n_sources, a.seed, max_source_secs=a.max_secs, min_source_secs=a.min_secs, seen=seen)
        ids = {c["id"] for c in old["cands"]}
        cands = [c for c in cands if c["id"] not in ids]
        old["cands"] += cands
        old.setdefault("appended", []).append({"time": K.now(), "seed": a.seed, "min_secs": a.min_secs, "max_secs": a.max_secs,
                                               "n_sources": len(src), "n_candidates": len(cands),
                                               "counts": dict(sorted(counts.items()))})
        (OUT / "candidates.json").write_text(json.dumps(old, indent=0))
        print(json.dumps(old["appended"][-1], indent=1))
        return
    src, cands, counts = generate(a.n_sources, a.seed)
    info = {"time": K.now(), "seed": a.seed, "n_sources": len(src), "max_source_secs": 0.5, "n_candidates": len(cands),
            "counts": dict(sorted(counts.items())), "proof_rows_sha256": K.sha_file(K.LAB / "runs8" / "data" / "proof_rows.json"),
            "cands": cands}
    (OUT / "candidates.json").write_text(json.dumps(info, indent=0))
    print(json.dumps({k: v for k, v in info.items() if k != "cands"}, indent=1))
    for op in GEN_OPS + SPEC_OPS:
        e = next((c for c in cands if c["op"] == op), None)
        if e:
            print(f"example {op}: A: {e['A']}  ->  L: {e['L']}   ({e['detail']})")


def cmd_p1(a):
    cands = _load_cands()
    done = set()
    for p in OUT.glob("p1_r*.sel.json"):
        if p.name != f"p1_r{a.round}.sel.json":
            done |= set(json.loads(p.read_text())["ids"])
    selp = OUT / f"p1_r{a.round}.sel.json"
    if selp.exists():
        ids = json.loads(selp.read_text())["ids"]
    else:
        by = defaultdict(list)
        for c in cands:
            if (c["id"] not in done and not c["L_is_dev"] and (not a.depth or c.get("depth", 1) == a.depth)
                    and c["A_secs_stored"] >= a.min_secs):
                by[c["op"]].append(c["id"])
        rng = random.Random(1000 + a.round)
        ops = [o for o in (a.ops.split(",") if a.ops else GEN_OPS + SPEC_OPS) if by[o]]
        for o in ops:
            rng.shuffle(by[o])
        ids = []
        while len(ids) < a.n and any(by[o] for o in ops):
            for o in ops:
                if by[o] and len(ids) < a.n:
                    ids.append(by[o].pop())
        selp.write_text(json.dumps({"time": K.now(), "round": a.round, "ids": ids}))
    cm = {c["id"]: c for c in cands}
    n = min(len(ids), 60)
    jobs = [{"id": i, "tptp": T.problem(parse_law(cm[i]["L"]), goal=parse_law(cm[i]["A"])), "args": T.CLEAN[STRATEGY],
             "timeout": min(a.timeout, 2)} for i in ids[:n]]
    res = T.run_batch(jobs, OUT / f"p1_r{a.round}.jsonl", WORKERS)
    c = Counter((cm[i]["op"], res[i]["status"]) for i in ids[:n] if i in res)
    print(K.now(), "P1 round", a.round, sorted(c.items()))


def cmd_p2(a):
    cm = {c["id"]: c for c in _load_cands()}
    p1 = {r["id"]: r for r in _read_jsonl(OUT / f"p1_r{a.round}.jsonl")}
    ok = sorted(i for i, r in p1.items() if r["status"] == "Theorem")
    part = ok[a.chunk * a.max:(a.chunk + 1) * a.max][:28]
    jobs, seenA = [], set()
    for i in part:
        jobs.append({"id": f"D|{i}", "tptp": T.problem(parse_law(cm[i]["L"])), "args": T.CLEAN[STRATEGY], "timeout": 5})
        ak = "A|" + cid(cm[i]["A"])
        if ak not in seenA:
            seenA.add(ak)
            jobs.append({"id": ak, "tptp": T.problem(parse_law(cm[i]["A"])), "args": T.CLEAN[STRATEGY], "timeout": 2})
    res = T.run_batch(jobs, OUT / f"p2_r{a.round}_c{a.chunk}.jsonl", WORKERS)
    print(K.now(), "P2 round", a.round, "chunk", a.chunk, "of", len(ok), "P1-proved:",
          sorted(Counter((k[0], r["status"]) for k, r in res.items()).items()))


def step_rows(chains) -> list:
    """training rows (prompt p8step-v1) from chains {law, lemmas}: the builder of p8.steps8_v2 with positional
    weights (reviewer's change, 2026-11-16: p8.steps8.build kept collapse-equivalent targets such as x*y = z, which
    are equivalent to x = y and useless as cuts; 82 of the 948 earlier rows).  Firewall asserted on every row."""
    from p8 import steps8_v2 as V2
    # leakage fix (2026-11-16): a chain whose law or source law A is in the phase-5 HARD development pool (it contains
    # runs8/sets/dev.json, the laws the arms are evaluated on) gives no rows (its lemmas would include A and A's proof),
    # and no lemma of such a class is a target or a context line
    pool = {K.key(parse_law(t)) for _, t in K.dev_laws("train", ("HARD",))}
    keep = [dict(c, lemmas=[w for w in c["lemmas"] if w == "x = y" or K.key(parse_law(w)) not in pool]) for c in chains
            if K.key(parse_law(c["law"])) not in pool and K.key(parse_law(c.get("via", c["law"]))) not in pool]
    rows = V2.dedup(V2.build_v2(keep, None, 0, "recent"))
    V2.assert_firewall(rows)
    return rows


_VT = re.compile(r"Time elapsed: ([\d.]+) s")


def vtime(rec) -> float:
    """the prover's own 'Time elapsed' (1 ms resolution; the driver's wall time is dominated by process start on a
    loaded machine: measured 0.11 s of wall time for 0.001 s of prover time).  Falls back to the wall time."""
    m = _VT.findall(rec.get("proof") or rec.get("tail") or "")
    return float(m[-1]) if m else float(rec["secs"])


def chain_lemmas(c, p1_proof, a_lemmas) -> list:
    """the known chain of L: lemmas of the proof of L |- A, then A, then the stored lemmas of A (ending in x = y).
    Reviewer's fix (2026-11-16): the chain ends at the first x = y.  When the proof of L |- A already derives x = y
    (L collapsed on the way to A; 8 of the 127 stored chains), the lemmas after it are not part of the chain."""
    out = []
    for w in [show_law(e) for e, _, _ in T.proof_lemmas(p1_proof)] + [c["A"]] + list(a_lemmas):
        if w not in out and w != c["L"]:
            out.append(w)
        if w == "x = y":
            break
    return out


def cmd_rows(a):
    cm = {c["id"]: c for c in _load_cands()}
    stored = {r["law"]: r["lemmas"] for r in json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())}
    p1, d, am = {}, {}, {}
    for p in sorted(OUT.glob("p1_r*.jsonl")):
        p1.update({r["id"]: r for r in _read_jsonl(p)})
    for p in sorted(OUT.glob("p2_r*_c*.jsonl")):
        for r in _read_jsonl(p):
            (d if r["id"].startswith("D|") else am)[r["id"][2:]] = r
    res, chains = [], []
    label = lambda c: c["op"] if c.get("depth", 1) == 1 else f"d{c['depth']}:{c['op']}"
    for i, r1 in sorted(p1.items(), key=lambda kv: (cm[kv[0]].get("depth", 1), kv[0])):   # depth 1 first: its chains feed depth 2
        c = cm[i]
        e = {"id": i, "op": label(c), "L": c["L"], "A": c["A"], "ops": c["ops"], "p1": r1["status"], "p1_secs": vtime(r1),
             "p1_wall": r1["secs"]}
        rd, ra = d.get(i), am.get(cid(c["A"]))
        if r1["status"] == "Theorem" and rd is not None and ra is not None:
            e.update(direct=rd["status"], direct_secs=vtime(rd), direct_wall=rd["secs"], A_status=ra["status"],
                     A_secs=vtime(ra), A_wall=ra["secs"])
            if ra["status"] == "Theorem":
                ch = round(e["p1_secs"] + e["A_secs"], 4)
                e["chain_secs"] = ch
                e["chain_wall"] = round(r1["secs"] + ra["secs"], 2)
                e["hard_fail"] = rd["status"] != "Theorem"
                e["hard_5x"] = rd["status"] == "Theorem" and e["direct_secs"] >= 5 * max(ch, 0.001)
                e["hard_5x_robust"] = e["hard_5x"] and e["direct_secs"] >= 0.1
                e["hard_5x_wall"] = rd["status"] == "Theorem" and rd["secs"] >= 5 * max(e["chain_wall"], 0.01)
        if r1["status"] == "Theorem" and c["A"] in stored:
            lem = chain_lemmas(c, r1.get("proof", ""), stored[c["A"]])
            stored.setdefault(c["L"], lem)
            chains.append({"law": c["L"], "source": f"backgen:{c['op']}", "depth": c.get("depth", 1), "via": c["A"],
                           "detail": c["detail"], "p1_secs": e["p1_secs"], "strategy": STRATEGY, "lemmas": lem,
                           "hard": bool(e.get("hard_fail") or e.get("hard_5x")), "direct": e.get("direct"),
                           "direct_secs": e.get("direct_secs"), "chain_secs": e.get("chain_secs")})
        res.append(e)
    gen = Counter(label(c) for c in cm.values())
    ops = GEN_OPS + SPEC_OPS + tuple(sorted(o for o in gen if o.startswith("d")))
    lines = [f"{'operator':<14}{'generated':>10}{'P1 tested':>10}{'P1 proved':>10}{'D tested':>9}{'D fails@5s':>11}{'>=5x':>6}"
             f"{'>=5x & D>=0.1s':>15}{'HARD':>6}"]
    tot = Counter()
    for o in ops + ("ALL",):
        rs = [e for e in res if o == "ALL" or e["op"] == o]
        row = {"generated": sum(gen.values()) if o == "ALL" else gen[o], "p1_tested": len(rs),
               "p1_proved": sum(e["p1"] == "Theorem" for e in rs), "d_tested": sum("chain_secs" in e for e in rs),
               "fail": sum(bool(e.get("hard_fail")) for e in rs), "x5": sum(bool(e.get("hard_5x")) for e in rs),
               "x5r": sum(bool(e.get("hard_5x_robust")) for e in rs)}
        row["hard"] = row["fail"] + row["x5"]
        tot[o] = row
        lines.append(f"{o:<14}{row['generated']:>10}{row['p1_tested']:>10}{row['p1_proved']:>10}{row['d_tested']:>9}"
                     f"{row['fail']:>11}{row['x5']:>6}{row['x5r']:>15}{row['hard']:>6}")
    hard = [c for c in chains if c["hard"]]
    bad = K.firewall_keys()
    for c in chains:
        assert K.key(parse_law(c["law"])) not in bad and K.key(parse_law(c["via"])) not in bad
        assert not S.is_dev(c["law"]), "a held-out law in the backgen chains"
    rows_hard, rows_all = step_rows(hard), step_rows(chains)
    (OUT / "results.json").write_text(json.dumps({"time": K.now(), "strategy": STRATEGY, "table": dict(tot), "rows": res}, indent=0))
    (OUT / "hard_chains.json").write_text(json.dumps(hard, indent=0))
    (OUT / "all_chains.json").write_text(json.dumps(chains, indent=0))
    (OUT / "hard_rows.json").write_text(json.dumps(rows_hard, indent=0))
    (OUT / "all_rows.json").write_text(json.dumps(rows_all, indent=0))
    lines.append(f"chains with P1 proved: {len(chains)} ({len(rows_all)} step rows); HARD chains: {len(hard)} "
                 f"({len(rows_hard)} step rows, prompt {S.PROMPT_ID}); written {K.now()}")
    for e in sorted((e for e in res if e.get("hard_fail") or e.get("hard_5x")), key=lambda e: -e.get("direct_secs", 0)):
        lines.append(f"  HARD {e['op']:<10} direct {e['direct']:<8}{e['direct_secs']:>6}s chain {e['chain_secs']:>5}s  L: {e['L']}"
                     f"   via A: {e['A']}")
    (OUT / "table.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# ------------------------------------------------------------------ the mirrored direction (found in the pilot)
# Pilot rounds 1-4: every generated L collapsed directly within 5 s, while several SOURCES timed out at 2 s.  So the
# cheap chain runs the other way: a slow stored law A, an INSTANCE L of A (A |- L is one instantiation, checked by
# matching), and the prover collapses L alone much faster than A.  The chain A -> L -> x = y uses L INSTEAD of A.
MIRROR_OPS = ("inst_merge", "inst_prod")


def cmd_m1(a):
    cands = [c for c in _load_cands() if c["op"] in MIRROR_OPS and c.get("depth", 1) == 1
             and c["A_secs_stored"] >= a.min_secs]
    by = defaultdict(list)
    for c in cands:
        by[c["A"]].append(c)
    used = set()
    for p in OUT.glob("m1_r*.sel.json"):
        if p.name != f"m1_r{a.round}.sel.json":
            used |= {s["A"] for s in json.loads(p.read_text())["sel"]}
    selp = OUT / f"m1_r{a.round}.sel.json"
    if selp.exists():
        sel = json.loads(selp.read_text())["sel"]
    else:
        rng = random.Random(2000 + a.round)
        sel, n = [], 0
        for A in sorted((A for A in by if A not in used), key=lambda A: (-by[A][0]["A_secs_stored"], A)):
            cs = sorted(by[A], key=lambda c: c["id"])
            rng.shuffle(cs)
            cs = cs[:a.per]
            if n + 1 + len(cs) > 60:
                break
            n += 1 + len(cs)
            sel.append({"A": A, "A_secs_stored": by[A][0]["A_secs_stored"], "ids": [c["id"] for c in cs]})
        selp.write_text(json.dumps({"time": K.now(), "round": a.round, "sel": sel}))
    cm = {c["id"]: c for c in cands}
    jobs = []
    for s in sel:
        A = parse_law(s["A"])
        jobs.append({"id": "A|" + cid(s["A"]), "tptp": T.problem(A), "args": T.CLEAN[STRATEGY], "timeout": 5})
        for i in s["ids"]:
            L = parse_law(cm[i]["L"])
            assert instance_of(A, L), "L must be an instance of A"
            jobs.append({"id": "L|" + i, "tptp": T.problem(L), "args": T.CLEAN[STRATEGY], "timeout": 2})
    assert len(jobs) <= 60
    res = T.run_batch(jobs, OUT / f"m1_r{a.round}.jsonl", WORKERS)
    print(K.now(), "M1 round", a.round, len(sel), "sources:",
          sorted(Counter((k[0], r["status"]) for k, r in res.items()).items()))


def cmd_mrows(a):
    cm = {c["id"]: c for c in _load_cands()}
    rec = {}
    for p in sorted(OUT.glob("m1_r*.jsonl")):
        rec.update({r["id"]: r for r in _read_jsonl(p)})
    res, chains = [], []
    bad = K.firewall_keys()
    for p in sorted(OUT.glob("m1_r*.sel.json")):
        for s in json.loads(p.read_text())["sel"]:
            ra = rec.get("A|" + cid(s["A"]))
            if ra is None:
                continue
            ls = [(vtime(rec["L|" + i]), i) for i in s["ids"] if rec.get("L|" + i, {}).get("status") == "Theorem"]
            e = {"A": s["A"], "A_secs_stored": s["A_secs_stored"], "A_status": ra["status"], "A_secs": vtime(ra),
                 "A_wall": ra["secs"], "n_instances": len(s["ids"]), "n_instances_proved": len(ls)}
            if ls:
                t, i = min(ls)
                e.update(best=cm[i]["L"], best_op=cm[i]["op"], best_detail=cm[i]["detail"], chain_secs=t,
                         chain_wall=rec["L|" + i]["secs"])
                e["hard_fail"] = ra["status"] != "Theorem"
                e["hard_5x"] = ra["status"] == "Theorem" and e["A_secs"] >= 5 * max(t, 0.001)
                e["hard_5x_robust"] = e["hard_5x"] and e["A_secs"] >= 0.1
                lem = [cm[i]["L"]] + [w for w in (show_law(q) for q, _, _ in T.proof_lemmas(rec["L|" + i]["proof"]))
                                      if w not in (cm[i]["L"], s["A"])]
                if "x = y" not in lem:
                    lem.append("x = y")
                assert K.key(parse_law(s["A"])) not in bad and K.key(parse_law(cm[i]["L"])) not in bad
                chains.append({"law": s["A"], "source": f"backgen-mirror:{cm[i]['op']}", "via": cm[i]["L"],
                               "detail": cm[i]["detail"], "strategy": STRATEGY, "lemmas": lem, "chain_secs": t,
                               "direct": ra["status"], "direct_secs": e["A_secs"],
                               "hard": bool(e["hard_fail"] or e["hard_5x"])})
            res.append(e)
    n = len(res)
    tab = {"sources_tested": n, "A_proved_5s": sum(e["A_status"] == "Theorem" for e in res),
           "with_a_collapsing_instance": sum("best" in e for e in res),
           "A_fails_5s_chain_succeeds": sum(bool(e.get("hard_fail")) for e in res),
           "chain_5x_cheaper": sum(bool(e.get("hard_5x")) for e in res),
           "chain_5x_cheaper_and_A_ge_0.1s": sum(bool(e.get("hard_5x_robust")) for e in res),
           "instances_tested": sum(e["n_instances"] for e in res),
           "instances_proved_2s": sum(e["n_instances_proved"] for e in res)}
    tab["HARD"] = tab["A_fails_5s_chain_succeeds"] + tab["chain_5x_cheaper"]
    hard = [c for c in chains if c["hard"]]
    rows_hard, rows_all = step_rows(hard), step_rows(chains)
    (OUT / "m_results.json").write_text(json.dumps({"time": K.now(), "strategy": STRATEGY, "table": tab, "rows": res}, indent=0))
    (OUT / "m_hard_chains.json").write_text(json.dumps(hard, indent=0))
    (OUT / "m_all_chains.json").write_text(json.dumps(chains, indent=0))
    (OUT / "m_hard_rows.json").write_text(json.dumps(rows_hard, indent=0))
    lines = [f"{k:<34}{v:>6}" for k, v in tab.items()]
    lines.append(f"mirror chains: {len(chains)} ({len(rows_all)} step rows); HARD: {len(hard)} ({len(rows_hard)} step rows, "
                 f"prompt {S.PROMPT_ID}); written {K.now()}")
    for e in sorted(res, key=lambda e: -e["A_secs"]):
        if "best" in e:
            lines.append(f"  {'HARD' if e['hard_fail'] or e['hard_5x'] else '    '} A {e['A_status']:<8}{e['A_secs']:>7}s  "
                         f"chain {e['chain_secs']:>6}s  ({e['best_op']}: {e['best_detail']})  A: {e['A']}  ->  L: {e['best']}")
        else:
            lines.append(f"       A {e['A_status']:<8}{e['A_secs']:>7}s  no instance of {e['n_instances']} collapsed in 2 s  A: {e['A']}")
    (OUT / "m_table.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["gen", "p1", "p2", "rows", "m1", "mrows"])
    ap.add_argument("--per", type=int, default=3, help="m1: instances per source law")
    ap.add_argument("--n-sources", type=int, default=300)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--round", type=int, default=1)
    ap.add_argument("--n", type=int, default=60)
    ap.add_argument("--ops", default="")
    ap.add_argument("--timeout", type=float, default=2)
    ap.add_argument("--chunk", type=int, default=0)
    ap.add_argument("--max", type=int, default=28)
    ap.add_argument("--depth", type=int, default=0, help="p1: only candidates of this depth (0 = any)")
    ap.add_argument("--from-chains", action="store_true", help="gen: depth-2 candidates from all_chains.json")
    ap.add_argument("--append", action="store_true", help="gen: add depth-1 candidates to candidates.json")
    ap.add_argument("--min-secs", type=float, default=0.0, help="gen --append: stored proof time of the sources; "
                    "p1: only candidates whose source has at least this stored proof time")
    ap.add_argument("--max-secs", type=float, default=0.5)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
