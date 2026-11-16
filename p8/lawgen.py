"""Phase 8: a generator of FRESH non-target laws 'x = T' (curriculum and evaluation material) and a classifier.

General machinery; it never reads a target law except as a class key to stay away from (the firewall).

Generation (uniform): T is a uniform random binary tree with 5..8 products, its leaves a uniform random surjection
onto 3 or 4 variables, x one of T's variables; canonical form (protected.phase5.terms5.canon); deduplicated by class
key (renaming, side swap, duality: p8.common.key).  Excluded by key: p8.common.firewall_keys(), every listed
order-five law, every law of runs8/data/proof_rows.json, of the phase-5 pools dev_o6 / dev_o7 (all splits) and of
runs8/alps_status.json (all statuses).  Only keys of those files are used; no text of them is written anywhere.

Generation (mutants, the enrichment proposal): one random edit (relabel a leaf, swap two leaves, flip a product,
rotate a product) of a hard-trivial seed from runs8/data/proof_rows.json (lemma count in the top decile, or proof
time >= 0.5 s); same filters.

Classification, cheapest step first (each step only sees what the earlier steps left):
  FIN         a model of size 2 or 3 (exhaustive, numpy over all 16 / 19,683 tables): the law is not of ALPS's kind
              and cannot be trivial.  Bounded fact, checked by evaluating the law on the witness table.
  TRIVIAL     Vampire (clean strategies D10 and LRS, both run, 1 s each) refutes law & not (x = y); the proof text is
              kept (prove_*.jsonl) and its Skolem-free unit equations become a row in the format of proof_rows.json.
  MASK        the clause checker (protected.phase6.clause6.check_law through p8.variants.Search) accepts a mask
              clause, or a greedy repair of one, within a small call / branch / time budget ("checker-accepted", not
              Lean-verified).  Note: FIN is tested before MASK, so MASK means "mask model and no model of size <= 3".
  UNRESOLVED  none of the above within the budgets: the candidates for evaluation and for the hard-trivial tail.
The informative tail: TRIVIAL laws whose first proof needs more than 0.5 s, or that only one strategy proves.

  python -m p8.lawgen gen      --dir runs8/agents/lawgen/pilot --n 240 --seed 8
  python -m p8.lawgen mutants  --dir runs8/agents/lawgen/enrich --n 60 --seed 8
  python -m p8.lawgen classify --dir <dir> [--wall 95]     resumable; exit code 3 = run the same command again
  python -m p8.lawgen table    --dir <dir>                 class table, proof-time / lemma-count quantiles, the tail
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import multiprocessing as mp
import random
import sys
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path

import numpy as np

from protected.phase5.terms5 import canon, order, parse_law, show_law, variables
from p8 import common as K
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "lawgen"
OPS = (5, 6, 7, 8)
NVARS = (3, 4)
POOLS = ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json")
PROOF_ROWS = K.LAB / "runs8" / "data" / "proof_rows.json"
CLASSES = ("TRIVIAL", "MASK", "FIN", "UNRESOLVED")
TAIL_SECS = 0.5


def _read(p):
    p = Path(p)
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except UnicodeDecodeError:
        return json.loads(p.read_text())


def law_id(text: str) -> str:
    return "G" + hashlib.sha1(text.encode()).hexdigest()[:12]


# ------------------------------------------------------------------ the keys to stay away from
def excluded_keys() -> set:
    """class keys a fresh law must not have: the firewall, plus everything the lab already holds."""
    from protected.phase5 import record5
    bad = set(K.firewall_keys())

    def add(text):
        try:
            bad.add(K.key(parse_law(text.replace("◇", "*"))))
        except Exception:
            pass
    for s in record5.all_order5_listed().values():
        add(s)
    for r in _read(PROOF_ROWS):
        add(r["law"])
    for p in POOLS:
        for r in _read(K.LAB / p)["laws"]:
            add(r["law"])
    for r in _read(K.LAB / "runs8" / "alps_status.json")["rows"]:
        add(r["law"])
    return bad


# ------------------------------------------------------------------ uniform generation
@lru_cache(maxsize=None)
def _cat(n: int) -> int:
    return 1 if n == 0 else sum(_cat(i) * _cat(n - 1 - i) for i in range(n))


def _shape(n: int, rng):
    """uniform random binary tree with n products (leaves are None)."""
    if n == 0:
        return None
    r = rng.randrange(_cat(n))
    for i in range(n):
        w = _cat(i) * _cat(n - 1 - i)
        if r < w:
            return (_shape(i, rng), _shape(n - 1 - i, rng))
        r -= w
    raise AssertionError("unreachable")


def _fill(shape, it):
    return next(it) if shape is None else (_fill(shape[0], it), _fill(shape[1], it))


def random_law(n_ops: int, n_vars: int, rng):
    """canonical law x = T: n_ops products, exactly n_vars variables, x among them."""
    sh = _shape(n_ops, rng)
    while True:
        leaves = [rng.randrange(n_vars) for _ in range(n_ops + 1)]
        if len(set(leaves)) == n_vars:
            break
    return canon(rng.randrange(n_vars), _fill(sh, iter(leaves)))


def well_formed(law, ops=OPS, nvars=NVARS) -> bool:
    """shape x = T, x in T, canonical, op count and variable count in range."""
    if not (isinstance(law[0], int) and not isinstance(law[1], int)):
        return False
    vs = variables(law[1])
    return (law[0] == 0 and 0 in vs and canon(*law) == law and order(law[1]) in ops and len(vs) in nvars)


def _row(law, origin, seed, **extra):
    t = show_law(law)
    return {"id": law_id(t), "law": t, "ops": order(law[1]), "nvars": len(variables(law[1])), "origin": origin,
            "seed": seed, **extra}


def generate(n: int, seed: int, ops=OPS, nvars=NVARS, bad=None):
    """n fresh laws, spread evenly over the cells (ops, nvars).  Returns (rows, counters)."""
    bad = excluded_keys() if bad is None else bad
    rng = random.Random(seed)
    cells = [(o, v) for o in ops for v in nvars]
    quota = {c: n // len(cells) + (1 if i < n % len(cells) else 0) for i, c in enumerate(cells)}
    seen, rows = set(), []
    cnt = Counter()
    for (o, v), q in quota.items():
        got = tries = 0
        while got < q and tries < 200 * max(q, 1):
            tries += 1
            cnt["drawn"] += 1
            law = random_law(o, v, rng)
            k = K.key(law)
            if k in bad:
                cnt["excluded"] += 1
                continue
            if k in seen:
                cnt["duplicate"] += 1
                continue
            seen.add(k)
            rows.append(_row(law, "uniform", seed))
            got += 1
    return rows, dict(cnt)


# ------------------------------------------------------------------ mutants of hard-trivial seeds (enrichment)
def _paths(t, p=()):
    yield p
    if not isinstance(t, int):
        yield from _paths(t[0], p + (0,))
        yield from _paths(t[1], p + (1,))


def _get(t, p):
    for i in p:
        t = t[i]
    return t


def _put(t, p, s):
    if not p:
        return s
    return (_put(t[0], p[1:], s), t[1]) if p[0] == 0 else (t[0], _put(t[1], p[1:], s))


EDITS = ("relabel", "swapleaf", "flip", "rotate")


def mutate(law, rng):
    """one random edit of T that keeps the number of products.  Returns (canonical law or None, edit name)."""
    x, t = law
    ps = list(_paths(t))
    leaves = [p for p in ps if isinstance(_get(t, p), int)]
    inner = [p for p in ps if not isinstance(_get(t, p), int)]
    kind = rng.choice(EDITS)
    k = 1 + max(variables(t) | {x})
    if kind == "relabel":
        t2 = _put(t, rng.choice(leaves), rng.randrange(k + 1))          # value k = a new variable
    elif kind == "swapleaf":
        p, q = rng.sample(leaves, 2)
        a, b = _get(t, p), _get(t, q)
        t2 = _put(_put(t, p, b), q, a)
    elif kind == "flip":
        p = rng.choice(inner)
        a, b = _get(t, p)
        t2 = _put(t, p, (b, a))
    else:
        p = rng.choice(inner)
        a, b = _get(t, p)
        if not isinstance(a, int) and (isinstance(b, int) or rng.random() < 0.5):
            t2 = _put(t, p, (a[0], (a[1], b)))                          # (u*v)*b -> u*(v*b)
        elif not isinstance(b, int):
            t2 = _put(t, p, ((a, b[0]), b[1]))                          # a*(u*v) -> (a*u)*v
        else:
            return None, kind
    if t2 == t or x not in variables(t2):
        return None, kind
    return canon(x, t2), kind


def hard_seeds(q: float = 0.9, secs: float = TAIL_SECS):
    """proof_rows laws (non-target, certified trivial) whose clean proof is long: lemma count >= the q-quantile, or
    proof time >= secs.  Returns (seed rows, lemma-count threshold)."""
    rows = _read(PROOF_ROWS)
    n = sorted(len(r["lemmas"]) for r in rows)
    thr = n[min(len(n) - 1, int(q * (len(n) - 1) + 0.5))]
    return [r for r in rows if len(r["lemmas"]) >= thr or r["secs"] >= secs], thr


def generate_mutants(n: int, seed: int, q: float = 0.9, ops=OPS, nvars=NVARS, bad=None, seeds=None):
    bad = excluded_keys() if bad is None else bad
    if seeds is None:
        seeds, _ = hard_seeds(q)
    rng = random.Random(seed)
    seen, rows = set(), []
    cnt = Counter()
    tries = 0
    while len(rows) < n and tries < 400 * max(n, 1) and seeds:
        tries += 1
        s = rng.choice(seeds)
        law, kind = mutate(parse_law(s["law"]), rng)
        cnt["drawn"] += 1
        if law is None or not well_formed(law, ops, nvars):
            cnt["ill_formed"] += 1
            continue
        k = K.key(law)
        if k in bad:
            cnt["excluded"] += 1
            continue
        if k in seen:
            cnt["duplicate"] += 1
            continue
        seen.add(k)
        rows.append(_row(law, "mutant", seed, parent=s["law"], edit=kind, parent_lemmas=len(s["lemmas"]),
                         parent_secs=s["secs"]))
    return rows, dict(cnt)


# ------------------------------------------------------------------ step FIN: models of size 2 and 3
@lru_cache(maxsize=None)
def _tables(n: int):
    N = n ** (n * n)
    idx = np.arange(N, dtype=np.int64)
    t = np.empty((N, n, n), dtype=np.int8)
    for c in range(n * n):
        t[:, c // n, c % n] = (idx // n ** c) % n
    return t


def holds(table, law) -> bool:
    """direct check (pure Python) that the law holds in the magma given by its table."""
    n = len(table)
    k = 1 + max(variables(law[0]) | variables(law[1]))

    def ev(t, a):
        return a[t] if isinstance(t, int) else table[ev(t[0], a)][ev(t[1], a)]
    return all(ev(law[0], a) == ev(law[1], a) for a in itertools.product(range(n), repeat=k))


def finite_model(law, sizes=(2, 3)):
    """the first table of the smallest size in `sizes` on which the law holds: {"n", "table", "count"} or None.
    Exhaustive over all n^(n*n) tables; the returned table is re-checked by holds()."""
    lhs, rhs = law
    k = 1 + max(variables(lhs) | variables(rhs))
    for n in sizes:
        tabs = _tables(n)
        alive = np.arange(len(tabs))
        for a in itertools.product(range(n), repeat=k):
            sub = tabs[alive]
            ar = np.arange(len(sub))

            def ev(t):
                if isinstance(t, int):
                    return a[t]
                return sub[ar, ev(t[0]), ev(t[1])]
            keep = np.broadcast_to(np.asarray(ev(lhs) == ev(rhs)), (len(sub),))
            alive = alive[keep]
            if not len(alive):
                break
        if len(alive):
            table = tabs[alive[0]].tolist()
            assert holds(table, law), "finite-model step disagrees with the direct check"
            return {"n": n, "table": table, "count": int(len(alive))}
    return None


# ------------------------------------------------------------------ step MASK: clause models, small budget
def mask_model(law, calls: int = 16, mb: int = 500, secs: float = 2.0):
    """masks of both orientations, interleaved, in size order; then greedy repairs (p8.variants.greedy) with what
    is left of the call budget.  Returns (model or None, checker calls, reason)."""
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    s = V.Search(law, mb=mb)
    t0 = time.time()
    gens = [(o, L, V.all_masks(L)) for o, L in s.orient.items() if D.x_ok(L)]
    live = bool(gens)
    while live:
        live = False
        for o, L, g in gens:
            m = next(g, None)
            if m is None:
                continue
            live = True
            if s.calls >= calls:
                return None, s.calls, "calls"
            if time.time() - t0 > secs:
                return None, s.calls, "secs"
            prog = [V.base_clause(L, m)]
            if s.check(o, prog)[0]:
                return {"orientation": o, "program": V.text(L, prog), "kind": "mask"}, s.calls, "ok"
    if s.calls < calls and time.time() - t0 < secs / 2:
        r = V.greedy(s, calls)
        if r:
            o, prog, kind = r
            return {"orientation": o, "program": V.text(s.orient[o], prog), "kind": kind}, s.calls, "ok"
    return None, s.calls, "exhausted" if s.calls < calls else "calls"


def _mask_job(args):
    rid, text, calls, mb, secs, marker = args
    K.low_priority()
    with open(marker, "a") as fh:
        fh.write(rid + "\n")
    t0 = time.time()
    try:
        m, n, why = mask_model(parse_law(text), calls, mb, secs)
    except RecursionError:
        m, n, why = None, 0, "recursion"
    return {"id": rid, "model": m, "calls": n, "why": why, "secs": round(time.time() - t0, 2)}


# ------------------------------------------------------------------ the pipeline
_VT = __import__("re").compile(r"Time elapsed: ([\d.]+) s")


def vampire_secs(rec):
    """Vampire's own 'Time elapsed' of a run_batch record, or None.  Reviewer's fix (2026-11-16): the tail rule used
    the driver's wall time, which on 2026-11-13 (about 33 agents on the CPU) put 7 laws in the tail that need less
    than 0.5 s on an idle machine (runs8/agents/lawgen/retime.json)."""
    m = _VT.findall((rec or {}).get("proof") or (rec or {}).get("tail") or "")
    return float(m[-1]) if m else None


def _jsonl(p) -> dict:
    p = Path(p)
    out = {}
    if p.exists():
        for line in p.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                out[r["id"]] = r
    return out


def classify(d, timeout=1, strategies=("D10", "LRS"), workers=2, batch=60, wall=95.0, mask_calls=16, mask_mb=500,
             mask_secs=2.0, tier2=0, log=K.log) -> bool:
    """runs what is left of the pipeline for the laws in d/laws.json within `wall` seconds; True when finished
    (then d/classified.json and d/rows_trivial.json are written).  At most `batch` prover jobs per Vampire batch."""
    d = Path(d)
    t0 = time.time()
    rows = _read(d / "laws.json")["laws"]
    # FIN
    fin = _jsonl(d / "fin.jsonl")
    with (d / "fin.jsonl").open("a") as fh:
        for r in rows:
            if r["id"] not in fin:
                rec = {"id": r["id"], "model": finite_model(parse_law(r["law"]))}
                fh.write(json.dumps(rec) + "\n")
                fin[r["id"]] = rec
    need = [r for r in rows if not fin[r["id"]]["model"]]
    log(f"FIN step: {len(rows) - len(need)} of {len(rows)} laws have a model of size 2 or 3; {len(need)} go to the prover")
    # TRIVIAL
    per = max(1, batch // len(strategies))
    res = {}
    for k in range(0, len(need), per):
        f = d / f"prove_{k // per:03d}.jsonl"
        jobs = [{"id": f"{r['id']}|{s}", "tptp": T.problem(parse_law(r["law"])), "args": T.CLEAN[s], "timeout": timeout}
                for r in need[k:k + per] for s in strategies]
        have = _jsonl(f)
        if not all(j["id"] in have for j in jobs):
            est = len(jobs) * (timeout + 0.3) / workers + 8
            if time.time() - t0 + est > wall:
                log(f"wall budget: stopping before prover batch {k // per} (run the same command again)")
                return False
            have = T.run_batch(jobs, f, workers, log)
            log(f"prover batch {k // per}: {sum(1 for j in jobs if have.get(j['id'], {}).get('status') == 'Theorem')} "
                f"refutations in {len(jobs)} jobs; {time.time() - t0:.0f}s since start")
        res.update(have)
    proved = {r["id"] for r in need if any(res.get(f"{r['id']}|{s}", {}).get("status") == "Theorem" for s in strategies)}
    # MASK (the result file is named after the budget, so a larger budget is a new pass)
    tag = f"c{mask_calls}_b{mask_mb}_s{mask_secs}"
    mk = _jsonl(d / f"mask_{tag}.jsonl")
    marker = d / f"mask_{tag}.started.txt"
    starts = Counter(marker.read_text().split()) if marker.exists() else Counter()
    todo = []
    with (d / f"mask_{tag}.jsonl").open("a") as fh:
        for r in need:
            if r["id"] in proved or r["id"] in mk:
                continue
            if starts[r["id"]] >= 2:                                  # twice in flight when a run was cut: give up
                rec = {"id": r["id"], "model": None, "calls": 0, "why": "cut twice", "secs": None}
                fh.write(json.dumps(rec) + "\n")
                mk[r["id"]] = rec
                continue
            todo.append(r)
        if todo:
            if wall - (time.time() - t0) < 15:
                log("wall budget: stopping before the mask step (run the same command again)")
                return False
            log(f"MASK step: {len(todo)} laws, {workers} workers, <= {mask_calls} calls, branch limit {mask_mb}, {mask_secs}s each")
            pool = mp.get_context("spawn").Pool(workers)
            try:
                it = pool.imap_unordered(_mask_job, [(r["id"], r["law"], mask_calls, mask_mb, mask_secs, str(marker))
                                                     for r in todo])
                for _ in todo:
                    try:
                        rec = it.next(timeout=max(1.0, wall - (time.time() - t0)))
                    except mp.TimeoutError:
                        log("wall budget: mask step cut (run the same command again)")
                        return False
                    fh.write(json.dumps(rec) + "\n")
                    fh.flush()
                    mk[rec["id"]] = rec
            finally:
                pool.terminate()
    # tier 2: what is still unresolved gets the prover again with a longer timeout (the direct way to the tail)
    res2 = {}
    if tier2:
        rest = [r for r in need if r["id"] not in proved and not mk.get(r["id"], {}).get("model")]
        files = sorted(d.glob(f"prove_t{tier2}_*.jsonl"))
        for f in files:
            res2.update(_jsonl(f))
        todo2 = [r for r in rest if not all(f"{r['id']}|{s}" in res2 for s in strategies)]
        per2 = max(1, min(batch, int((wall - 15) * workers / (tier2 + 0.3))) // len(strategies))
        for k in range(0, len(todo2), per2):
            jobs = [{"id": f"{r['id']}|{s}", "tptp": T.problem(parse_law(r["law"])), "args": T.CLEAN[s], "timeout": tier2}
                    for r in todo2[k:k + per2] for s in strategies]
            est = len(jobs) * (tier2 + 0.3) / workers + 8
            if time.time() - t0 + est > wall:
                log(f"wall budget: stopping before a tier-2 batch, {len(todo2) - k} laws left (run the same command again)")
                return False
            have = T.run_batch(jobs, d / f"prove_t{tier2}_{len(files) + k // per2:03d}.jsonl", workers, log)
            res2.update(have)
            log(f"tier-2 batch ({tier2}s): {sum(1 for j in jobs if have.get(j['id'], {}).get('status') == 'Theorem')} "
                f"refutations in {len(jobs)} jobs; {time.time() - t0:.0f}s since start")
    # assemble
    out = []
    for r in rows:
        row = dict(r)
        if fin[r["id"]]["model"]:
            row["class"] = "FIN"
            row["fin"] = fin[r["id"]]["model"]
        else:
            pr = {s: res.get(f"{r['id']}|{s}", {}) for s in strategies}
            row["prover"] = {s: {"status": p.get("status"), "secs": p.get("secs")} for s, p in pr.items()}
            m = mk.get(r["id"], {})
            win, tier = next((s for s in strategies if pr[s].get("status") == "Theorem"), None), 1
            if not win and not m.get("model") and tier2:
                pr2 = {s: res2.get(f"{r['id']}|{s}", {}) for s in strategies}
                row["prover2"] = {s: {"status": p.get("status"), "secs": p.get("secs")} for s, p in pr2.items()}
                w2 = next((s for s in strategies if pr2[s].get("status") == "Theorem"), None)
                if w2:
                    pr, win, tier = pr2, w2, 2
            if win:
                lem = [show_law(e) for e, _, _ in T.proof_lemmas(pr[win]["proof"])]
                by = [s for s in strategies if pr[s].get("status") == "Theorem"]
                vs = vampire_secs(pr[win])
                row.update({"class": "TRIVIAL", "strategy": win, "secs": pr[win]["secs"], "vsecs": vs, "proved_by": by,
                            "tier": tier, "n_lemmas": len(lem), "lemmas": lem,
                            "tail": bool(tier == 2 or (pr[win]["secs"] if vs is None else vs) > TAIL_SECS
                                         or len(by) < len(strategies))})
            else:
                row["class"] = "MASK" if m.get("model") else "UNRESOLVED"
                row["mask"] = m.get("model")
                row["mask_calls"], row["mask_why"] = m.get("calls"), m.get("why")
        out.append(row)
    info = {"written": K.now(), "timeout": timeout, "strategies": list(strategies), "mask_calls": mask_calls,
            "mask_mb": mask_mb, "mask_secs": mask_secs, "tail_secs": TAIL_SECS, "tier2_timeout": tier2}
    (d / "classified.json").write_text(json.dumps({"info": info, "rows": out}, indent=0))
    triv = [{"law": r["law"], "source": f"lawgen:{r['origin']}", "secs": r["secs"], "strategy": r["strategy"],
             "lemmas": r["lemmas"]} for r in out if r["class"] == "TRIVIAL"]
    (d / "rows_trivial.json").write_text(json.dumps(triv, indent=0))
    log(f"classified {len(out)} laws: " + ", ".join(f"{c} {sum(1 for r in out if r['class'] == c)}" for c in CLASSES)
        + f"; {len(triv)} proof rows -> {d / 'rows_trivial.json'}")
    return True


# ------------------------------------------------------------------ tables
QS = (0.0, 0.25, 0.5, 0.75, 0.9, 0.99, 1.0)


def quantiles(xs, ps=QS):
    xs = sorted(xs)
    return [xs[min(len(xs) - 1, int(p * (len(xs) - 1) + 0.5))] for p in ps] if xs else []


def summarise(rows, ref_rows) -> dict:
    """class counts by ops and by nvars; proof-time and lemma-count quantiles of the trivial laws against the
    reference rows (proof_rows.json); the tail."""
    def counts(keyf):
        out = {}
        for r in rows:
            c = out.setdefault(str(keyf(r)), {k: 0 for k in CLASSES + ("n",)})
            c[r["class"]] += 1
            c["n"] += 1
        return dict(sorted(out.items()))
    triv = [r for r in rows if r["class"] == "TRIVIAL"]
    ref_n = [len(r["lemmas"]) for r in ref_rows]
    q90 = quantiles(ref_n, (0.9,))[0] if ref_n else 0
    ref_ops = {}
    for r in ref_rows:
        ref_ops.setdefault(order(parse_law(r["law"])[1]), []).append(r)
    by_ops = {}
    for o in sorted({r["ops"] for r in rows} | set(ref_ops)):
        mine, ref = [r for r in triv if r["ops"] == o], ref_ops.get(o, [])
        by_ops[str(o)] = {"n": len(mine), "secs_median": quantiles([r["secs"] for r in mine], (0.5,)),
                          "lemmas_median": quantiles([r["n_lemmas"] for r in mine], (0.5,)),
                          "ref_n": len(ref), "ref_secs_median": quantiles([r["secs"] for r in ref], (0.5,)),
                          "ref_lemmas_median": quantiles([len(r["lemmas"]) for r in ref], (0.5,))}
    slow = [r for r in triv if (r["secs"] if r.get("vsecs") is None else r["vsecs"]) > TAIL_SECS]
    one = [r for r in triv if len(r["proved_by"]) == 1]
    tail = [r for r in triv if r["tail"]]
    heavy = [r for r in triv if r["n_lemmas"] >= q90]
    return {
        "n": len(rows), "by_ops": counts(lambda r: r["ops"]), "by_nvars": counts(lambda r: r["nvars"]),
        "total": {c: sum(1 for r in rows if r["class"] == c) for c in CLASSES},
        "quantile_points": list(QS),
        "trivial_secs": quantiles([r["secs"] for r in triv]), "trivial_lemmas": quantiles([r["n_lemmas"] for r in triv]),
        "trivial_vampire_secs": quantiles([r["vsecs"] for r in triv if r.get("vsecs") is not None]),
        "ref_n": len(ref_rows), "ref_secs": quantiles([r["secs"] for r in ref_rows]), "ref_lemmas": quantiles(ref_n),
        "trivial_by_ops": by_ops, "ref_lemmas_q90": q90,
        "tail": {"trivial": len(triv), "tier2_only": sum(1 for r in triv if r.get("tier") == 2),
                 "secs_gt_0.5": len(slow), "one_strategy_only": len(one),
                 "one_strategy_which": dict(Counter(r["proved_by"][0] for r in one)),
                 "tail_any": len(tail), "lemmas_ge_ref_q90": len(heavy),
                 "tail_or_heavy": len({r["id"] for r in tail + heavy}),
                 "tail_ids": [r["id"] for r in tail]},
    }


def render(s: dict, title: str) -> str:
    L = [f"### {title} ({s['n']} laws)", "", "| ops | n | TRIVIAL | MASK | FIN | UNRESOLVED |", "|---|---|---|---|---|---|"]
    for o, c in s["by_ops"].items():
        L.append(f"| {o} | {c['n']} | {c['TRIVIAL']} | {c['MASK']} | {c['FIN']} | {c['UNRESOLVED']} |")
    t = s["total"]
    L += [f"| all | {s['n']} | {t['TRIVIAL']} | {t['MASK']} | {t['FIN']} | {t['UNRESOLVED']} |", "",
          "| variables | n | TRIVIAL | MASK | FIN | UNRESOLVED |", "|---|---|---|---|---|---|"]
    for o, c in s["by_nvars"].items():
        L.append(f"| {o} | {c['n']} | {c['TRIVIAL']} | {c['MASK']} | {c['FIN']} | {c['UNRESOLVED']} |")
    L += ["", "Trivial laws, quantiles at " + ", ".join(str(p) for p in s["quantile_points"]) + ":", "",
          "| set | n | proof seconds | lemma count |", "|---|---|---|---|",
          f"| these laws | {s['tail']['trivial']} | {s['trivial_secs']} | {s['trivial_lemmas']} |",
          f"| these laws, Vampire's own time | {len(s.get('trivial_vampire_secs') or [])} quantile points | "
          f"{s.get('trivial_vampire_secs')} | |",
          f"| proof_rows.json | {s['ref_n']} | {s['ref_secs']} | {s['ref_lemmas']} |", "",
          "| ops | trivial here | median secs | median lemmas | proof_rows n | median secs | median lemmas |",
          "|---|---|---|---|---|---|---|"]
    for o, c in s["trivial_by_ops"].items():
        L.append(f"| {o} | {c['n']} | {c['secs_median']} | {c['lemmas_median']} | {c['ref_n']} | {c['ref_secs_median']} | {c['ref_lemmas_median']} |")
    x = s["tail"]
    L += ["", f"Tail: of {x['trivial']} trivial laws ({x['tier2_only']} of them proved only in the second prover pass), "
          f"{x['secs_gt_0.5']} need more than {TAIL_SECS} s, {x['one_strategy_only']} "
          f"are proved by one strategy only {x['one_strategy_which']}, {x['tail_any']} are in the tail (either); "
          f"{x['lemmas_ge_ref_q90']} have at least {s['ref_lemmas_q90']} lemmas (the 0.9 quantile of proof_rows.json); "
          f"tail or lemma-heavy: {x['tail_or_heavy']} of {s['n']} generated laws.", ""]
    return "\n".join(L)


# ------------------------------------------------------------------ commands
def cmd_gen(a):
    d = Path(a.dir)
    d.mkdir(parents=True, exist_ok=True)
    assert not (d / "laws.json").exists(), "laws.json exists: choose a new --dir"
    t0 = time.time()
    if a.cmd == "gen":
        rows, cnt = generate(a.n, a.seed)
        extra = {}
    else:
        seeds, thr = hard_seeds(a.q)
        rows, cnt = generate_mutants(a.n, a.seed, a.q, seeds=seeds)
        extra = {"seed_rows": len(seeds), "seed_lemma_threshold": thr, "seed_quantile": a.q}
    bad = excluded_keys()
    assert all(well_formed(parse_law(r["law"])) and K.key(parse_law(r["law"])) not in bad for r in rows)
    assert len({K.key(parse_law(r["law"])) for r in rows}) == len(rows)
    (d / "laws.json").write_text(json.dumps({"written": K.now(), "kind": a.cmd, "seed": a.seed, "counters": cnt,
                                              "excluded_keys": len(bad), **extra, "laws": rows}, indent=0))
    K.log(f"{a.cmd}: {len(rows)} fresh laws -> {d / 'laws.json'}; counters {cnt}; excluded keys {len(bad)}; "
          f"cells {dict(sorted(Counter((r['ops'], r['nvars']) for r in rows).items()))}; {time.time() - t0:.1f}s")


def cmd_classify(a):
    ok = classify(a.dir, a.timeout, tuple(a.strategies.split(",")), a.workers, a.batch, a.wall, a.mask_calls, a.mask_mb,
                  a.mask_secs, a.tier2)
    return 0 if ok else 3


def cmd_table(a):
    d = Path(a.dir)
    s = summarise(_read(d / "classified.json")["rows"], _read(PROOF_ROWS))
    s["written"] = K.now()
    (d / "table.json").write_text(json.dumps(s, indent=1))
    txt = render(s, a.title or d.name)
    (d / "table.md").write_text(txt)
    print(txt)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["gen", "mutants", "classify", "table"])
    ap.add_argument("--dir", required=True)
    ap.add_argument("--n", type=int, default=240)
    ap.add_argument("--seed", type=int, default=8)
    ap.add_argument("--q", type=float, default=0.9)
    ap.add_argument("--timeout", type=int, default=1)
    ap.add_argument("--strategies", default="D10,LRS")
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--batch", type=int, default=60)
    ap.add_argument("--wall", type=float, default=95.0)
    ap.add_argument("--mask-calls", type=int, default=16)
    ap.add_argument("--mask-mb", type=int, default=500)
    ap.add_argument("--mask-secs", type=float, default=2.0)
    ap.add_argument("--tier2", type=int, default=0, help="second prover pass on the unresolved laws, seconds (0 = off)")
    ap.add_argument("--title", default="")
    a = ap.parse_args(argv)
    K.low_priority()
    if a.cmd == "classify" and not K.on_ac():
        K.log("on battery: not starting")
        return 2
    return {"gen": cmd_gen, "mutants": cmd_gen, "classify": cmd_classify, "table": cmd_table}[a.cmd](a) or 0


if __name__ == "__main__":
    sys.exit(main())
