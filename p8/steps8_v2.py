"""Phase 8, data v2: statistics of the certified proof material and better training rows for the lemma proposer.

Nothing here changes the prompt p8step-v1 (p8.steps8.prompt / HEAD / ALPHABET are imported and used as they are) and
nothing is written outside runs8/agents/data-v2/.  The material is runs8/data/proof_rows.json (clean Vampire proofs of
NON-TARGET trivial laws) and, for the proof DAGs, runs8/data/prove_clean_t5.jsonl.  No model is loaded.

What is new against p8.steps8.build:
  * targets are sampled with a weight = the fraction of the REMAINING proof that the lemma removes, measured on the
    refutation DAG (steps still needed for $false given the known lemmas, before and after the target is granted);
    a positional estimate is used when a lemma cannot be mapped to the DAG;
  * every law keeps at least `min_empty` rows with an empty context (round 1 of an arm always has no cuts);
  * the number of rows per law grows with the proof (4 .. 12) and every row carries a curriculum bucket;
  * lemmas are de-duplicated modulo orientation, a lemma equal to the law is dropped, targets outside the mask
    alphabet (more than 14 variables) are dropped, (prompt, target) pairs are unique;
  * rows keep their structured fields (law, known, target), so another prompt can be rendered without re-sampling;
  * known context: "recent" (the last 3 cuts, exactly what arm8 shows today) or "mixed" (the smallest earlier cut +
    the last 2; needs select_known at run time);
  * optional duality augmentation (mirror the law and every lemma); the held-out split is steps8.is_dev, which is a
    function of the duality class, so a mirrored row stays on the side of its original;
  * the firewall assertion runs on every written row.

  python -m p8.steps8_v2 stats       -> stats.json
  python -m p8.steps8_v2 rows        -> step_rows_v2_<mode>[_dev|_dual].json, rows_info.json
  python -m p8.steps8_v2 tokens      -> tokens.json   (Qwen3 tokenizer file on CPU; no model)
  python -m p8.steps8_v2 dualcheck   -> dual_check.json (40 mirrored lemmas, clean prover, 2 s each)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

from protected.phase5.terms5 import canon, dual, is_var, parse_law, show_law, size, variables
from p8 import common as K
from p8 import steps8 as S

ROWS_ID = "p8rows-v2"
OUT = K.LAB / "runs8" / "agents" / "data-v2"
DATA = K.LAB / "runs8" / "data"
SRC = DATA / "proof_rows.json"
RAW = DATA / "prove_clean_t5.jsonl"
TOKENIZER = Path(r"C:\Users\dimen\mdtools\models\Qwen3-4B\tokenizer.json")
BUCKET_EDGES = (3, 6, 12, 24)   # lemmas per proof (with x = y): bucket 0: <= 3, 1: 4-6, 2: 7-12, 3: 13-24, 4: > 24
_INPUT = ("file", "introduced", "cnf_transformation", "negated_conjecture", "ennf_transformation", "rectify",
          "flattening", "skolemisation", "nnf_transformation")
_NAMED_SRC = {"x*x = x": "idempotent", "x*y = x": "left projection", "x*y = y": "right projection",
              "x*y = z*w": "constant product", "x*y = z*z": "constant product", "x*x = y*y": "constant square",
              "x*y = x*z": "left-determined", "x*y = z*y": "right-determined", "x*y = y*x": "commutative"}
# Reviewer's fix (2026-11-16): "one-step collapse" (x = T with x not in T, e.g. x*y = z) was in this set, so the
# statistic "small strong lemma among the last k before x = y" counted equations that are equivalent to x = y itself
# (2,193 of the 3,141 last lemmas).  They are reported separately now (kind table, collapse_among_last_k).
STRONG = {"idempotent", "left projection", "right projection", "constant product", "constant square",
          "left-determined", "right-determined", "constant term"}
SMALL = 7                        # an equation of total size <= 7 (x*y = z*w has size 6)


# ------------------------------------------------------------------ equations
def _okey(e) -> str:
    return min(show_law(e), show_law(canon(e[1], e[0])))


_NAMED = {_okey(parse_law(k)): v for k, v in _NAMED_SRC.items()}


@lru_cache(maxsize=None)
def info(text: str) -> tuple:
    """(size, orientation-free key, kind) of an equation text."""
    e = parse_law(text)
    l, r = e
    k = _okey(e)
    vl, vr = variables(l), variables(r)
    if is_var(l) and is_var(r):
        kd = "collapse" if l != r else "trivial"
    elif k in _NAMED:
        kd = _NAMED[k]
    elif (is_var(l) and l not in vr) or (is_var(r) and r not in vl):
        kd = "one-step collapse"                                   # x = T with x not in T
    elif not (vl & vr):
        kd = "constant term"                                       # T(x..) = S(y..), no shared variable
    elif is_var(l) or is_var(r):
        kd = "variable side"
    else:
        kd = "other"
    return size(l) + size(r), k, kd


def okey(text: str) -> str:
    return info(text)[1]


def kind(text: str) -> str:
    return info(text)[2]


def small_strong(text: str) -> bool:
    s, _, kd = info(text)
    return kd in STRONG and s <= SMALL


def mirror_text(text: str) -> str:
    """the dual equation (every product reversed), canonical text."""
    return show_law(dual(parse_law(text)))


def orient(text: str) -> str:
    """one fixed orientation per equation: the larger side on the left, ties broken by the smaller text.  A
    PROPOSAL (not applied to the written rows): Vampire's lemma texts come in both orientations, and arm8
    de-duplicates proposals by text, so 'x*y = x' and 'x = x*y' count as two candidates."""
    e = parse_law(text)
    a, b = show_law(e), show_law(canon(e[1], e[0]))
    sa, sb = size(e[0]), size(e[1])
    if sa != sb:
        return a if sa > sb else b
    return min(a, b)


def oriented(rows) -> list:
    """rows with every known line and target put into the orientation of orient()."""
    out = []
    for e in rows:
        d = dict(e)
        d["known"] = [orient(k) for k in e["known"]]
        d["target"] = orient(e["target"])
        d["prompt"] = S.prompt(e["law"], d["known"])
        out.append(d)
    return out


def bucket(n_lemmas: int) -> int:
    return sum(n_lemmas > b for b in BUCKET_EDGES)


# ------------------------------------------------------------------ proof DAGs
def proof_dag(proof_text: str):
    """(steps {name: (rule, parents)}, name of the final $false, {canonical lemma text: {step names}})."""
    from p8 import tptp as T
    steps = T.proof_steps(proof_text)
    par = {n: (rule, ps) for n, f, rule, ps in steps}
    goal = next((n for n, f, rule, ps in reversed(steps) if f.strip() == "$false"), None)
    if goal is None:
        raise ValueError("no $false step")
    names = defaultdict(set)
    for n, f, rule, ps in steps:
        if rule in _INPUT:
            continue
        u = T.parse_unit(f)
        if u is None or not u[2] or T.has_skolem(u[0]) or T.has_skolem(u[1]):
            continue
        names[show_law(canon(u[0], u[1]))].add(n)
    return par, goal, dict(names)


def needed(dag, given=frozenset()) -> int:
    """number of inference steps still to derive for $false when the steps in `given` are granted."""
    par, goal, _ = dag
    seen, stack, n = set(), [goal], 0
    while stack:
        x = stack.pop()
        if x in seen or x in given or x not in par:
            continue
        seen.add(x)
        rule, ps = par[x]
        if rule not in _INPUT:
            n += 1
        stack.extend(ps)
    return n


def proof_id(row) -> str:
    return "P" + hashlib.sha1(row["law"].encode()).hexdigest()[:12] + "|" + row["strategy"]


def load_dags(rows, path=RAW, log=None) -> dict:
    """{law text: dag} for the proofs the rows were made from (non-target laws only: the caller asserts it)."""
    want = {proof_id(r): r["law"] for r in rows if "strategy" in r}
    out, bad = {}, 0
    with open(path, encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            law = want.get(rec.get("id"))
            if law is None or rec.get("status") != "Theorem" or not rec.get("proof"):
                continue
            try:
                out[law] = proof_dag(rec["proof"])
            except Exception:
                bad += 1
    if log:
        log(f"proof DAGs: {len(out)} of {len(want)} (unparsed {bad})")
    return out


def gain_need(row, dag, idx, known_all, target) -> tuple:
    """(gain, need, source): need = steps left for x = y given the known lemmas, gain = how many of them the target
    removes.  source 'dag' = measured on the refutation DAG, 'pos' = positions in the lemma list."""
    if dag is not None:
        names = dag[2]
        if target in names and all(k in names for k in known_all):
            given = set()
            for k in known_all:
                given |= names[k]
            need = needed(dag, given)
            g = need - needed(dag, given | names[target])
            if need > 0 and g > 0:
                return g, need, "dag"
    last = max((idx[k] for k in known_all), default=-1)
    need = max(len(row["lemmas"]) - 1 - last, 1)
    return max(min(idx[target] - last, need), 1), need, "pos"


# ------------------------------------------------------------------ rows
def select_known(known, mode="recent", n=3) -> list:
    """the cuts shown in the prompt (at most n, in proof order).  'recent': the last n (what steps8.prompt shows);
    'mixed': the smallest earlier cut (ties: the most recent) followed by the last n - 1."""
    known = list(known)
    if mode == "recent" or len(known) <= n:
        return known[-n:]
    rest, rec = known[:-(n - 1)], known[-(n - 1):]
    return [min(reversed(rest), key=lambda w: info(w)[0])] + rec


def prompt_v2(law_text: str, known, mode="recent") -> str:
    """the frozen p8step-v1 prompt text; only the choice of the (at most 3) known lines differs in mode 'mixed'."""
    return S.prompt(law_text, select_known(known, mode))


def usable(law_text: str, lemmas, max_factor=2.0, drop_collapse=True) -> list:
    """lemmas of one proof that can be targets: not x = y, inside the mask alphabet, at most max_factor times the
    size of the law, not the law itself, no repeats modulo orientation.  drop_collapse also drops 'x = T' with x
    not in T (for example x = y*z): such an equation is equivalent to x = y, which every leg of a chain already
    has in its conjecture, so proposing it buys nothing."""
    lim = max_factor * S.eq_size(law_text)
    seen, out = {okey(law_text)}, []
    for w in lemmas:
        if w == "x = y" or not set(w) <= S.ALPHABET:
            continue
        s, k, kd = info(w)
        if s > lim or kd in ("collapse", "trivial") or k in seen or (drop_collapse and kd == "one-step collapse"):
            continue
        seen.add(k)
        out.append(w)
    return out


def build_v2(rows, dags=None, seed=0, mode="recent", n_thin=6, keep_ps=(0.4, 0.25, 0.4, 0.6), floor=0.25,
             max_factor=2.0, per_law=None, min_empty=2, tok_len=None, max_target_tokens=None, stat=None):
    """training rows from proof rows [{law, lemmas, ...}].  Returns a list of dicts with the keys of steps8 rows
    (prompt, target, law) plus bucket, n_lemmas, known, gain, need, w, wsrc."""
    rng = random.Random(seed)
    stat = Counter() if stat is None else stat
    out = []
    for r in rows:
        law = r["law"]
        stat["laws"] += 1
        lem = usable(law, r["lemmas"], max_factor)
        if tok_len is not None and max_target_tokens:
            lem = [w for w in lem if tok_len(w) <= max_target_tokens]
        stat["lemmas_all"] += len(r["lemmas"])
        stat["lemmas_usable"] += len(lem)
        if not lem:
            stat["laws_without_usable_lemma"] += 1
            continue
        idx = {w: i for i, w in enumerate(r["lemmas"])}
        dag = dags.get(law) if dags else None
        b = bucket(len(r["lemmas"]))
        cand = {}
        for t in range(n_thin):
            p = keep_ps[t % len(keep_ps)]
            kept = [w for w in lem if rng.random() < p] or [rng.choice(lem)]
            for j, w in enumerate(kept):
                shown = select_known(kept[:j], mode)
                if shown != kept[:j][-3:]:
                    stat["candidates_whose_context_differs_from_the_last_3"] += 1
                key = (tuple(shown), w)
                if key in cand:
                    stat["dup_pairs_dropped"] += 1
                    continue
                g, need, how = gain_need(r, dag, idx, kept[:j], w)
                cand[key] = {"prompt": S.prompt(law, shown), "target": w, "law": law, "bucket": b,
                             "n_lemmas": len(r["lemmas"]), "known": list(shown), "gain": g, "need": need,
                             "w": round(floor + (1.0 - floor) * g / need, 4), "wsrc": how}
        items = [(rng.random() ** (1.0 / e["w"]), i, e) for i, e in enumerate(cand.values())]   # Efraimidis-Spirakis
        items.sort(key=lambda x: -x[0])
        cap = per_law or min(12, max(4, 2 * len(lem)))
        first = [x for x in items if not x[2]["known"]][:min_empty]
        took = {x[1] for x in first}
        chosen = first + [x for x in items if x[1] not in took][:max(0, cap - len(first))]
        stat["candidates"] += len(items)
        for _, _, e in sorted(chosen, key=lambda x: x[1]):
            stat["rows"] += 1
            stat["rows_" + e["wsrc"]] += 1
            out.append(e)
    return out


def dual_rows(rows) -> list:
    """the mirror image of every row (law, known lines and target reversed product by product); rows of self-dual
    laws are skipped.  By duality the mirrored lemma follows from the mirrored law (sample-checked by dualcheck)."""
    out = []
    for e in rows:
        law2 = mirror_text(e["law"])
        if law2 == e["law"]:
            continue
        known2 = [mirror_text(k) for k in e["known"]]
        d = dict(e)
        d.update(prompt=S.prompt(law2, known2), target=mirror_text(e["target"]), law=law2, known=known2, aug="dual")
        out.append(d)
    return out


def dedup(rows) -> list:
    seen, out = set(), []
    for e in rows:
        k = (e["prompt"], e["target"])
        if k not in seen:
            seen.add(k)
            out.append(e)
    return out


def curriculum(rows, stage: int) -> list:
    """rows of the buckets 0 .. stage (cumulative stages: easy proofs first, everything at the last stage)."""
    return [e for e in rows if e["bucket"] <= stage]


def pool_keys() -> set:
    """duality classes of the phase-5 HARD development pool, p8.common.dev_laws('train', ('HARD',)) (546 laws); it
    contains every law of runs8/sets/dev.json, the laws the proposer arms are evaluated on.  Reviewer's leakage fix
    (2026-11-16): 8 laws of proof_rows.json (source alps:TRIVIAL) share a class with this pool, 7 of them with
    runs8/sets/dev.json ids below L0300 (runs8/agents/data-v2/leak_detail.json)."""
    return {K.key(parse_law(t)) for _, t in K.dev_laws("train", ("HARD",))}


def drop_pool(rows, pool) -> list:
    """the rows whose law, target and known lines all lie outside the classes in `pool`."""
    return [e for e in rows if not any(K.key(parse_law(t)) in pool for t in [e["law"], e["target"]] + list(e["known"]))]


def assert_firewall(rows, bad=None) -> int:
    """every row: its law is outside the firewall classes and is the law printed in its prompt."""
    bad = K.firewall_keys() if bad is None else bad
    for e in rows:
        assert K.key(parse_law(e["law"])) not in bad, "target or calibration law in a training row"
        assert e["prompt"].split("\n")[1] == "Law: " + e["law"], "prompt and law field disagree"
        assert set(e["target"]) <= S.ALPHABET, "target outside the mask alphabet"
    return len(rows)


# ------------------------------------------------------------------ small statistics helpers
def qtable(xs) -> dict:
    xs = sorted(xs)
    n = len(xs)
    if not n:
        return {"n": 0}
    q = lambda p: xs[max(0, math.ceil(p * n) - 1)]
    return {"n": n, "min": xs[0], "p25": q(.25), "p50": q(.5), "p75": q(.75), "p90": q(.9), "p95": q(.95),
            "p99": q(.99), "p999": q(.999), "max": xs[-1], "mean": round(sum(xs) / n, 3)}


def _cnt(c) -> dict:
    return {str(k): v for k, v in sorted(c.items(), key=lambda kv: (-kv[1], str(kv[0])))}


def _write(name: str, obj) -> Path:
    OUT.mkdir(parents=True, exist_ok=True)
    p = OUT / name
    p.write_text(json.dumps(obj, indent=1))
    return p


# ------------------------------------------------------------------ commands
def cmp(text: str) -> int:
    """1 if the left side of the equation is larger than the right, 0 if equal, -1 if smaller."""
    e = parse_law(text)
    return (size(e[0]) > size(e[1])) - (size(e[0]) < size(e[1]))


def cmd_stats(a):
    rows = json.loads(SRC.read_text())
    n = [len(r["lemmas"]) for r in rows]
    st = {"time": K.now(), "source": "runs8/data/proof_rows.json", "source_sha256": K.sha_file(SRC),
          "proofs": len(rows), "lemmas_total": sum(n),
          "proofs_ending_with_x=y": sum(bool(r["lemmas"]) and r["lemmas"][-1] == "x = y" for r in rows),
          "proofs_containing_x=y": sum("x = y" in r["lemmas"] for r in rows),
          "lemmas_per_proof": qtable(n), "bucket_edges": list(BUCKET_EDGES),
          "proofs_per_bucket": {str(b): c for b, c in sorted(Counter(bucket(x) for x in n).items())},
          "strategy": _cnt(Counter(r["strategy"] for r in rows)), "source_kind": _cnt(Counter(r["source"] for r in rows)),
          "law_classes": len({K.key(parse_law(r["law"])) for r in rows}),
          "self_dual_laws": sum(mirror_text(r["law"]) == r["law"] for r in rows)}
    texts = {r["law"] for r in rows}
    st["laws_whose_mirror_is_also_a_row"] = sum(mirror_text(t) != t and mirror_text(t) in texts for t in texts)
    ratios, law_sizes, lem_sizes = [], [], []
    last_kind, all_kind, last_size, last_ratio = Counter(), Counter(), [], []
    strong_in_last, collapse_in_last = Counter(), Counter()
    occ, laws_of = Counter(), defaultdict(set)
    no_body = usable_none = over14 = law_copy = 0
    by_size = defaultdict(list)
    for r in rows:
        ls = S.eq_size(r["law"])
        law_sizes.append(ls)
        by_size[ls].append(len(r["lemmas"]))
        body = [w for w in r["lemmas"] if w != "x = y"]
        lk = okey(r["law"])
        for w in body:
            s, k, kd = info(w)
            lem_sizes.append(s)
            ratios.append(round(s / ls, 4))
            all_kind[kd] += 1
            occ[k] += 1
            laws_of[k].add(r["law"])
            over14 += not set(w) <= S.ALPHABET
            law_copy += k == lk
        if not usable(r["law"], r["lemmas"]):
            usable_none += 1
        if not body:
            no_body += 1
            continue
        s, k, kd = info(body[-1])
        last_kind[kd] += 1
        last_size.append(s)
        last_ratio.append(round(s / ls, 4))
        for j in (1, 2, 3):
            strong_in_last[j] += any(small_strong(w) for w in body[-j:])
            collapse_in_last[j] += any(kind(w) == "one-step collapse" for w in body[-j:])
    nb = len(rows) - no_body
    tot = len(ratios)
    st["law_size"] = qtable(law_sizes)
    st["lemma_size"] = qtable(lem_sizes)
    st["lemma_size_over_law_size"] = qtable(ratios)
    st["lemma_share_by_ratio"] = {k: round(sum(c(x) for x in ratios) / tot, 4) for k, c in
                                  (("<=0.5", lambda x: x <= .5), ("<=1", lambda x: x <= 1), ("<=2 (kept by v1 and v2)", lambda x: x <= 2),
                                   (">2", lambda x: x > 2), (">4", lambda x: x > 4))}
    st["lemmas_per_proof_by_law_size"] = {str(k): {"proofs": len(v), "median": sorted(v)[len(v) // 2], "max": max(v)}
                                          for k, v in sorted(by_size.items())}
    st["proofs_without_any_lemma_before_x=y"] = no_body
    st["proofs_without_usable_lemma"] = usable_none
    st["lemmas_outside_alphabet"] = over14
    st["lemmas_equal_to_their_law"] = law_copy
    st["kind_all_lemmas"] = _cnt(all_kind)
    st["small_strong_share_all_lemmas"] = round(sum(small_strong(w) for r in rows for w in r["lemmas"] if w != "x = y") / tot, 4)
    st["last_lemma_before_x=y"] = {"proofs": nb, "kind": _cnt(last_kind), "size": qtable(last_size),
                                   "size_over_law_size": qtable(last_ratio),
                                   "small_strong_among_last_k": {str(j): [strong_in_last[j], round(strong_in_last[j] / nb, 4)] for j in (1, 2, 3)},
                                   "collapse_equivalent_among_last_k": {str(j): [collapse_in_last[j], round(collapse_in_last[j] / nb, 4)] for j in (1, 2, 3)}}
    nl = Counter(len(v) for v in laws_of.values())
    st["duplicates_across_laws"] = {
        "lemma_occurrences": tot, "distinct_lemmas_modulo_orientation": len(occ),
        "lemmas_in_1_law": sum(c for k, c in nl.items() if k == 1), "lemmas_in_2_to_9_laws": sum(c for k, c in nl.items() if 2 <= k <= 9),
        "lemmas_in_10_or_more_laws": sum(c for k, c in nl.items() if k >= 10),
        "share_of_occurrences_whose_lemma_is_in_2_or_more_laws": round(sum(occ[k] for k, v in laws_of.items() if len(v) >= 2) / tot, 4),
        "top20": [[k, len(laws_of[k]), kind(k)] for k in sorted(laws_of, key=lambda k: (-len(laws_of[k]), k))[:20]]}
    st["proofs_without_usable_lemma_if_one_step_collapse_is_kept"] = sum(not usable(r["law"], r["lemmas"], drop_collapse=False) for r in rows)
    seen_or = defaultdict(Counter)                                  # orientation-free key -> texts as written
    for r in rows:
        for w in r["lemmas"]:
            if w != "x = y":
                seen_or[okey(w)][w] += 1
    both = {k: c for k, c in seen_or.items() if len(c) > 1}
    st["orientation"] = {
        "distinct_lemmas_modulo_orientation": len(seen_or), "lemmas_written_in_both_orientations": len(both),
        "occurrences_of_those": sum(sum(c.values()) for c in both.values()),
        "occurrences_in_the_rarer_orientation": sum(min(c.values()) for c in both.values()),
        "occurrences_not_in_the_orientation_of_orient()": sum(n for c in seen_or.values() for w, n in c.items() if orient(w) != w),
        "larger_side_left / equal / right": [sum(n for c in seen_or.values() for w, n in c.items() if cmp(w) == j) for j in (1, 0, -1)]}
    v1 = json.loads((DATA / "step_rows.json").read_text())
    tg = Counter(e["target"] for e in v1)
    st["v1_train_rows (runs8/data/step_rows.json)"] = {
        "rows": len(v1), "target_kind": _cnt(Counter(kind(e["target"]) for e in v1)),
        "targets_equivalent_to_x=y (one-step collapse)": sum(kind(e["target"]) == "one-step collapse" for e in v1),
        "small_strong_targets": sum(small_strong(e["target"]) for e in v1),
        "by_known_lines": {str(b): c for b, c in sorted(Counter(e["prompt"].count("\nDerived: ") for e in v1).items())},
        "distinct_targets": len(tg), "top10_targets": [[k, c] for k, c in tg.most_common(10)]}
    p = _write("stats.json", st)
    print(json.dumps(st, indent=1))
    print("written", p)


def _tok_len_fn():
    from tokenizers import Tokenizer
    tok = Tokenizer.from_file(str(TOKENIZER))
    return tok, lru_cache(maxsize=None)(lambda w: len(tok.encode(" " + w + "\n", add_special_tokens=False).ids))


def cmd_rows(a):
    rows = json.loads(SRC.read_text())
    bad = K.firewall_keys()
    for r in rows:
        assert K.key(parse_law(r["law"])) not in bad, "target or calibration law in the training material"
    dags = {} if a.no_dag else load_dags(rows, log=K.log)
    tok_len = None
    if a.max_target_tokens:
        _, tok_len = _tok_len_fn()
    tr = [r for r in rows if not S.is_dev(r["law"])]
    dv = [r for r in rows if S.is_dev(r["law"])]
    info_ = {"rows_id": ROWS_ID, "prompt": S.PROMPT_ID, "prompt_head_sha256": hashlib.sha256(S.HEAD.encode()).hexdigest(),
             "time": K.now(), "proof_rows_sha256": K.sha_file(SRC), "train_laws": len(tr), "dev_laws": len(dv),
             "split": "p8.steps8.is_dev (sha256 of 'p8dev|' + duality-class key, mod 10 == 0)", "dags": len(dags),
             "max_target_tokens": a.max_target_tokens, "bucket_edges": list(BUCKET_EDGES), "files": {}}
    pool = pool_keys()
    info_["dev_pool_exclusion"] = {"pool": "p8.common.dev_laws('train', ('HARD',)) (contains runs8/sets/dev.json)",
                                   "classes": len(pool)}
    for mode in ("recent", "mixed"):
        s_tr, s_dv = Counter(), Counter()
        ex_tr = dedup(build_v2(tr, dags, 0, mode, tok_len=tok_len, max_target_tokens=a.max_target_tokens, stat=s_tr))
        ex_dv = dedup(build_v2(dv, dags, 1, mode, tok_len=tok_len, max_target_tokens=a.max_target_tokens, stat=s_dv))
        n_tr, n_dv = len(ex_tr), len(ex_dv)
        ex_tr, ex_dv = drop_pool(ex_tr, pool), drop_pool(ex_dv, pool)       # after the build: other rows unchanged
        info_["dev_pool_exclusion"][mode] = {"train_rows_removed": n_tr - len(ex_tr), "dev_rows_removed": n_dv - len(ex_dv)}
        du = dual_rows(ex_tr)
        for d in du:
            assert not S.is_dev(d["law"]), "a mirrored training row fell into the held-out split"
        ex_du = dedup(ex_tr + du)
        dev_classes = {K.key(parse_law(e["law"])) for e in ex_dv}
        assert not dev_classes & {K.key(parse_law(e["law"])) for e in ex_du}, "a law class on both sides of the split"
        for name, ex in ((f"step_rows_v2_{mode}.json", ex_tr), (f"step_rows_v2_{mode}_dev.json", ex_dv),
                         (f"step_rows_v2_{mode}_dual.json", ex_du)):
            n_fw = assert_firewall(ex, bad)
            p = _write(name, ex)
            tg = Counter(e["target"] for e in ex)
            info_["files"][name] = {
                "rows": len(ex), "firewall_asserted_rows": n_fw, "laws": len({e["law"] for e in ex}),
                "sha256": K.sha_file(p), "dual_rows": sum(e.get("aug") == "dual" for e in ex),
                "by_bucket": {str(b): c for b, c in sorted(Counter(e["bucket"] for e in ex).items())},
                "by_known_lines": {str(b): c for b, c in sorted(Counter(len(e["known"]) for e in ex).items())},
                "weight_source": _cnt(Counter(e["wsrc"] for e in ex)), "mean_w": round(sum(e["w"] for e in ex) / max(len(ex), 1), 4),
                "small_strong_targets": sum(small_strong(e["target"]) for e in ex),
                "target_kind": _cnt(Counter(kind(e["target"]) for e in ex)),
                "distinct_targets": len(tg), "top10_targets": [[k, c] for k, c in tg.most_common(10)]}
        info_["files"][f"step_rows_v2_{mode}.json"]["build"] = dict(s_tr)
        info_["files"][f"step_rows_v2_{mode}_dev.json"]["build"] = dict(s_dv)
        if mode == a.stage_mode:
            for st in range(len(BUCKET_EDGES) + 1):
                ex = curriculum(ex_tr, st)
                p = _write(f"step_rows_v2_{mode}_stage{st}.json", ex)
                info_["files"][p.name] = {"rows": len(ex), "laws": len({e["law"] for e in ex}), "sha256": K.sha_file(p)}
    info_["firewall"] = ("asserted on every row of every file: no law of the frozen open list, the listed order-five "
                         "laws or the ladder units (p8.common.firewall_keys)")
    _write("rows_info.json", info_)
    print(json.dumps(info_, indent=1))


def allowed_tokens(tok, alphabet) -> tuple:
    """(allowed ids, stop ids) with the semantics of src.qwen5.token_tables (the eos ids, which that function
    also allows, are not included here)."""
    allow, stop = set(), set()
    for i in range(tok.get_vocab_size()):
        s = tok.decode([i], skip_special_tokens=False)
        if "\n" in s:
            stop.add(i)
            if set(s.replace("\n", "").replace("\r", "")) <= alphabet:
                allow.add(i)
        elif s and set(s) <= alphabet:
            allow.add(i)
    return allow, stop


def token_table(tok, rows, allow, stop) -> dict:
    """token counts exactly as p8.lora8.encode_rows makes them: prompt, and ' ' + target + newline."""
    pl = [len(x.ids) for x in tok.encode_batch([e["prompt"] for e in rows], add_special_tokens=False)]
    tg = [x.ids for x in tok.encode_batch([" " + e["target"] + "\n" for e in rows], add_special_tokens=False)]
    tl = [len(x) for x in tg]
    n = len(rows)
    chars_bad = sum(not set(e["target"]) <= S.ALPHABET for e in rows)
    tok_bad = [i for i, x in enumerate(tg) if any(t not in allow for t in x)]
    stop_bad = sum(1 for x in tg if x[-1] not in stop or any(t in stop for t in x[:-1]))
    cover = lambda m: round(sum(t <= m for t in tl) / n, 4)
    return {"rows": n, "prompt_tokens": qtable(pl), "target_tokens": qtable(tl),
            "total_tokens": qtable([a + b for a, b in zip(pl, tl)]),
            "max_new_covering_99pct_of_targets": qtable(tl)["p99"],
            "share_of_targets_within": {str(m): cover(m) for m in (24, 32, 48, 64, 72, 96, 128)},
            "targets_with_a_character_outside_ALPHABET": chars_bad,
            "targets_whose_training_tokens_are_not_all_allowed_by_the_mask": len(tok_bad),
            "examples_not_allowed": [[rows[i]["target"], [tok.decode([t]) for t in tg[i] if t not in allow]] for i in tok_bad[:5]],
            "targets_not_ending_in_exactly_one_stop_token": stop_bad}


def cmd_tokens(a):
    from tokenizers import Tokenizer
    tok = Tokenizer.from_file(str(TOKENIZER))
    allow, stop = allowed_tokens(tok, S.ALPHABET)
    single = {c: (tok.encode(c, add_special_tokens=False).ids) for c in sorted(S.ALPHABET)}
    res = {"time": K.now(), "tokenizer": str(TOKENIZER), "tokenizer_sha256": K.sha_file(TOKENIZER),
           "vocab_size": tok.get_vocab_size(), "alphabet": "".join(sorted(S.ALPHABET)),
           "mask": {"allowed_tokens": len(allow), "stop_tokens": len(stop), "allowed_stop_tokens": len(allow & stop),
                    "allowed_examples_longest": sorted({tok.decode([i]) for i in allow}, key=lambda s: (-len(s), s))[:25],
                    "every_alphabet_character_is_a_single_allowed_token": all(len(v) == 1 and v[0] in allow for v in single.values()),
                    "newline_is_a_single_allowed_stop_token": (lambda v: len(v) == 1 and v[0] in allow and v[0] in stop)(tok.encode("\n", add_special_tokens=False).ids)},
           "sets": {}}
    files = {"v1 train (runs8/data/step_rows.json)": DATA / "step_rows.json", "v1 dev (runs8/data/step_rows_dev.json)": DATA / "step_rows_dev.json"}
    for p in sorted(OUT.glob("step_rows_v2_*.json")):
        if "_stage" not in p.name:
            files["v2 " + p.name] = p
    for name, p in files.items():
        if p.exists():
            res["sets"][name] = token_table(tok, json.loads(p.read_text()), allow, stop)
            K.log(name, "done")
    proofs = json.loads(SRC.read_text())
    lem = sorted({w for r in proofs for w in r["lemmas"] if w != "x = y"})
    res["sets"]["all distinct lemmas of proof_rows.json (no size filter)"] = token_table(
        tok, [{"prompt": "", "target": w} for w in lem], allow, stop)
    used = {t for x in tok.encode_batch([" " + w + "\n" for w in lem], add_special_tokens=False) for t in x.ids}
    import re
    junk = [i for i in allow if re.search(r"[a-z][a-z]|\*\*|==|  |=.*=|\(\)|\)\(", tok.decode([i]))]
    res["mask"]["distinct_tokens_used_by_all_lemma_targets"] = len(used)
    res["mask"]["allowed_tokens_never_used_by_a_lemma_target"] = len(allow - used)
    res["mask"]["allowed_tokens_that_cannot_occur_in_an_equation (adjacent letters, **, ==, two spaces, two =, (), )( )"] = len(junk)
    res["mask"]["used_tokens_examples_longest"] = sorted({tok.decode([i]) for i in used}, key=lambda s: (-len(s), s))[:20]
    res["laws_tokens (' Law: ' line only)"] =qtable([len(x.ids) for x in tok.encode_batch(["Law: " + r["law"] + "\n" for r in proofs], add_special_tokens=False)])
    res["tokens_per_size_unit_of_targets"] = round(sum(len(tok.encode(" " + w + "\n", add_special_tokens=False).ids) for w in lem[:2000]) / max(1, sum(info(w)[0] for w in lem[:2000])), 3)
    p = _write("tokens.json", res)
    print(json.dumps(res, indent=1))
    print("written", p)


def cmd_dualcheck(a):
    """40 (law, lemma) pairs of the certified proof material: is the mirrored lemma a consequence of the mirrored
    law (clean strategy D10, 2 s)?  --control asks the same question for the pairs as they are."""
    from p8 import tptp as T
    rows = json.loads(SRC.read_text())
    bad = K.firewall_keys()
    rng = random.Random(8)
    pool = [r for r in rows if mirror_text(r["law"]) != r["law"] and usable(r["law"], r["lemmas"])]
    picks = []
    for r in rng.sample(pool, a.n):
        assert K.key(parse_law(r["law"])) not in bad
        picks.append((r["law"], rng.choice(usable(r["law"], r["lemmas"]))))
    tag = "orig" if a.control else "dual"
    f = (lambda t: parse_law(t)) if a.control else (lambda t: dual(parse_law(t)))
    problems = {f"{tag[0].upper()}{i:02d}": T.problem(f(law), (), goal=f(w)) for i, (law, w) in enumerate(picks)}
    d = OUT / "dualcheck"
    d.mkdir(parents=True, exist_ok=True)
    out = d / f"{tag}_{K.now().replace(':', '').replace(' ', '_')}.jsonl"
    res = T.prove_many(problems, out, timeout=a.timeout, strategies=("D10",), workers=2, log=K.log)
    items = []
    for i, (law, w) in enumerate(picks):
        r = res[f"{tag[0].upper()}{i:02d}"]
        items.append({"law": law, "lemma": w, "checked_law": show_law(f(law)), "checked_lemma": show_law(f(w)),
                      "status": r["status"], "secs": r.get("first_secs")})
    summ = {"time": K.now(), "what": tag, "n": len(items), "proved": sum(x["status"] == "Theorem" for x in items),
            "timeout_s": a.timeout, "strategy": "D10", "raw": str(out.relative_to(K.LAB)).replace("\\", "/"), "items": items}
    p = _write(f"dual_check_{tag}.json", summ)
    print(json.dumps({k: v for k, v in summ.items() if k != "items"}))
    for x in items:
        if x["status"] != "Theorem":
            print("NOT PROVED within the limit:", x["checked_law"], "|-", x["checked_lemma"])
    print("written", p)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["stats", "rows", "tokens", "dualcheck"])
    ap.add_argument("--no-dag", action="store_true", help="rows: positional weights only (do not read the raw proofs)")
    ap.add_argument("--max-target-tokens", type=int, default=0, help="rows: drop lemmas longer than this many tokens")
    ap.add_argument("--stage-mode", default="recent", help="rows: write cumulative curriculum stage files for this mode")
    ap.add_argument("--control", action="store_true", help="dualcheck: check the pairs as they are, not mirrored")
    ap.add_argument("--n", type=int, default=40)
    ap.add_argument("--timeout", type=float, default=2.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
