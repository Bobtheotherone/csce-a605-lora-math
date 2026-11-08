"""Scoring and metrics on FREE splits, plus the candidate-side scorer that protected.gate / protected.confirm call.

Scores are always returned in CANONICAL order: repair -> the task's candidate list order; FDE -> the protected
label order (fde.EVAL_LABELS / fde.ENTAIL_LABELS).  Builders read public fields only."""
from __future__ import annotations

import math

import numpy as np

from protected import fde, metric
from . import lm
from .prompts import fde_prompt, repair_prompt

N_LET = 22


def t64_prior(t: dict) -> np.ndarray:
    """paper T6.4 (countermodel pruning): 1 if the candidate literal is FALSE at the countermodel (may be a
    certified repair), 0 if it is true there (provably not a repair)."""
    return np.array([float(t["cm_profile"][k] != s) for k, s in t["candidates"]])


def combine(t: dict, s: np.ndarray, hybrid: dict | None) -> np.ndarray:
    if not hybrid:
        return s
    out = s.copy()
    if hybrid.get("t64_beta"):
        out = out + hybrid["t64_beta"] * t64_prior(t)
    return out


def _canonical(tasks, built, raw):
    out = []
    for t, (_, order), r in zip(tasks, built, raw):
        s = np.full(len(t["candidates"]), np.nan, dtype=np.float64)
        for k, j in enumerate(order):
            s[j] = r[k]
        out.append(s)
    return out


def repair_scores(model, tok, tasks: list, pcfg: dict | None = None, hybrid: dict | None = None) -> list:
    """sym_k > 1 (in pcfg): Monte-Carlo symmetrisation over option orders (paper T12.5): the canonical order plus
    sym_k - 1 seeded permutations; per-permutation log-softmax over the task's candidates, averaged."""
    pc = dict(pcfg or {})
    k = int(pc.pop("sym_k", 0) or 0)
    if k <= 1:
        built = [repair_prompt(t, pc) for t in tasks]
        raw = lm.score_all(model, tok, [b[0] for b in built], N_LET)
        return [combine(t, s, hybrid) for t, s in zip(tasks, _canonical(tasks, built, raw))]
    acc = None
    for i in range(k):
        pci = dict(pc)
        if i > 0:
            pci.update(shuffle=True, shuffle_seed=1000 + i)
        built = [repair_prompt(t, pci) for t in tasks]
        raw = lm.score_all(model, tok, [b[0] for b in built], N_LET)
        cur = [metric.softmax_logq(s) for s in _canonical(tasks, built, raw)]
        acc = cur if acc is None else [a + c for a, c in zip(acc, cur)]
    return [combine(t, a / k, hybrid) for t, a in zip(tasks, acc)]


def fde_probs(model, tok, recs: list, pcfg: dict | None = None) -> list:
    built = [fde_prompt(r, pcfg) for r in recs]
    raw = lm.score_all(model, tok, [b[0] for b in built], 4)
    out = []
    for (_, n), r in zip(built, raw):
        z = r[:n].astype(np.float64)
        z = np.exp(z - z.max())
        out.append(z / z.sum())
    return out


_COUNT_CACHE = {}


def count_model(cfg: dict):
    """the count proposer fitted on FREE search folds only (cfg['fit_folds'], default A+B)."""
    from .countmodel import CountModel
    key = (tuple(cfg.get("fit_folds", ["A", "B"])), cfg.get("alpha", 0.5), bool(cfg.get("label_shuffle")),
           cfg.get("key_set", "v1"), cfg.get("fit_source", "p1"))
    if key not in _COUNT_CACHE:
        tr = fit_tasks(cfg)
        if key[2]:                       # NEGATIVE CONTROL: fit on fixed random candidate sets of the same size
            from .train import train_labels
            tr = [dict(t, valid=train_labels(t, {"label_shuffle": True})) for t in tr]
        _COUNT_CACHE[key] = CountModel(key[1], key_set=key[3]).fit(tr)
    return _COUNT_CACHE[key]


_STACK_CACHE = {}


def fit_tasks(cfg: dict) -> list:
    """FREE training data: phase-1 search ('p1', default), phase-2 in-family search ('p2') or both ('p12').
    Held-out-family pools (t-search) are never training data."""
    from protected.data import load_repair
    folds = cfg.get("fit_folds", ["A", "B"])
    src = cfg.get("fit_source", "p1")
    out = []
    if src in ("p1", "p12"):
        out += [t for f in folds for t in load_repair("search", f)]
    if src in ("p2", "p12"):
        from protected.data2 import load_repair2
        out += [t for f in folds for t in load_repair2("search", f)]
    return out


def stack_scores(cfg: dict, tasks: list) -> list:
    """K2: stacked linear proposer over count-evidence features (ell_V objective), fitted on FREE folds only."""
    from . import scorer_gp, stack
    key = (tuple(cfg.get("fit_folds", ["A", "B"])), cfg.get("key_set", "v2"), cfg.get("reg", 1e-3), cfg.get("k", 5),
           bool(cfg.get("label_shuffle")), bool(cfg.get("memory")), cfg.get("fit_source", "p1"))
    scorer_gp.KEYSET["v"] = key[1]
    scorer_gp.MEMORY["on"] = key[5]          # countermodel memory (fit tasks' countermodels + the task's own)
    fit = fit_tasks(cfg)
    if key[4]:                           # NEGATIVE CONTROL: counts AND weights fitted on shuffled labels
        from .train import train_labels
        fit = [dict(t, valid=train_labels(t, {"label_shuffle": True})) for t in fit]
    if key not in _STACK_CACHE:
        _STACK_CACHE[key] = stack.fit_full(fit, key[2], key[3])
    out = stack.scores_for(fit, _STACK_CACHE[key], tasks)
    return [s + 1e-6 * _hash_noise(t, cfg.get("seed", 0)) for t, s in zip(tasks, out)]


def count_scores(cfg: dict, tasks: list) -> list:
    cm = count_model(cfg)
    return [cm.score(t) + 1e-6 * _hash_noise(t, cfg.get("seed", 0)) for t in tasks]


def spec_repair_scores(model, tok, tasks: list, spec: dict) -> list:
    """LLM scores (+ optional count-model mixture: count log-odds + lam * log q_LLM) + optional T6.4 hybrid."""
    out = repair_scores(model, tok, tasks, spec.get("prompt"), None)
    if spec.get("count_mix"):
        cs = count_scores(spec["count_mix"], tasks)
        lam = spec["count_mix"].get("lam", 1.0)
        out = [c + lam * metric.softmax_logq(s) for c, s in zip(cs, out)]
    return [combine(t, s, spec.get("hybrid")) for t, s in zip(tasks, out)]


def score_for_gate(spec: dict, public_tasks: list, kind: str) -> list:
    """candidate-side scorer used by the protected gate and confirmation (public fields only)."""
    import torch
    if spec.get("type", "lm") == "lm":
        model, tok = lm.load(spec.get("model", "Qwen3-0.6B"), spec.get("adapter"), merge=spec.get("merge", True),
                             base_adapter=spec.get("base_adapter"), dtype=spec.get("dtype", "bf16"))
        if kind == "repair":
            out = spec_repair_scores(model, tok, public_tasks, spec)
        else:
            out = fde_probs(model, tok, public_tasks, spec.get("fde_prompt"))
        del model
        torch.cuda.empty_cache()
    elif spec["type"] == "t64_random":
        out = [t64_prior(t) + 1e-6 * _hash_noise(t, spec.get("seed", 0)) for t in public_tasks]
    elif spec["type"] == "count":
        out = [combine(t, s, spec.get("hybrid")) for t, s in zip(public_tasks, count_scores(spec, public_tasks))]
    elif spec["type"] == "stack":
        out = stack_scores(spec, public_tasks)
    else:
        raise ValueError(spec["type"])
    return [np.asarray(s, dtype=np.float64) for s in out]


def _hash_noise(t, seed):
    import hashlib
    h = hashlib.sha256(f"noise|{seed}|{t['id']}".encode()).digest()
    rng = np.random.default_rng(int.from_bytes(h[:8], "little"))
    return rng.random(len(t["candidates"]))


# ------------------------------------------------------------------ metrics on free splits
def repair_metrics(tasks: list, scores: list) -> tuple:
    valids = [t["valid"] for t in tasks]
    lr = metric.ln_ranks(scores, valids)
    ranks = np.exp(lr).round().astype(int)
    m = {"n": len(tasks), "MLR": float(lr.mean()), "p@1": metric.p_at(ranks, 1), "p@3": metric.p_at(ranks, 3),
         "T12.3": metric.effort_bound_check(scores, valids)}
    fams = sorted({t["family"] for t in tasks})
    m["MLR_by_family"] = {f: float(np.mean([x for x, t in zip(lr, tasks) if t["family"] == f])) for f in fams}
    ids = {t["id"]: i for i, t in enumerate(tasks)}
    top1, vs, pairs = {}, {}, set()
    for i, t in enumerate(tasks):
        top1[t["id"]] = tuple(t["candidates"][int(np.nanargmax(scores[i]))])
        vs[t["id"]] = {tuple(t["candidates"][j]) for j in t["valid"]}
        for b in t.get("cf_disjoint", []):
            if b in ids:
                pairs.add(tuple(sorted((t["id"], b))))
    m["counterfactual"] = metric.counterfactual(top1, vs, sorted(pairs))
    # chance reference: expected MLR of a uniformly random order with pessimistic ties is not needed; report
    # the T6.4-only scorer reference on the same tasks for context
    return m, lr


def fde_metrics(recs: list, probs: list) -> tuple:
    labels = [(fde.EVAL_LABELS if r["kind"] == "eval" else fde.ENTAIL_LABELS).index(r["label"]) for r in recs]
    err = metric.fde_errors(probs, labels)
    m = {"n": len(recs), "err": float(err.mean()), "acc": float(1 - err.mean())}
    nll = [-math.log(max(p[y], 1e-12)) for p, y in zip(probs, labels)]
    m["nll"] = float(np.mean(nll))
    sl = {}
    for i, r in enumerate(recs):
        keys = [r["kind"], f"{r['kind']}_d{r['depth']}"]
        if r["kind"] == "entail":
            keys.append("explosion" if r.get("explosion_probe") else "entail_plain")
            if r.get("classical_label") != r["label"]:
                keys.append("entail_nonclassical")
        elif r.get("classical_input"):
            keys.append("eval_classical_input")
        for k in keys:
            sl.setdefault(k, []).append(err[i])
    m["acc_by_slice"] = {k: float(1 - np.mean(v)) for k, v in sorted(sl.items())}
    m["n_by_slice"] = {k: len(v) for k, v in sorted(sl.items())}
    return m, err
