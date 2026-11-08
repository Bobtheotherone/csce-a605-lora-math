"""Countermodel memory (paper T6.4 generalised with the checked-countermodel memory of T5.7).

Every task's countermodel is a real structure of its family, so its property profile is a REALISED row of the
family's truth table (public input; no labels involved).  For a task t = (theory, P, Q) and a candidate literal H,
if some stored profile m satisfies the theory, P, NOT Q and H, then m is a countermodel of P ∧ H ⊨ Q, so H fails R1
and is provably not a certified repair (T6.4 with C = the memory).  Pruning is therefore SOUND: it never removes a
certified repair, so the rank of the first certified repair can only go down.

    python -m src.cmmemory <id>      soundness + pruning power + MLR of {P0, K1, K2} with/without memory (fold A <-> B)
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import numpy as np

from protected import metric
from protected.data import load_repair
from protected.families import build_families

LAB = Path(__file__).resolve().parents[1]


def axiom_props():
    """axiom name -> the property whose truth coincides with the axiom on every structure (checked exhaustively)."""
    from protected.families2 import build_families2
    out = {}
    for name, fam in {**build_families(), **build_families2()}.items():
        T = fam.truth_table()
        for ax in fam.axioms:
            m = fam.axiom_mask(ax)
            hits = [p.key for i, p in enumerate(fam.props) if np.array_equal(T[:, i], m)]
            out[(name, ax)] = hits[0] if hits else None
    return out


class Memory:
    def __init__(self):
        self.rows = {}          # family -> set of profile tuples (sorted prop keys)
        self.keys = {}
        self.axp = axiom_props()

    def add(self, tasks):
        for t in tasks:
            ks = sorted(t["cm_profile"])
            self.keys.setdefault(t["family"], ks)
            self.rows.setdefault(t["family"], set()).add(tuple(bool(t["cm_profile"][k]) for k in ks))
        return self

    def refuted(self, t, extra=()):
        """bool per candidate: True = refuted by a stored (or extra) realised countermodel profile."""
        f = t["family"]
        ks = self.keys.get(f) or sorted(t["cm_profile"])
        ix = {k: i for i, k in enumerate(ks)}
        rows = set(self.rows.get(f, set()))
        rows.add(tuple(bool(t["cm_profile"][k]) for k in ks))          # the task's own countermodel (T6.4)
        for e in extra:
            rows.add(e)
        R = np.array(sorted(rows), dtype=bool)
        ok = np.ones(len(R), dtype=bool)
        if t["axiom"]:
            ap = self.axp.get((f, t["axiom"]))
            if ap is None:
                return np.zeros(len(t["candidates"]), dtype=bool)     # cannot decide admissibility: prune nothing
            ok &= R[:, ix[ap]]
        for k, s in t["P"]:
            ok &= R[:, ix[k]] == bool(s)
        ok &= R[:, ix[t["Q"][0]]] != bool(t["Q"][1])
        cm = R[ok]
        return np.array([bool(np.any(cm[:, ix[k]] == bool(s))) for k, s in t["candidates"]])


def apply(scores, tasks, mem):
    return [np.where(mem.refuted(t), -1e9, s) for s, t in zip(scores, tasks)]


def online_order(tasks):
    import hashlib
    return sorted(range(len(tasks)), key=lambda i: hashlib.sha256(("mem|" + tasks[i]["id"]).encode()).hexdigest())


def apply_online(scores, tasks, mem):
    """paper D14.1/T5.7 ledger in deployment: tasks are processed in a fixed order (hash of id, no lookahead); each
    task may use the stored countermodels of the training corpus AND of the tasks processed before it (public inputs
    only; no labels).  Returns scores in the original task order."""
    import copy
    m = copy.deepcopy(mem)
    out = [None] * len(tasks)
    for i in online_order(tasks):
        t = tasks[i]
        out[i] = np.where(m.refuted(t), -1e9, scores[i])
        m.add([t])                                   # its countermodel becomes available to later tasks
    return out


def run(bid):
    from . import evaluate as E
    t0 = time.time()
    out = {"id": bid, "track": "R", "family": "R:cm-memory"}
    for fit_f, ev_f in (("A", "B"), ("B", "A")):
        fit, ev = load_repair("search", fit_f), load_repair("search", ev_f)
        mem = Memory().add(fit)
        refs = [mem.refuted(t) for t in ev]
        unsound = sum(int(r[j]) for r, t in zip(refs, ev) for j in t["valid"])
        inval = [(~np.isin(np.arange(len(t["candidates"])), t["valid"])) for t in ev]
        surv64 = [E.t64_prior(t) == 1 for t in ev]
        frac_pruned_t64surv = float(np.mean([r[i & s].mean() if (i & s).any() else 0.0
                                             for r, i, s in zip(refs, inval, surv64)]))
        row = {"memory_profiles": {f: len(v) for f, v in mem.rows.items()}, "unsound_prunes": unsound,
               "frac_invalid_T64_survivors_refuted": frac_pruned_t64surv}
        specs = {"P0": {"type": "t64_random", "seed": 0},
                 "K1": {"type": "count", "alpha": 0.5, "fit_folds": [fit_f], "hybrid": {"t64_beta": 100.0}},
                 "K2": {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_folds": [fit_f]}}
        for name, spec in specs.items():
            s = E.score_for_gate(spec, ev, "repair")
            base = metric.ln_ranks(s, [t["valid"] for t in ev])
            withm = metric.ln_ranks(apply(s, ev, mem), [t["valid"] for t in ev])
            online = apply_online(s, ev, mem)
            withon = metric.ln_ranks(online, [t["valid"] for t in ev])
            uns_on = sum(int(o[j] < -1e8) for o, t in zip(online, ev) for j in t["valid"])
            cl = [t["cluster"] for t in ev]
            bs = metric.cluster_paired_bootstrap(base, withm, cl, 2000, 0)
            bo = metric.cluster_paired_bootstrap(base, withon, cl, 2000, 0)
            row[name] = {"MLR": float(base.mean()), "MLR_with_memory": float(withm.mean()),
                         "p@1_with_memory": float(np.mean(withm == 0)),
                         "gain": bs["gain"], "frac_pos": bs["frac_pos"], "q10": bs["q10"],
                         "MLR_online": float(withon.mean()), "p@1_online": float(np.mean(withon == 0)),
                         "gain_online": bo["gain"], "frac_pos_online": bo["frac_pos"], "q10_online": bo["q10"],
                         "unsound_online": uns_on}
        out[f"fit{fit_f}_eval{ev_f}"] = row
    out["time_s"] = round(time.time() - t0, 1)
    (LAB / "bursts" / "results" / f"{bid}.json").write_text(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    o = run(sys.argv[1])
    for d in ("fitA_evalB", "fitB_evalA"):
        r = o[d]
        print(d, "unsound prunes:", r["unsound_prunes"], "| invalid T6.4-survivors refuted:",
              round(r["frac_invalid_T64_survivors_refuted"], 3), "| memory sizes:", r["memory_profiles"])
        for n in ("P0", "K1", "K2"):
            x = r[n]
            print(f"   {n}: {x['MLR']:.4f} -> train-memory {x['MLR_with_memory']:.4f} (gain {x['gain']:+.4f}, q10 "
                  f"{x['q10']:+.4f}) | online-memory {x['MLR_online']:.4f} p@1 {x['p@1_online']:.3f} (gain "
                  f"{x['gain_online']:+.4f}, P>0 {x['frac_pos_online']:.2f}, q10 {x['q10_online']:+.4f}, "
                  f"unsound {x['unsound_online']})")
    print("time", o["time_s"], "s")
