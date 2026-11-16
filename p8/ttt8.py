"""Phase 8: the learning rule for the rounds after the first one (CPU side; design in research/PHASE8_TTT.md).

Inside INVARIANTS A3: a training target is always a cut, i.e. a proposed lemma for which a Vampire refutation from
the law and the earlier cuts is stored in the run directory (states.json "proofs").  A proposal without such a proof
never becomes a row and never gets a weight, positive or negative.

  python -m p8.ttt8 rows    --runs <run dir> [<run dir> ...] --out <dir>     weighted rows + rows for p8.lora8
  python -m p8.ttt8 metrics --runs <run dir> --out <dir>                     distinct-candidate metrics per round
  python -m p8.ttt8 plan    --runs <run dir> --out <dir> [--secs-per-step x] per-law test-time jobs + cost ledger

Parts: (1) cut_facts / reward / baselines / build_rows / materialise / mix; diversity / collapse_alarm;
(2) retention: kl_to_frozen (torch, lazy), retention_gate with the Lean-checked bound tanh(eps/4);
(3) ttt_plan / entropic_weights / ledger / break_even.  Nothing here loads a model or touches the GPU.

Consolidated with p8.iterate8 at the 2026-11-16 takeover: ONE row format (ROW_FORMAT, make_row: prompt, target,
law, weight, prov) used by both modules, ONE firewall rule for rows that go into a shared adapter (admissible), and
ONE cost ledger (the loop's ledger.json written by p8.iterate8; ledger() below is its per-law view).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import re
from collections import Counter, defaultdict
from pathlib import Path

from protected.phase5.terms5 import show_law
from p8 import chain as CH
from p8 import common as K
from p8 import steps8 as S
from p8 import tptp as T

RULE_ID = "p8ttt-v1"
DEFAULT = {
    "a_core": 2.0,      # the cut is in the dependency closure of the final refutation of x = y
    "a_used": 1.0,      # a later certified cut's refutation uses it (and it is not in a solving core)
    "a_chain": 0.25,    # the chain solved the law, but no stored proof uses this cut
    "a_next": 0.5,      # times (1 - seconds of the next leg / leg budget), if the next leg proved something
    "a_fast": 0.25,     # times (1 - seconds of the leg that proved it / leg budget)
    "tau": 1.0, "clip": 4.0, "baseline": True, "require_lean": False,
    "contexts": ("proposal", "chain"), "cap_rows": 8, "cap_law_weight": 6.0, "alpha": 0.5,
}


def sha1(s: str) -> str:
    return hashlib.sha1(s.encode("utf-8")).hexdigest()[:16]


# ------------------------------------------------------------------ the one row format and the one firewall rule
ROW_FORMAT = "p8row-v1"


def make_row(prompt: str, target: str, law: str, weight: float = 1.0, **prov) -> dict:
    """the row format shared by p8.iterate8 and this module: the p8.steps8 fields (prompt, target, law) that p8.lora8
    reads, a sampling weight (materialise turns it into copies for the unweighted trainer) and the provenance of the
    certified fact behind the row (run, law_id, round, kind "cut" | "seq", cut_index, proof_sha1, solved, lean_ok,
    lean_sha256, and for weighted rows reward, baseline, parts, context)."""
    return {"prompt": prompt, "target": target, "law": law, "weight": float(weight), "prov": dict(prov, format=ROW_FORMAT)}


def admissible(prov: dict, is_target: bool, allow_certified_targets: bool = False) -> bool:
    """the firewall rule for rows that may go into a SHARED adapter (INVARIANTS A1, A3): rows of non-target laws
    always; rows of a firewall law only when its chain is solved AND Lean-certified AND the flag is given."""
    if not is_target:
        return True
    return bool(allow_certified_targets and prov.get("solved") and prov.get("lean_ok"))


# ------------------------------------------------------------------ reading a run directory
_LEG = re.compile(r"^r(\d+)_r(\d+)\.jsonl$")      # anchored: hunt8's serendipity legs ser<n>_r<k>.jsonl are not rounds


def leg_table(run_dir: Path) -> dict:
    """{law id: [leg, ...] in execution order}; leg = {"round", "sub", "charged" (seconds summed over the strategies),
    "n_strat", "status", "proof_shas"} read from legs/r<round>_r<sub>.jsonl (written by p8.chain.legs)."""
    d = Path(run_dir) / "legs"
    out = defaultdict(list)
    if not d.exists():
        return {}
    files = []
    for p in d.glob("*.jsonl"):
        m = _LEG.match(p.name)
        if m:
            files.append((int(m.group(1)), int(m.group(2)), p))
    for rnd, sub, p in sorted(files):
        per = defaultdict(list)
        for line in p.read_text(encoding="utf-8").splitlines():
            try:
                r = json.loads(line)
            except ValueError:
                continue
            lid = str(r.get("id", "")).rpartition("|")[0]
            if lid:
                per[lid].append(r)
        for lid, rs in per.items():
            thm = [r for r in rs if r.get("status") == "Theorem" and r.get("proof")]
            out[lid].append({"round": rnd, "sub": sub, "n_strat": len(rs), "status": "Theorem" if thm else "Timeout",
                             "charged": round(sum(float(r.get("secs", 0.0)) for r in rs), 3),
                             "proof_shas": [sha1(r["proof"]) for r in thm]})
    return dict(out)


def load_run(run_dir) -> dict:
    run_dir = Path(run_dir)
    rd = lambda p: json.loads(p.read_text(encoding="utf-8"))
    texts = {}
    for p in run_dir.glob("texts_r*.json"):
        d = rd(p)
        texts[int(d.get("round", re.search(r"texts_r(\d+)", p.name).group(1)))] = d
    return {"dir": run_dir, "name": run_dir.name, "states": rd(run_dir / "states.json"),
            "prov": rd(run_dir / "prov.json") if (run_dir / "prov.json").exists() else {},
            "lean": rd(run_dir / "lean_report.json") if (run_dir / "lean_report.json").exists() else {},
            "texts": texts, "legs": leg_table(run_dir)}


def used_axioms(proof_text: str):
    """names of the input axioms ('law', 'lem0', ...) in the refutation core of a stored Vampire proof, or None when
    the text holds no refutation (no '$false' step): such a record certifies nothing."""
    steps = T.proof_steps(proof_text or "")
    if not any(s[1].strip() == "$false" for s in steps):
        return None
    core = {s[0] for s in T.refutation_core(steps)}
    k = proof_text.rfind("SZS output start Proof")
    body = proof_text[k:] if k >= 0 else proof_text
    used = set()
    for chunk in re.split(r"(?m)^(?=fof\()", body):
        m = re.match(r"fof\((f\d+),\s*axiom\s*,", chunk)
        if not m or m.group(1) not in core:
            continue
        n = re.search(r"file\(.*,\s*'?(\w+)'?\s*\)\s*\)\s*\.\s*$", chunk.strip(), re.DOTALL)
        if n:
            used.add(n.group(1))
    return used


def _lems(names) -> set:
    return {int(x[3:]) for x in (names or ()) if x.startswith("lem") and x[3:].isdigit()}


def cut_facts(run: dict, skip_carried: bool = True) -> list:
    """one record per CERTIFIED cut of the run: the cut text, what was known when it was proposed, and the certified
    usefulness facts.  A cut without a stored refutation, with a refutation that names a later cut, or whose text
    does not parse is dropped (and counted in run['dropped']).  Cuts carried over from an earlier round of
    p8.iterate8 (state field carried_cuts) were harvested in that round: skipped unless skip_carried is False."""
    facts, dropped = [], 0
    b = run["prov"].get("leg_seconds")
    for lid, s in run["states"].items():
        cuts = list(s.get("cuts", []))
        proofs = [tuple(x) for x in s.get("proofs", [])]
        cut_proofs = [(g, p) for g, p in proofs if g is not None]
        final = next((p for g, p in proofs if g is None), None)
        deps, ok = [], []
        for j, w in enumerate(cuts):
            u = used_axioms(cut_proofs[j][1]) if j < len(cut_proofs) and cut_proofs[j][0] == w else None
            d = _lems(u)
            good = u is not None and all(x < j for x in d) and CH.norm_eq(w) is not None
            ok.append(good)
            deps.append(d if good else set())
        core, solved = set(), False
        if s.get("solved") and final is not None:
            u = used_axioms(final)
            if u is not None and all(x < len(cuts) and ok[x] for x in _lems(u)):
                solved = True
                stack = list(_lems(u))
                while stack:
                    j = stack.pop()
                    if j not in core:
                        core.add(j)
                        stack.extend(deps[j])
        carried = int(s.get("carried_cuts", 0))
        bounds, n = [], carried                                     # the history counts only this run's new cuts
        for h in s.get("history", []):
            k = int(h.get("new_cuts", 0))
            bounds.append((h.get("round"), n, n + k))
            n += k
        legs = run["legs"].get(lid, [])
        by_sha = {h: i for i, lg in enumerate(legs) for h in lg["proof_shas"]}
        lrec = run["lean"].get(lid, {})
        lean_ok = lrec.get("lean_ok")
        for j, w in enumerate(cuts):
            if j < carried and skip_carried:
                continue
            if not ok[j]:
                dropped += 1
                continue
            rb = next(((r, lo) for r, lo, hi in bounds if lo <= j < hi), None)
            ph = sha1(cut_proofs[j][1])
            li = by_sha.get(ph)
            lg = legs[li] if li is not None else None
            nx = legs[li + 1] if li is not None and li + 1 < len(legs) else None
            facts.append({
                "run": run["name"], "law_id": lid, "law": s["law"], "j": j, "target": w,
                "round": rb[0] if rb else None, "known_proposal": cuts[:rb[1]] if rb else cuts[:j], "known_chain": cuts[:j],
                "depth": rb[1] if rb else j, "solved": solved, "in_core": j in core,
                "used_later": sum(1 for k in range(j + 1, len(cuts)) if j in deps[k]), "lean_ok": bool(lean_ok),
                "t_self": lg["charged"] if lg else None, "T_leg": b * lg["n_strat"] if (lg and b) else None,
                "next_ok": bool(nx and nx["status"] == "Theorem"), "t_next": nx["charged"] if nx else None,
                "proof_sha1": ph, "adapter_sha256": run["prov"].get("adapter_sha256"), "carried": j < carried,
                "lean_sha256": lrec.get("sha256") if lean_ok else None})
    run["dropped"] = dropped
    return facts


# ------------------------------------------------------------------ (1) reward, baseline, rows
def reward(f: dict, cfg: dict = DEFAULT):
    """certified usefulness of one cut: (R, parts).  Every term is a fact read from stored prover output."""
    parts = {"cert": 1.0}
    lean_fine = f["lean_ok"] or not cfg.get("require_lean")
    if f["in_core"] and lean_fine:
        parts["core"] = cfg["a_core"]
    elif f["used_later"]:
        parts["used"] = cfg["a_used"]
    elif f["solved"] and lean_fine:
        parts["chain"] = cfg["a_chain"]
    if f["T_leg"]:
        if f["t_self"] is not None:
            parts["fast"] = cfg["a_fast"] * min(1.0, max(0.0, 1.0 - f["t_self"] / f["T_leg"]))
        if f["next_ok"] and f["t_next"] is not None:
            parts["next"] = cfg["a_next"] * min(1.0, max(0.0, 1.0 - f["t_next"] / f["T_leg"]))
    return sum(parts.values()), parts


def baselines(facts: list, R: list) -> list:
    """state-dependent baseline: the mean reward of the certified cuts of the OTHER laws at the same depth (number of
    cuts known at proposal, 0, 1, 2, 3+).  Leaving the row's own law out keeps the baseline independent of the row."""
    by, by_law, tot, tot_law = defaultdict(lambda: [0.0, 0]), defaultdict(lambda: [0.0, 0]), [0.0, 0], defaultdict(lambda: [0.0, 0])
    for f, r in zip(facts, R):
        d = min(f["depth"], 3)
        for acc in (by[d], by_law[(d, f["law"])], tot, tot_law[f["law"]]):
            acc[0] += r
            acc[1] += 1
    out = []
    for f, r in zip(facts, R):
        d = min(f["depth"], 3)
        s, n = by[d][0] - by_law[(d, f["law"])][0], by[d][1] - by_law[(d, f["law"])][1]
        if n == 0:
            s, n = tot[0] - tot_law[f["law"]][0], tot[1] - tot_law[f["law"]][1]
        out.append(s / n if n else 0.0)
    return out


def ess(ws) -> float:
    ws = list(ws)
    return (sum(ws) ** 2 / sum(w * w for w in ws)) if ws and sum(ws) > 0 else 0.0


def build_rows(facts: list, cfg: dict = None):
    """weighted supervised rows in the prompt format of p8.steps8 (prompt p8step-v1).  Returns (rows, info).
    weight = clip(exp((R - baseline) / tau), 1/clip, clip) / (laws sharing the target)^alpha, then the per-law cap
    (cap_rows rows chosen distinct-target first; law weight at most cap_law_weight), then mean weight 1."""
    cfg = {**DEFAULT, **(cfg or {})}
    RP = [reward(f, cfg) for f in facts]
    R = [r for r, _ in RP]
    B = baselines(facts, R) if cfg["baseline"] else [0.0] * len(facts)
    cands = defaultdict(dict)
    for f, (r, parts), b in zip(facts, RP, B):
        w = min(cfg["clip"], max(1.0 / cfg["clip"], math.exp((r - b) / cfg["tau"])))
        for name in cfg["contexts"]:
            known = f["known_proposal"] if name == "proposal" else f["known_chain"]
            row = make_row(S.prompt(f["law"], known), f["target"], f["law"], w, run=f["run"], law_id=f["law_id"],
                           round=f["round"], kind="cut", cut_index=f["j"], context=name, proof_sha1=f["proof_sha1"],
                           solved=bool(f["solved"]), lean_ok=bool(f["lean_ok"] and f["solved"]),
                           lean_sha256=f.get("lean_sha256") if f["solved"] else None, reward=round(r, 4),
                           baseline=round(b, 4), parts=parts, rule=RULE_ID,
                           cert="lean-chain" if (f["lean_ok"] and f["solved"]) else "vampire")
            k = (row["prompt"], row["target"])
            if k not in cands[f["law"]] or w > cands[f["law"]][k]["weight"]:
                cands[f["law"]][k] = row
    rows = []
    for law, best in cands.items():
        cs = sorted(best.values(), key=lambda c: (-c["weight"], c["prov"]["cut_index"], c["prov"]["context"]))
        chosen, per_t, taken, p = [], Counter(), set(), 0
        while len(chosen) < cfg["cap_rows"]:
            took = False
            for i, c in enumerate(cs):
                if i in taken or per_t[c["target"]] != p:
                    continue
                taken.add(i)
                per_t[c["target"]] += 1
                chosen.append(c)
                took = True
                if len(chosen) >= cfg["cap_rows"]:
                    break
            if not took:
                break
            p += 1
        rows.extend(chosen)
    share = defaultdict(set)
    for r in rows:
        share[r["target"]].add(r["law"])
    for r in rows:
        r["weight"] /= len(share[r["target"]]) ** cfg["alpha"]
    mean = sum(r["weight"] for r in rows) / len(rows) if rows else 1.0
    law_w = defaultdict(float)
    for r in rows:
        r["weight"] /= mean
        law_w[r["law"]] += r["weight"]
    for r in rows:
        if law_w[r["law"]] > cfg["cap_law_weight"]:
            r["weight"] *= cfg["cap_law_weight"] / law_w[r["law"]]
    mean = sum(r["weight"] for r in rows) / len(rows) if rows else 1.0
    law_w = defaultdict(float)
    for r in rows:
        r["weight"] = round(r["weight"] / mean, 6)
        law_w[r["law"]] += r["weight"]
    var = lambda xs: (sum((x - sum(xs) / len(xs)) ** 2 for x in xs) / len(xs)) if xs else 0.0
    ws = [r["weight"] for r in rows]
    info = {"rule": RULE_ID, "prompt": S.PROMPT_ID, "cfg": {k: (list(v) if isinstance(v, tuple) else v) for k, v in cfg.items()},
            "certified_cuts": len(facts), "rows": len(rows), "laws": len(law_w), "distinct_targets": len(share),
            "distinct_targets_per_law": round(sum(len({r["target"] for r in rows if r["law"] == l}) for l in law_w) / max(1, len(law_w)), 3),
            "weight_min": min(ws) if ws else None, "weight_max": max(ws) if ws else None, "ess_over_n": round(ess(ws) / len(ws), 4) if ws else None,
            "max_law_share": round(max(law_w.values()) / sum(ws), 4) if ws else None,
            "var_reward": round(var(R), 5), "var_reward_minus_baseline": round(var([r - b for r, b in zip(R, B)]), 5),
            "parts_count": dict(Counter(k for _, pt in RP for k in pt))}
    return rows, info


def materialise(rows: list, mult: int = 4, seed: int = 0) -> list:
    """rows for the unmodified p8.lora8 (it samples rows uniformly and has no weight field): every row is copied
    max(1, stochastic round(weight * mult)) times, so uniform sampling is weight-proportional in expectation."""
    rng, out = random.Random(seed), []
    for r in rows:
        n = max(1, int(math.floor(r["weight"] * mult + rng.random())))
        out.extend({"prompt": r["prompt"], "target": r["target"], "law": r["law"]} for _ in range(n))
    return out


def mix(base_rows: list, new_rows: list, frac: float = 0.25, seed: int = 0):
    """replay mixture: self-generated rows carry at most `frac` of the sampling mass; the rest is the round-0 corpus
    (certified Vampire proofs of thousands of other laws), which is what keeps the proposer's spread."""
    rng = random.Random(seed)
    want = int(round(len(new_rows) * (1.0 - frac) / frac)) if frac > 0 else len(base_rows)
    base = rng.sample(base_rows, want) if want <= len(base_rows) else list(base_rows)
    out = [{"prompt": r["prompt"], "target": r["target"], "law": r["law"]} for r in base] + list(new_rows)
    rng.shuffle(out)
    return out, {"new": len(new_rows), "base": len(base), "new_frac": round(len(new_rows) / max(1, len(out)), 4)}


# ------------------------------------------------------------------ distinct-candidate metrics
def diversity(run: dict) -> dict:
    """per round, averaged over the laws that were prompted: proposals k, valid, DISTINCT valid candidates (canonical
    text, as p8.arm8 dedups), distinct/k, the effective number exp(entropy) of the valid candidates, the share of
    the most frequent one, the fraction of distinct candidates that are new for that law, and the fraction of the
    round's distinct candidates that were proposed for two or more laws."""
    rounds, seen = [], defaultdict(set)
    for rnd in sorted(run["texts"]):
        per, pooled = [], Counter()
        for lid, lst in run["texts"][rnd]["texts"].items():
            c = Counter()
            for t in lst:
                e = CH.norm_eq(t)
                if e is not None:
                    c[show_law(e)] += 1
            nv, k = sum(c.values()), len(lst)
            H = -sum(v / nv * math.log(v / nv) for v in c.values()) if nv else 0.0
            per.append({"proposed": k, "valid": nv, "distinct": len(c), "distinct_frac": len(c) / k if k else 0.0,
                        "hill1": math.exp(H) if nv else 0.0, "top1_share": max(c.values()) / nv if nv else 0.0,
                        "novel_frac": sum(1 for x in c if x not in seen[lid]) / len(c) if c else 0.0})
            seen[lid] |= set(c)
            pooled.update(set(c))
        agg = {k: round(sum(p[k] for p in per) / len(per), 4) for k in per[0]} if per else {}
        rounds.append({"round": rnd, "laws": len(per), **agg,
                       "cross_law_shared_frac": round(sum(1 for v in pooled.values() if v >= 2) / len(pooled), 4) if pooled else 0.0})
    return {"run": run["name"], "rounds": rounds}


def collapse_alarm(new: dict, ref: dict, ratio: float = 0.5, rnd: int = 0) -> dict:
    """compare two runs at the same round and the same k: alarm when distinct/k or the effective number of the new
    adapter is below `ratio` times the reference's (phase 6 fell from 207 to 14.3 distinct per law: ratio 0.07)."""
    a = next((r for r in new["rounds"] if r["round"] == rnd), None)
    b = next((r for r in ref["rounds"] if r["round"] == rnd), None)
    if not a or not b or not b.get("distinct"):
        return {"alarm": None, "reason": "no comparable round"}
    out = {"same_k": a["proposed"] == b["proposed"], "distinct_ratio": round(a["distinct"] / b["distinct"], 4),
           "hill1_ratio": round(a["hill1"] / b["hill1"], 4) if b["hill1"] else None}
    out["alarm"] = out["distinct_ratio"] < ratio or (out["hill1_ratio"] is not None and out["hill1_ratio"] < ratio)
    return out


# ------------------------------------------------------------------ (2) retention anchor and stopping rule
def kl_to_frozen(logits_new, logp_frozen):
    """the paper's l_ret (D12.8): mean over the retention positions of KL(p_frozen || p_new).  torch tensors
    [N, V]; logp_frozen = log_softmax of the frozen adapter's logits, computed once without gradient."""
    import torch.nn.functional as F
    lq = F.log_softmax(logits_new.float(), dim=-1)
    lp = logp_frozen.float()
    return (lp.exp() * (lp - lq)).sum(-1).mean()


def freeze_topk(logits_frozen, k: int = 64):
    """cache of the frozen distribution: (indices, log-probabilities) of its top-k tokens per position."""
    import torch.nn.functional as F
    top = F.log_softmax(logits_frozen.float(), dim=-1).topk(k, dim=-1)
    return top.indices, top.values


def kl_to_frozen_topk(logits_new, idx, logp_top):
    """KL of the coarsened distributions (top-k tokens of the frozen model + one bucket for the rest).  By data
    processing it is a LOWER bound of kl_to_frozen: a penalty, never a certificate."""
    import torch.nn.functional as F
    lq = F.log_softmax(logits_new.float(), dim=-1).gather(-1, idx)
    lp = logp_top.float()
    p_rest = (1.0 - lp.exp().sum(-1)).clamp_min(1e-12)
    q_rest = (1.0 - lq.exp().sum(-1)).clamp_min(1e-12)
    return ((lp.exp() * (lp - lq)).sum(-1) + p_rest * (p_rest.log() - q_rest.log())).mean()


def retention_sets(rows: list, limit: int = 256, seed: int = 0) -> list:
    """retention prompts with their certified sets, from rows in the steps8 format (e.g. step_rows_dev.json or an
    earlier round's ttt_rows_weighted.json): [{"prompt", "targets": [distinct certified targets]}], at most `limit`."""
    by = defaultdict(list)
    for r in rows:
        if r["target"] not in by[r["prompt"]]:
            by[r["prompt"]].append(r["target"])
    keys = sorted(by)
    random.Random(seed).shuffle(keys)
    return [{"prompt": p, "targets": by[p]} for p in keys[:limit]]


def cert_mass(logps) -> float:
    """Q = probability that one draw is a certified target: the sum of exp(sequence log-probability) over the
    DISTINCT certified targets of a prompt (complete lines ending in a newline are prefix-free, so masses add)."""
    return min(1.0, sum(math.exp(x) for x in logps))


def log_odds(q: float) -> float:
    q = min(max(q, 1e-300), 1.0 - 1e-16)
    return math.log(q) - math.log1p(-q)


def eps_for_delta(delta: float) -> float:
    """the largest fall of certified log-odds that keeps the one-draw success loss within delta."""
    return 4.0 * math.atanh(delta)


def one_draw_bound(eps: float) -> float:
    """CertifiedProjection.lean, success_drop_B1 [K]: log-odds fall by at most eps => Q - Q' <= tanh(eps/4)."""
    return math.tanh(eps / 4.0)


def any_budget_bound(eps: float) -> float:
    """INVARIANTS B1 [D], derived, not machine-checked: success with any budget falls by less than (e^eps - 1)/e."""
    return (math.exp(eps) - 1.0) / math.e


def retention_gate(Q_frozen: list, Q_new: list, delta: float = 0.05, q_min: float = 1e-6) -> dict:
    """stopping rule.  For each retention prompt j, Q_j is the certified mass under the frozen adapter and Q'_j
    under the adapter being trained.  eps = max_j fall of the certified log-odds over the prompts with
    Q_j >= q_min; a prompt below q_min can lose at most Q_j.  Then (mean_success_drop_B1 [K])
        mean_j (Q_j - Q'_j) <= (n_kept * tanh(eps/4) + sum of the excluded Q_j) / n.
    stop = True when eps > 4 artanh(delta): roll back to the last checkpoint that passed."""
    assert len(Q_frozen) == len(Q_new) and Q_frozen
    kept = [(a, b) for a, b in zip(Q_frozen, Q_new) if a >= q_min]
    excl = [a for a in Q_frozen if a < q_min]
    falls = [max(0.0, log_odds(a) - log_odds(b)) for a, b in kept]
    eps = max(falls) if falls else 0.0
    n = len(Q_frozen)
    drops = [a - b for a, b in zip(Q_frozen, Q_new)]
    return {"n": n, "kept": len(kept), "eps_max": eps, "eps_allowed": eps_for_delta(delta), "delta": delta,
            "bound_one_draw": one_draw_bound(eps), "bound_mean_drop": (len(kept) * one_draw_bound(eps) + sum(excl)) / n,
            "bound_any_budget_D": any_budget_bound(eps), "measured_mean_drop": sum(drops) / n, "measured_max_drop": max(drops),
            "stop": eps > eps_for_delta(delta)}


LORA8_PATCH = """Patch for p8/lora8.py (read-only this hour; NOT applied, NOT run on the GPU):
 1. arguments: --init <adapter dir> (warm start = the frozen adapter), --ret <rows json> (retention rows),
    --lam (default 1.0), --delta (default 0.05), --weights (use the row field "weight").
 2. after m.add_lora(...): if --init, copy st[f"{i}.{j}.A"/".B"] of <init>/lora.pt into the LoRA parameters (qwen5's
    load_lora merges the adapter and cannot be trained further).  The model now IS the frozen adapter.
 3. before step 0, under torch.no_grad(): for the retention rows run m.hidden / m.logits on prompt + target, keep
    idx, lp = ttt8.freeze_topk(logits at the target positions, 64), and Q_frozen[j] = ttt8.cert_mass([sequence
    log-probability of every certified target of retention prompt j]).
 4. in the step: loss = CE + lam * ttt8.kl_to_frozen_topk(logits of a retention micro-batch, idx, lp); log both.
 5. --weights: in batch_loss use reduction="none", multiply each row's token losses by its weight, divide by the
    sum over rows of weight * tokens.
 6. at every checkpoint: Q_new as in 3, g = ttt8.retention_gate(Q_frozen, Q_new, delta); write g to train_info;
    if g["stop"]: reload the previous checkpoint, save lora.pt from it and finish (stopped_by="retention")."""


# ------------------------------------------------------------------ (3) test-time variant and the cost ledger
def entropic_weights(R: list, ess_floor: float = 0.5, eta_max: float = 8.0) -> tuple:
    """w_i proportional to exp(eta * R_i) with the largest eta <= eta_max whose effective sample size is at least
    ess_floor * n: the tilt toward the best certified cuts cannot put the mass on a single one."""
    n = len(R)
    if n == 0:
        return [], 0.0
    m = max(R)
    f = lambda eta: [math.exp(eta * (r - m)) for r in R]
    if ess(f(eta_max)) >= ess_floor * n:
        eta = eta_max
    else:
        lo, hi = 0.0, eta_max
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if ess(f(mid)) >= ess_floor * n else (lo, mid)
        eta = lo
    w = f(eta)
    s = sum(w)
    return [x * n / s for x in w], eta


def ttt_plan(run: dict, min_cuts: int = 2, n_thin: int = 2, epochs: float = 3.0, batch: int = 8, max_steps: int = 40,
             secs_per_step: float = None, ttt_frac: float = 1.0, ess_floor: float = 0.5, seed: int = 0, cfg: dict = None) -> list:
    """per-law adapter updates on that law's OWN certified cuts.  One job per unsolved law with at least min_cuts
    certified cuts: rows (proposal context, chain context and n_thin random thinnings of the earlier cuts per cut,
    as p8.steps8 thins proofs), entropic weights, a step count capped at `epochs` passes, and the estimated training
    seconds that the ledger charges to this law alone."""
    cfg = {**DEFAULT, **(cfg or {})}
    rng = random.Random(seed)
    by = defaultdict(list)
    for f in cut_facts(run, skip_carried=False):                     # a law's own cuts, whichever round proved them
        by[f["law_id"]].append(f)
    budget = run["prov"].get("budget_seconds")
    jobs = []
    for lid, s in run["states"].items():
        fs = by.get(lid, [])
        if s.get("solved") or len(fs) < min_cuts:
            continue
        R = [reward(f, cfg)[0] for f in fs]
        W, eta = entropic_weights(R, ess_floor)
        rows = {}
        for f, w in zip(fs, W):
            ctx = [f["known_proposal"], f["known_chain"]]
            for _ in range(n_thin):
                ctx.append([c for c in f["known_chain"] if rng.random() < 0.5])
            for known in ctx:
                k = (S.prompt(f["law"], known), f["target"])
                rows.setdefault(k, make_row(k[0], k[1], f["law"], 0.0, run=run["name"], law_id=lid, kind="ttt",
                                            cut_index=f["j"], proof_sha1=f["proof_sha1"], solved=False,
                                            lean_ok=False, rule=RULE_ID))
                rows[k]["weight"] += w / len(ctx)
        rows = list(rows.values())
        steps = min(max_steps, max(1, math.ceil(epochs * len(rows) / batch)))
        est = round(steps * secs_per_step, 2) if secs_per_step else None
        ok = est is None or budget is None or est <= ttt_frac * budget
        jobs.append({"law_id": lid, "law": s["law"], "certified_cuts": len(fs), "eta": round(eta, 4), "rows": rows, "steps": steps,
                     "batch": batch, "est_train_secs": est, "eligible": ok,
                     "reason": "ok" if ok else f"estimated training {est}s exceeds {ttt_frac} x law budget {budget}s",
                     "anchor": {"frozen": run["prov"].get("adapter_sha256"), "lam": 1.0, "delta": 0.05}})
    return jobs


def ledger(run: dict, shared_train_secs: float = 0.0, ttt_secs: dict = None) -> dict:
    """one cost ledger (I6): every second is charged once, to one law.  prover = states[law]["secs"] (Vampire seconds
    summed over strategies); gen = each round's gen_secs split over the laws prompted in that round; train_share =
    the shared adapter's training seconds split over the laws of the run; ttt = that law's own test-time training
    (ttt_secs: {law id: seconds}).  Not charged because no file records it: Lean compile time (see the report)."""
    ttt_secs = ttt_secs or {}
    laws = list(run["states"])
    gen = defaultdict(float)
    for d in run["texts"].values():
        ids = list(d.get("texts", {}))
        for i in ids:
            gen[i] += float(d.get("gen_secs", 0.0)) / len(ids)
    per = {}
    for i in laws:
        e = {"prover": float(run["states"][i].get("secs", 0.0)), "gen": round(gen.get(i, 0.0), 3),
             "train_share": round(shared_train_secs / len(laws), 3), "ttt": float(ttt_secs.get(i, 0.0))}
        e["total"] = round(sum(e.values()), 3)
        per[i] = e
    tot = {k: round(sum(e[k] for e in per.values()), 3) for k in ("prover", "gen", "train_share", "ttt", "total")}
    n_solved = sum(1 for s in run["states"].values() if s.get("solved"))
    return {"run": run["name"], "per_law": per, "total": tot, "solved": n_solved,
            "secs_per_solved": round(tot["total"] / n_solved, 2) if n_solved else None}


def break_even(D: float, mu0: float, mu: float):
    """paper T9.3: training cost D pays off after more than D / (mu0 - mu) problems (mu0, mu = cost per problem
    without and with the adapter); None when the adapter does not lower the per-problem cost."""
    return D / (mu0 - mu) if mu0 > mu else None


# ------------------------------------------------------------------ command line
def _write(path: Path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1), encoding="utf-8")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["rows", "metrics", "plan"])
    ap.add_argument("--runs", nargs="+", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--base", default=None, help="round-0 rows for the replay mixture (e.g. runs8/data/step_rows.json)")
    ap.add_argument("--frac", type=float, default=0.25)
    ap.add_argument("--allow-certified-targets", dest="allow_certified_targets", action="store_true",
                    help="rows of firewall laws only from solved, Lean-certified chains (the rule of p8.iterate8)")
    ap.add_argument("--secs-per-step", dest="secs_per_step", type=float, default=None)
    ap.add_argument("--shared-train-secs", dest="shared", type=float, default=0.0)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    out = Path(a.out)
    runs = [load_run(r) for r in a.runs]
    if a.cmd == "rows":
        from protected.phase5.terms5 import parse_law
        facts = [f for r in runs for f in cut_facts(r)]
        bad = K.firewall_keys()                             # class keys only; no law text is printed
        keep = [f for f in facts if admissible({"solved": f["solved"], "lean_ok": f["lean_ok"] and f["solved"]},
                                               K.key(parse_law(f["law"])) in bad, a.allow_certified_targets)]
        held, facts = len(facts) - len(keep), keep         # the same rule as p8.iterate8.merge_rows
        rows, info = build_rows(facts)
        flat = materialise(rows, seed=a.seed)
        info.update(time=K.now(), runs=[r["name"] for r in runs], dropped_uncertified=sum(r.get("dropped", 0) for r in runs),
                    allow_certified_targets=a.allow_certified_targets, cuts_held_back_by_firewall=held,
                    materialised_rows=len(flat))
        if a.base:
            flat, mi = mix(json.loads(Path(a.base).read_text(encoding="utf-8")), flat, a.frac, a.seed)
            info["mix"] = mi
        _write(out / "ttt_rows_weighted.json", rows)
        _write(out / "ttt_rows.json", flat)
        _write(out / "ttt_rows_info.json", info)
        print(json.dumps(info))
    elif a.cmd == "metrics":
        res = [dict(diversity(r), time=K.now()) for r in runs]
        _write(out / "diversity.json", res)
        for d in res:
            for r in d["rounds"]:
                print(d["run"], json.dumps(r))
    else:
        res = []
        for r in runs:
            jobs = ttt_plan(r, secs_per_step=a.secs_per_step, seed=a.seed)
            led = ledger(r, a.shared, {j["law_id"]: j["est_train_secs"] or 0.0 for j in jobs if j["eligible"]})
            res.append({"run": r["name"], "time": K.now(), "jobs": jobs, "ledger": led})
            print(r["name"], json.dumps({"jobs": len(jobs), "eligible": sum(j["eligible"] for j in jobs), "ledger_total": led["total"]}))
        _write(out / "ttt_plan.json", res)


if __name__ == "__main__":
    main()
