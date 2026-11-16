"""Phase 8: tables and statistics from arm run directories.  CPU only; reads stored files only; never calls a prover,
a model or Lean.

  python -m p8.report8 table                                   (one row per run directory under runs8/arms)
  python -m p8.report8 compare --a L1_dev_s0 --b L0_dev_s0,Srand_dev_s0,Sretr_dev_s0
  python -m p8.report8 checklist --run L1_dev_s0               (claim checklist, INVARIANTS A7, per solved law)
  common options: --arms DIR (default runs8/arms), --json OUT (also write the result as JSON), --alpha, --boot, --seed

A run directory (written by p8.arm8) holds states.json, prov.json, texts_r<k>.json and, after 'arm8 cert',
lean_report.json.  A run is named by its directory name under --arms, or by a path.

Statistics (all one-sided where an ADVANTAGE of arm A over arm B is reported; INVARIANTS I8: an advantage is a lower
confidence bound):
  sign_p          exact one-sided sign (McNemar) test on the discordant laws: P(Bin(n10 + n01, 1/2) >= n10)
  diff_lcb        lower confidence bound, level 1 - alpha, for (solved rate of A) - (solved rate of B) on the same
                  laws: CP_lower(n10 / n; alpha/2) - CP_upper(n01 / n; alpha/2).  Exact and conservative (union bound
                  over two Clopper-Pearson bounds); it never uses a normal approximation.
  diff_lcb_cond   a second exact bound, sharper when discordant laws are few (see the function); fix ONE of the two
                  methods before the data are seen (pre-registration), never report the larger one after the fact
  diff_lcb_boot   the same quantity from a paired bootstrap over laws (percentile; NOT exact; for comparison only)
  effort          on jointly solved laws: x = ln(prover seconds of B / prover seconds of A) per law (the analogue of
                  the log-rank of T12.3; x > 0 means A needed less prover time), mean with a paired bootstrap interval
                  and a one-sided lower bound.  Stored seconds are floored at SECS_FLOOR.
  Holm            step-down correction of the sign tests across several controls; 'diff_lcb_simul' is diff_lcb at
                  level alpha / (number of controls), so the minimum over the controls is a simultaneous bound.

Claim checklist: file conventions (only lean_report.json has a writer today; the others are DEFINED HERE, see the
claim protocol in research/PHASE8_DESIGN.md, section 9):
  <run>/lean_report.json   {law id: {lean_ok, axioms, sha256, file}}                      written by p8.arm8 cert
  <run>/necessity.json     {law id: {"without_arm_cuts_solved": bool, "replacement": "none"|"Srand", "written": time,
                            "legs_file": str}}     the same legs rerun with the arm's cuts removed (A7: 'it produced it')
  <run>/record_check.json  {law id: {"date": "YYYY-MM-DD", "sources": {official|arxiv|github|forum|web: {"open": bool,
                            "ref": str}}}}                                                 the A7 'Open' check
  <run>/tt_check.json      {law id: {"verdict": settled|listed|not found|undetermined, "written": time}}   tools.tt_check
  <run>/alps_judge.json    {law id: {"accepted": bool, "written": time}}                                    tools.alps_judge
  controls                 other run directories; their kind comes from prov.json: "control_kind" if present, else
                           symbolic -> 'plain' for 'none', 'retrieval' for values starting with 'retr', 'lib' or
                           'cutlib', 'oracle' for 'oracle', otherwise 'symbolic' (rand, enum, ...); model without
                           adapter -> 'base', model with adapter -> 'lora'.
Budgets (I6, A7 'counting the LoRA's training cost').  The unit is the budget second: one prover second or one GPU
second.  A run's per-law cap in budget seconds is
      total_cap = budget_seconds (prover cap of arm8)  +  GPU seconds of the run / laws  +  train_seconds / amortize_laws
(train_seconds and amortize_laws from prov.json; amortize_laws defaults to the number of laws of the run; GPU seconds
are the gen_secs of texts_r*.json, because p8.arm8 does not cap them).  A LoRA run without train_seconds has an
UNKNOWN total cap.  A control is MATCHED to an arm when leg_seconds are equal, its total cap is at least the arm's,
and it may make at least as many proposals (k * rounds).  A 'plain' control proposes nothing and may spend its cap
in one prover call, so for it only the total cap is compared.
A classical control (symbolic, retrieval or plain) is at TEN TIMES when its total cap is at least 10 times the arm's
and, unless it is plain, k * rounds is at least 10 times too.  'same_settings' (budget_seconds, leg_seconds and
k * rounds all equal) is reported as well, for runs made before train_seconds existed; it does not satisfy A7.
The checklist decides nothing: it prints which conditions are met and which are missing.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import random
import re
import statistics
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
ARMS = LAB / "runs8" / "arms"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SECS_FLOOR = 0.01                                  # resolution of the stored prover seconds
RECORD_SOURCES = ("official", "arxiv", "github", "forum", "web")
REQUIRED_CONTROLS = ("base", "symbolic", "retrieval", "plain")
CLASSICAL = ("symbolic", "retrieval", "plain")
PROV_KEYS = ("seed", "k", "T", "top_p", "prompt", "prompt_head_sha256")


# ---------------------------------------------------------------------------------------------- exact statistics
def binom_pmf(i: int, n: int, p: float) -> float:
    if p <= 0.0:
        return 1.0 if i == 0 else 0.0
    if p >= 1.0:
        return 1.0 if i == n else 0.0
    return math.exp(math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1)
                    + i * math.log(p) + (n - i) * math.log1p(-p))


def binom_sf(k: int, n: int, p: float) -> float:
    """P(X >= k), X ~ Bin(n, p)."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    return min(1.0, math.fsum(binom_pmf(i, n, p) for i in range(k, n + 1)))


def binom_cdf(k: int, n: int, p: float) -> float:
    """P(X <= k), X ~ Bin(n, p)."""
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    return min(1.0, math.fsum(binom_pmf(i, n, p) for i in range(0, k + 1)))


def sign_test(n10: int, n01: int) -> float:
    """exact one-sided sign (McNemar) test: P(Bin(n10 + n01, 1/2) >= n10); 1.0 when there is no discordant law."""
    m = n10 + n01
    if m == 0:
        return 1.0
    return sum(math.comb(m, i) for i in range(n10, m + 1)) / 2 ** m


def cp_lower(x: int, n: int, alpha: float) -> float:
    """one-sided Clopper-Pearson lower bound of level 1 - alpha for a binomial proportion (0 when x = 0)."""
    if n <= 0 or x <= 0:
        return 0.0
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if binom_sf(x, n, mid) > alpha:
            hi = mid
        else:
            lo = mid
    return lo


def cp_upper(x: int, n: int, alpha: float) -> float:
    """one-sided Clopper-Pearson upper bound of level 1 - alpha (1 when x = n)."""
    if n <= 0 or x >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if binom_cdf(x, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def cp_interval(x: int, n: int, alpha: float = 0.05):
    """two-sided Clopper-Pearson interval of level 1 - alpha."""
    return cp_lower(x, n, alpha / 2), cp_upper(x, n, alpha / 2)


def diff_lcb(n10: int, n01: int, n: int, alpha: float) -> float:
    """lower confidence bound (level 1 - alpha, exact, conservative) for p10 - p01 = rate(A) - rate(B), paired."""
    if n <= 0:
        return -1.0
    return cp_lower(n10, n, alpha / 2) - cp_upper(n01, n, alpha / 2)


def diff_lcb_cond(n10: int, n01: int, n: int, alpha: float) -> float:
    """a second exact lower confidence bound (level 1 - alpha) for p10 - p01, sharper when discordant laws are few.
    With s = p10 + p01 and theta = p10 / s:  p10 - p01 = s * (2 * theta - 1);  m = n10 + n01 ~ Bin(n, s) and
    n10 | m ~ Bin(m, theta).  Bound theta from below at alpha/2 and s from both sides at alpha/4 each (union bound).
    Fix ONE of diff_lcb / diff_lcb_cond before the data are seen; the maximum of the two is not a valid bound."""
    if n <= 0:
        return -1.0
    m = n10 + n01
    g = 2 * cp_lower(n10, m, alpha / 2) - 1
    return g * (cp_lower(m, n, alpha / 4) if g > 0 else cp_upper(m, n, alpha / 4))


def holm(pvals: dict) -> dict:
    """Holm step-down adjusted p-values, {name: p} -> {name: adjusted p}."""
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m, run, out = len(items), 0.0, {}
    for j, (name, p) in enumerate(items):
        run = max(run, min(1.0, (m - j) * p))
        out[name] = run
    return out


def _quantile(sorted_vals, p: float):
    if not sorted_vals:
        return None
    k = p * (len(sorted_vals) - 1)
    lo, hi = math.floor(k), math.ceil(k)
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (k - lo)


def paired_bootstrap(values, alpha: float = 0.05, boot: int = 2000, seed: int = 0) -> dict:
    """mean of per-law paired values, with a percentile bootstrap over laws: two-sided interval of level 1 - alpha
    and a one-sided lower bound of level 1 - alpha.  No interval when fewer than 2 values."""
    n = len(values)
    if n == 0:
        return {"n": 0, "mean": None, "lo": None, "hi": None, "lcb": None, "boot": 0}
    mean = math.fsum(values) / n
    if n < 2 or boot <= 0:
        return {"n": n, "mean": mean, "lo": None, "hi": None, "lcb": None, "boot": 0}
    rng = random.Random(seed)
    means = sorted(math.fsum(rng.choices(values, k=n)) / n for _ in range(boot))
    return {"n": n, "mean": mean, "lo": _quantile(means, alpha / 2), "hi": _quantile(means, 1 - alpha / 2),
            "lcb": _quantile(means, alpha), "boot": boot}


# ---------------------------------------------------------------------------------------------- run directories
def _read_json(p):
    try:
        return json.loads(Path(p).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return None


def _read_jsonl(p) -> list:
    p = Path(p)
    if not p.exists():
        return []
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def resolve_run(name, arms=ARMS) -> Path:
    p = Path(name)
    return p if (p / "states.json").exists() else Path(arms) / str(name)


def load_run(run_dir) -> dict:
    """stored files of one run, as plain JSON (laws and cuts stay text)."""
    d = Path(run_dir)
    states = _read_json(d / "states.json")
    if states is None:
        raise FileNotFoundError(f"{d}: no states.json")
    texts = {}
    for f in sorted(d.glob("texts_r*.json")):
        t = _read_json(f)
        texts[int(f.stem.split("_r")[-1])] = t
    return {"dir": d, "name": d.name, "states": states, "prov": _read_json(d / "prov.json") or {},
            "lean": _read_json(d / "lean_report.json"), "texts": texts}


def arm_kind(prov: dict) -> str:
    if prov.get("control_kind"):
        return str(prov["control_kind"])
    sym = prov.get("symbolic")
    if sym:
        s = str(sym).lower()
        if s == "oracle":                                      # p8.hunt8's development device: neither arm nor control
            return "oracle"
        if s in ("none", "plain"):                             # no proposals: the plain prover through the same legs
            return "plain"
        if s.startswith("retr") or s in ("lib", "cutlib", "library"):
            return "retrieval"                                 # A7 'retrieval of the training programs' (cut library too)
        return "symbolic"
    if prov.get("model"):
        return "lora" if prov.get("adapter") else "base"
    return "unknown"


def distinct_valid(run: dict):
    """{law id: number of distinct valid candidate equations over all rounds}, recomputed from texts_r*.json with
    p8.chain.norm_eq (the law itself excluded; arm8's --max-size filter is NOT applied, it is not in prov.json).
    None when there are no texts or the term engine cannot be imported."""
    if not run["texts"]:
        return None
    try:
        from p8.chain import norm_eq
        from protected.phase5.terms5 import show_law
    except Exception:
        return None
    seen = {i: set() for i in run["states"]}
    for t in run["texts"].values():
        for i, txs in (t.get("texts") or {}).items():
            if i not in seen:
                continue
            for tx in txs:
                e = norm_eq(tx)
                if e is not None:
                    seen[i].add(show_law(e))
    return {i: len(v - {run["states"][i]["law"]}) for i, v in seen.items()}


def arm_stats(run: dict, alpha: float = 0.05, use_texts: bool = True) -> dict:
    st = run["states"]
    n = len(st)
    solved = [i for i, s in st.items() if s.get("solved")]
    hist = lambda s, key: sum(h.get(key, 0) for h in s.get("history", []))
    secs = [float(s.get("secs", 0.0)) for s in st.values()]
    dv = distinct_valid(run) if use_texts else None
    lean = run["lean"]
    lo, hi = cp_interval(len(solved), n, alpha)
    per = lambda x: (x / n) if n else None
    prov = run["prov"]
    return {
        "run": run["name"], "kind": arm_kind(prov), "laws": n, "solved": len(solved), "solved_rate": per(len(solved)),
        "solved_cp_lo": lo, "solved_cp_hi": hi,
        "with_cut": sum(1 for s in st.values() if s.get("cuts")),
        "cuts_per_law": per(sum(len(s.get("cuts", [])) for s in st.values())),
        "prover_secs_total": round(math.fsum(secs), 2), "prover_secs_per_law": per(math.fsum(secs)),
        "prover_secs_median": statistics.median(secs) if secs else None,
        "secs_to_solution_mean": (math.fsum(float(st[i]["secs"]) for i in solved) / len(solved)) if solved else None,
        "legs_per_law": per(sum(s.get("legs", 0) for s in st.values())),
        "proposals": sum(hist(s, "proposed") for s in st.values()),
        "proposals_per_law": per(sum(hist(s, "proposed") for s in st.values())),
        "proposals_in_texts": sum(len(v) for t in run["texts"].values() for v in (t.get("texts") or {}).values()),
        "valid_per_law_round_sum": per(sum(hist(s, "distinct_valid") for s in st.values())),
        "distinct_valid_per_law": (sum(dv.values()) / n) if dv and n else None,
        "tried_per_law": per(sum(s.get("tried", 0) for s in st.values())),
        "stalled": sum(1 for s in st.values() if s.get("stalled")),
        "rounds_done": len(run["texts"]),
        "gen_secs": round(gpu_seconds(run), 1),
        "train_seconds": prov.get("train_seconds"),
        "total_cap_per_law": budget_profile(run)["total_cap"],
        "lean_attempted": len(lean) if lean is not None else None,
        "lean_certified": sum(1 for r in lean.values() if r.get("lean_ok")) if lean is not None else None,
        "budget_seconds": prov.get("budget_seconds"), "leg_seconds": prov.get("leg_seconds"), "k": prov.get("k"),
        "rounds": prov.get("rounds"), "finished": prov.get("finished"),
    }


def _f(x, fmt="{:.2f}"):
    return "-" if x is None else fmt.format(x)


def format_table(rows) -> str:
    head = (f"{'run':30s} {'kind':9s} {'laws':>5s} {'solved':>6s} {'rate':>6s} {'CP95 lo':>7s} {'CP95 hi':>7s} "
            f"{'w/cut':>5s} {'prover s/law':>12s} {'proposals':>9s} {'valid/law':>9s} {'distinct/law':>12s} {'Lean ok':>8s} {'gen s':>7s} "
            f"{'train s':>8s} {'cap/law':>8s}")
    out = [head]
    for r in rows:
        lean = "-" if r["lean_certified"] is None else f"{r['lean_certified']}/{r['lean_attempted']}"
        out.append(f"{r['run'][:30]:30s} {r['kind'][:9]:9s} {r['laws']:5d} {r['solved']:6d} {_f(r['solved_rate'], '{:.3f}'):>6s} "
                   f"{_f(r['solved_cp_lo'], '{:.3f}'):>7s} {_f(r['solved_cp_hi'], '{:.3f}'):>7s} {r['with_cut']:5d} "
                   f"{_f(r['prover_secs_per_law']):>12s} {r['proposals']:9d} {_f(r['valid_per_law_round_sum'], '{:.1f}'):>9s} "
                   f"{_f(r['distinct_valid_per_law'], '{:.1f}'):>12s} {lean:>8s} {_f(r['gen_secs'], '{:.1f}'):>7s} "
                   f"{_f(r['train_seconds'], '{:.0f}'):>8s} {_f(r['total_cap_per_law'], '{:.1f}'):>8s}")
    out.append("solved = the prover's claim (states.json); only 'Lean ok' is verified (A2).  w/cut counts laws with a proved "
               "candidate: on a trivial law EVERY candidate is provable, so it is not evidence of guidance.  cap/law = prover "
               "cap + GPU s per law + training s per law (budget seconds; '-' = training cost unknown for a LoRA run)")
    for r in rows:
        if r["rounds_done"] and r["proposals"] != r["proposals_in_texts"]:
            out.append(f"note {r['run']}: {r['proposals_in_texts']} proposals in texts_r*.json but {r['proposals']} in the round "
                       f"history of states.json (a round whose proposals were written but never checked, or a resumed run)")
    return "\n".join(out)


def table(arms=ARMS, alpha: float = 0.05, use_texts: bool = True) -> list:
    rows = []
    for d in sorted(Path(arms).glob("*")):
        if (d / "states.json").exists():
            rows.append(arm_stats(load_run(d), alpha, use_texts))
    return rows


# ---------------------------------------------------------------------------------------------- budgets (I6, A7)
def _num(x) -> bool:
    return isinstance(x, (int, float)) and not isinstance(x, bool)


def gpu_seconds(run: dict) -> float:
    """GPU (generation) seconds of a run, from the gen_secs of its texts_r*.json (p8.arm8 does not charge them)."""
    return math.fsum(float(t.get("gen_secs", 0.0) or 0.0) for t in run["texts"].values())


def budget_profile(run: dict) -> dict:
    """per-law caps of a run in budget seconds (module docstring): prover cap, GPU share, amortised training, total."""
    prov, n = run["prov"], len(run["states"])
    kind = arm_kind(prov)
    cap, leg, k, r = prov.get("budget_seconds"), prov.get("leg_seconds"), prov.get("k"), prov.get("rounds")
    gpu = gpu_seconds(run) / n if n else 0.0
    train = prov.get("train_seconds")
    amort = prov.get("amortize_laws") or n
    train_share = (float(train) / amort) if _num(train) and amort else (0.0 if kind != "lora" else None)
    total = (float(cap) + gpu + train_share) if _num(cap) and train_share is not None else None
    proposals = (k * r) if _num(k) and _num(r) else None
    if kind == "plain":
        proposals = 0
    return {"kind": kind, "prover_cap": cap, "leg_seconds": leg, "gpu_per_law": gpu, "train_per_law": train_share,
            "total_cap": total, "proposals": proposals}


def same_settings(ctrl: dict, arm: dict) -> bool:
    """the builder's rule: budget_seconds, leg_seconds and k * rounds all equal (does NOT count training or GPU)."""
    c, a = budget_profile(ctrl), budget_profile(arm)
    return all(_num(c[x]) and _num(a[x]) and abs(c[x] - a[x]) < 1e-9 for x in ("prover_cap", "leg_seconds", "proposals"))


def budget_ratio(ctrl: dict, arm: dict) -> dict:
    """control / arm for the total per-law cap and for the proposals (None when either side is unknown or 0)."""
    c, a = budget_profile(ctrl), budget_profile(arm)
    return {x: (c[x] / a[x]) if _num(c[x]) and _num(a[x]) and a[x] > 0 else None for x in ("total_cap", "proposals")}


def matched_budget(ctrl: dict, arm: dict, factor: float = 1.0):
    """True / False, or None when the arm's total cap is unknown (a LoRA run without train_seconds).  factor 1: the
    control is matched; factor 10: the control is at ten times (classical kinds only, checked by the caller)."""
    c, a = budget_profile(ctrl), budget_profile(arm)
    if a["total_cap"] is None:
        return None
    if c["total_cap"] is None or c["total_cap"] < factor * a["total_cap"] - 1e-6:
        return False
    if c["kind"] == "plain":                       # one prover call (or legs without candidates): its leg time is free
        return True
    if not (_num(c["leg_seconds"]) and _num(a["leg_seconds"])) or abs(c["leg_seconds"] - a["leg_seconds"]) > 1e-9:
        return False
    if not (_num(c["proposals"]) and _num(a["proposals"])) or c["proposals"] < factor * a["proposals"] - 1e-9:
        return False
    return True


def ten_times_budget(ctrl: dict, arm: dict):
    return matched_budget(ctrl, arm, 10.0) if budget_profile(ctrl)["kind"] in CLASSICAL else False


# ---------------------------------------------------------------------------------------------- paired comparison


def paired(run_a: dict, run_b: dict, alpha: float = 0.05, boot: int = 2000, seed: int = 0) -> dict:
    """arm A against arm B on the laws both runs contain (same id and same law text)."""
    sa, sb = run_a["states"], run_b["states"]
    common = [i for i in sa if i in sb]
    mismatch = [i for i in common if sa[i]["law"] != sb[i]["law"]]
    ids = [i for i in common if sa[i]["law"] == sb[i]["law"]]
    n = len(ids)
    a = {i: bool(sa[i].get("solved")) for i in ids}
    b = {i: bool(sb[i].get("solved")) for i in ids}
    n11 = sum(1 for i in ids if a[i] and b[i])
    n10 = sum(1 for i in ids if a[i] and not b[i])
    n01 = sum(1 for i in ids if b[i] and not a[i])
    n00 = n - n11 - n10 - n01
    m = n10 + n01
    joint = [i for i in ids if a[i] and b[i]]
    fl = lambda x: max(float(x), SECS_FLOOR)
    logr = [math.log(fl(sb[i]["secs"]) / fl(sa[i]["secs"])) for i in joint]
    eff = paired_bootstrap(logr, alpha, boot, seed)
    dsec = paired_bootstrap([float(sb[i]["secs"]) - float(sa[i]["secs"]) for i in joint], alpha, boot, seed)
    dboot = paired_bootstrap([float(a[i]) - float(b[i]) for i in ids], alpha, boot, seed)
    return {
        "a": run_a["name"], "b": run_b["name"], "kind_a": arm_kind(run_a["prov"]), "kind_b": arm_kind(run_b["prov"]),
        "n": n, "only_in_a": len(sa) - len(common), "only_in_b": len(sb) - len(common), "law_text_mismatch": len(mismatch),
        "both": n11, "a_only": n10, "b_only": n01, "neither": n00, "discordant": m,
        "rate_a": (n11 + n10) / n if n else None, "rate_b": (n11 + n01) / n if n else None,
        "rate_a_cp": list(cp_interval(n11 + n10, n, alpha)), "rate_b_cp": list(cp_interval(n11 + n01, n, alpha)),
        "diff": (n10 - n01) / n if n else None,
        "sign_p": sign_test(n10, n01),
        "discordant_share_a": (n10 / m) if m else None, "discordant_share_a_lcb": cp_lower(n10, m, alpha) if m else None,
        "diff_lcb": diff_lcb(n10, n01, n, alpha), "diff_lcb_cond": diff_lcb_cond(n10, n01, n, alpha),
        "diff_lcb_boot": dboot["lcb"],
        "alpha": alpha, "boot": boot, "seed": seed,
        "effort_n": eff["n"], "effort_logratio_mean": eff["mean"], "effort_logratio_lo": eff["lo"],
        "effort_logratio_hi": eff["hi"], "effort_logratio_lcb": eff["lcb"],
        "effort_secs_saved_mean": dsec["mean"], "effort_secs_saved_lo": dsec["lo"], "effort_secs_saved_hi": dsec["hi"],
        "effort_a_faster": sum(1 for x in logr if x > 0), "effort_b_faster": sum(1 for x in logr if x < 0),
        "effort_sign_p": sign_test(sum(1 for x in logr if x > 0), sum(1 for x in logr if x < 0)),
        "budget_ratio_b_over_a": budget_ratio(run_b, run_a),
        "same_settings": same_settings(run_b, run_a),
        "equal_budget": matched_budget(run_b, run_a),                 # True / False / None (arm's training cost unknown)
    }


def compare_many(run_a: dict, controls: list, alpha: float = 0.05, boot: int = 2000, seed: int = 0) -> dict:
    """arm A against each control, with a Holm correction of the sign tests and simultaneous lower bounds."""
    rows = [paired(run_a, c, alpha, boot, seed) for c in controls]
    m = len(rows)
    adj = holm({k: r["sign_p"] for k, r in enumerate(rows)})
    for k, r in enumerate(rows):
        r["sign_p_holm"] = adj[k]
        r["reject_holm"] = adj[k] <= alpha
        r["diff_lcb_simul"] = diff_lcb(r["a_only"], r["b_only"], r["n"], alpha / m)
        r["diff_lcb_cond_simul"] = diff_lcb_cond(r["a_only"], r["b_only"], r["n"], alpha / m)
    return {"arm": run_a["name"], "controls": [r["b"] for r in rows], "alpha": alpha, "rows": rows,
            "advantage_lcb_vs_all": min((r["diff_lcb_simul"] for r in rows), default=None),
            "advantage_lcb_cond_vs_all": min((r["diff_lcb_cond_simul"] for r in rows), default=None),
            "all_rejected_holm": bool(rows) and all(r["reject_holm"] for r in rows),
            "all_equal_budget": bool(rows) and all(r["equal_budget"] is True for r in rows)}


def format_compare(res: dict) -> str:
    out = [f"arm {res['arm']} against {len(res['rows'])} control(s); alpha {res['alpha']}; one-sided, advantage of the arm",
           f"{'control':28s} {'kind':9s} {'n':>4s} {'both':>5s} {'arm':>4s} {'ctrl':>5s} {'none':>5s} {'diff':>7s} {'sign p':>8s} "
           f"{'Holm p':>8s} {'LCB':>7s} {'LCB sim':>7s} {'LCB boot':>8s} {'matched':>7s} {'cap x':>6s}"]
    for r in res["rows"]:
        ratio = r["budget_ratio_b_over_a"]["total_cap"]
        out.append(f"{r['b'][:28]:28s} {r['kind_b'][:9]:9s} {r['n']:4d} {r['both']:5d} {r['a_only']:4d} {r['b_only']:5d} {r['neither']:5d} "
                   f"{_f(r['diff'], '{:+.3f}'):>7s} {r['sign_p']:8.4f} {r['sign_p_holm']:8.4f} {r['diff_lcb']:+7.3f} "
                   f"{r['diff_lcb_simul']:+7.3f} {_f(r['diff_lcb_boot'], '{:+.3f}'):>8s} {str(r['equal_budget']):>7s} {_f(ratio):>6s}")
    out.append(f"advantage LCB against all controls (simultaneous, exact): {_f(res['advantage_lcb_vs_all'], '{:+.4f}')} (method cp2), "
               f"{_f(res['advantage_lcb_cond_vs_all'], '{:+.4f}')} (method cond; fix one method in advance); "
               f"all sign tests rejected after Holm: {res['all_rejected_holm']}; all controls matched (A7 budget incl. training): "
               f"{res['all_equal_budget']}")
    out.append("matched: the control's total per-law cap (prover cap + GPU share + amortised training) is at least the arm's, "
               "same leg time; None = the arm's training cost is not in prov.json; cap x = control cap / arm cap")
    out.append("effort on jointly solved laws: x = ln(control prover s / arm prover s), x > 0 means the arm was faster")
    out.append(f"{'control':28s} {'n':>4s} {'mean x':>8s} {'CI lo':>8s} {'CI hi':>8s} {'LCB':>8s} {'s saved':>8s} {'arm faster':>10s} "
               f"{'ctrl faster':>11s} {'sign p':>8s}")
    for r in res["rows"]:
        out.append(f"{r['b'][:28]:28s} {r['effort_n']:4d} {_f(r['effort_logratio_mean'], '{:+.3f}'):>8s} {_f(r['effort_logratio_lo'], '{:+.3f}'):>8s} "
                   f"{_f(r['effort_logratio_hi'], '{:+.3f}'):>8s} {_f(r['effort_logratio_lcb'], '{:+.3f}'):>8s} "
                   f"{_f(r['effort_secs_saved_mean'], '{:+.2f}'):>8s} {r['effort_a_faster']:10d} {r['effort_b_faster']:11d} {r['effort_sign_p']:8.4f}")
    for r in res["rows"]:
        if r["law_text_mismatch"] or r["only_in_a"] or r["only_in_b"]:
            out.append(f"note {r['b']}: {r['only_in_a']} laws only in the arm, {r['only_in_b']} only in the control, "
                       f"{r['law_text_mismatch']} ids with different law text (all left out)")
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------- claim checklist
def _axioms(lines):
    """(standard axioms only?, text) from the stored '#print axioms' lines of lean_report.json."""
    if not lines:
        return False, "no axiom report stored"
    used = set()
    for l in lines:
        if "depends on axioms" in l and "[" in l:
            used |= {x.strip() for x in l.split("[", 1)[1].rsplit("]", 1)[0].split(",") if x.strip()}
    bad = used - STD_AXIOMS
    return (not bad), "axioms: " + (", ".join(sorted(used)) or "none") + (f"; NON-STANDARD: {sorted(bad)}" if bad else "")


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _statement_ok(law_text: str, src: str):
    """does the Lean file state THIS law?  True when it starts with ALPS's problem statement of the law (as generated
    by p8.lean_cert.problem_header), proves it as 'theorem solution : Problem.TrivialGoal' and ends with the footer;
    None when the generator cannot be imported or the law text cannot be parsed (then nothing is rechecked)."""
    try:
        from p8 import lean_cert as LC
        from protected.phase5.terms5 import parse_law
        head, foot = LC.problem_header(parse_law(law_text)), LC.FOOTER
    except Exception:
        return None
    return src.startswith(head) and "theorem solution : Problem.TrivialGoal" in src and src.rstrip().endswith(foot.strip())


def _cert_item(run: dict, i: str) -> dict:
    rec = (run["lean"] or {}).get(i)
    if run["lean"] is None:
        return {"key": "certificate", "met": False, "detail": "no lean_report.json (run: python -m p8.arm8 cert --run <run>)"}
    if rec is None:
        return {"key": "certificate", "met": False, "detail": "law not in lean_report.json"}
    if not rec.get("lean_ok"):
        return {"key": "certificate", "met": False, "detail": "Lean did not accept: " + str(rec.get("error") or rec.get("lean_output") or "lean_ok false")[:160]}
    ok_ax, ax = _axioms(rec.get("axioms"))
    f = None
    for cand in ([LAB / rec["file"], run["dir"] / rec["file"]] if rec.get("file") else []) + [run["dir"] / "lean" / f"{i}.lean"]:
        if cand.exists():
            f = cand
            break
    if f is None:
        return {"key": "certificate", "met": False, "detail": f"lean_ok stored, but the certificate file is not on disk; {ax}"}
    sha = _sha(f)
    src = f.read_text(encoding="utf-8", errors="replace")
    words = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", src))
    banned = [w for w in ("sorry", "admit", "native_decide", "sorryAx") if w in words]
    same = str(rec.get("sha256", "")).lower() == sha.lower()
    st = _statement_ok(run["states"][i]["law"], src)
    met = ok_ax and same and not banned and st is not False
    why = ax + f"; sha256 {sha[:16]} " + ("matches the report" if same else "DOES NOT MATCH the report") + \
        (f"; file contains {banned}" if banned else "") + \
        ("; the file does NOT state this law (problem header, 'theorem solution' or footer differ)" if st is False
         else "; the file states this law" if st else "; statement not rechecked")
    return {"key": "certificate", "met": met, "detail": why}


def _prov_item(run: dict, i: str) -> dict:
    prov, miss = run["prov"], []
    miss += [k for k in PROV_KEYS if prov.get(k) is None]
    if not prov.get("symbolic"):
        miss += [k for k in ("model",) if not prov.get(k)]
        if prov.get("adapter") and not prov.get("adapter_sha256"):
            miss.append("adapter_sha256")
    rounds = [h.get("round") for h in run["states"][i].get("history", [])]
    no_text = [r for r in rounds if r not in run["texts"] or i not in (run["texts"][r].get("texts") or {})]
    late, timed = [], 0                                      # A5: the raw proposals are on disk before the prover output
    for r in rounds:
        tf, legs = run["dir"] / f"texts_r{r}.json", list((run["dir"] / "legs").glob(f"r{r}_r*.jsonl"))
        if tf.exists() and legs:
            timed += 1
            if tf.stat().st_mtime > min(f.stat().st_mtime for f in legs) + 1e-3:
                late.append(r)
    met = not miss and not no_text and bool(rounds) and not late
    d = []
    if late:
        d.append(f"texts_r<k>.json is NEWER than the prover output for rounds {late}")
    elif timed:
        d.append(f"proposal files older than the prover output in {timed} round(s)")
    if miss:
        d.append(f"prov.json lacks {miss}")
    if no_text:
        d.append(f"raw proposals missing for rounds {no_text}")
    if not rounds:
        d.append("no round history stored for this law")
    if met:
        d.append(f"prov.json complete; raw proposals stored for rounds {rounds}")
    return {"key": "provenance (A5)", "met": met, "detail": "; ".join(d)}


def _control_items(run: dict, i: str, controls: list) -> list:
    law, items = run["states"][i]["law"], []
    have = [c for c in controls if c["name"] != run["name"] and i in c["states"] and c["states"][i]["law"] == law]
    solved_by = []
    tc = run["prov"].get("train_seconds")
    items.append({"key": "training cost recorded", "met": tc is not None or arm_kind(run["prov"]) != "lora",
                  "detail": f"train_seconds {tc}" if tc is not None else
                  ("not a LoRA arm" if arm_kind(run["prov"]) != "lora" else
                   "prov.json has no train_seconds: A7 counts the LoRA's training cost, so no control can be matched")})
    cap = budget_profile(run)["total_cap"]
    for kind in REQUIRED_CONTROLS:
        cs = [c for c in have if arm_kind(c["prov"]) == kind and matched_budget(c, run) is True]
        fin = [c for c in cs if c["prov"].get("finished")]
        hit = [c["name"] for c in fin if c["states"][i].get("solved")]
        solved_by += hit
        if fin:
            d = f"run(s) {[c['name'] for c in fin]}; " + (f"SOLVED the law: {hit}" if hit else "did not solve the law")
        elif cs:
            d = f"run(s) {[c['name'] for c in cs]} have no 'finished' stamp in prov.json"
        else:
            near = [c["name"] for c in have if arm_kind(c["prov"]) == kind]
            d = (f"no matched run of this kind on this law (arm's total cap per law: {_f(cap)} budget s)"
                 + (f"; unmatched runs: {near}" if near else ""))
        items.append({"key": f"control at matched budget: {kind}", "met": bool(fin), "detail": d})
    # conservative: ANY control run that solved the law counts against the arm's credit, whatever its budget
    solved_by += [c["name"] for c in have if arm_kind(c["prov"]) not in ("oracle", "lora") and c["states"][i].get("solved")]
    big = [c for c in have if ten_times_budget(c, run) is True and c["prov"].get("finished")]
    hit10 = [c["name"] for c in big if c["states"][i].get("solved")]
    if big:
        d = "; ".join(f"{c['name']} (total cap x{budget_ratio(c, run)['total_cap']:.1f}, proposals x"
                      f"{_f(budget_ratio(c, run)['proposals'], '{:.1f}')})" for c in big)
        d += "; " + (f"SOLVED the law: {hit10}" if hit10 else "did not solve the law")
    else:
        d = "no finished symbolic, retrieval or plain run with a total cap (and, unless plain, k*rounds) >= 10 times the arm's"
    items.append({"key": "classical control at 10x budget", "met": bool(big), "detail": d})
    all_present = all(it["met"] for it in items[:len(REQUIRED_CONTROLS) + 2])
    items.append({"key": "no control solved the law", "met": (not solved_by and not hit10) if all_present else (False if (solved_by or hit10) else None),
                  "detail": (f"solved by control(s) {sorted(set(solved_by + hit10))}: credit is shared or the control's" if (solved_by or hit10)
                             else ("none of the required controls solved it" if all_present else "cannot be decided: a required control is missing"))})
    nec = (_read_json(run["dir"] / "necessity.json") or {}).get(i)
    if nec is None or "without_arm_cuts_solved" not in nec:
        items.append({"key": "necessity rerun", "met": False if nec is None else None,
                      "detail": "no entry in necessity.json (rerun the same legs without the arm's cuts)"})
    else:
        ok = nec["without_arm_cuts_solved"] is False
        items.append({"key": "necessity rerun", "met": ok,
                      "detail": ("without the arm's cuts the same legs did NOT solve the law" if ok else
                                 "without the arm's cuts the same legs SOLVED the law: the cuts were not necessary")
                      + f" (replacement {nec.get('replacement')}, written {nec.get('written')})"})
    return items


def _extern_items(run: dict, i: str, today: str) -> list:
    items = []
    rc = (_read_json(run["dir"] / "record_check.json") or {}).get(i)
    if rc is None:
        items.append({"key": "record check", "met": False, "detail": "no entry in record_check.json"})
    else:
        src = rc.get("sources") or {}
        miss = [s for s in RECORD_SOURCES if s not in src]
        closed = [s for s in RECORD_SOURCES if s in src and not src[s].get("open")]
        fresh = str(rc.get("date")) == today                    # A7: open in every record checked ON THE DAY of the claim
        items.append({"key": "record check", "met": not miss and fresh and not closed,
                      "detail": f"dated {rc.get('date')}" + ("" if fresh else f" (NOT today, {today}: repeat it)") + "; "
                      + (f"sources missing: {miss}" if miss else "all five sources present")
                      + (f"; NOT open in: {closed}" if closed else ("; open in every source checked" if not miss else ""))})
    tt = (_read_json(run["dir"] / "tt_check.json") or {}).get(i)
    if tt is None:                                           # p8.hunt8's ledger: tt.jsonl, {"id", "trace_tree", "checked_at"}
        for r in _read_jsonl(run["dir"] / "tt.jsonl"):
            if r.get("id") == i:
                tt = {"verdict": r.get("trace_tree"), "written": r.get("checked_at")}
    items.append({"key": "Trace-Tree check", "met": bool(tt and tt.get("verdict")),
                  "detail": f"verdict '{tt.get('verdict')}' written {tt.get('written')}" if tt else "no entry in tt_check.json or tt.jsonl"})
    aj = (_read_json(run["dir"] / "alps_judge.json") or {}).get(i)
    stale = False
    if aj is None:                                           # p8.hunt8's ledger: judge.jsonl, keyed by id and certificate hash
        sha = str(((run["lean"] or {}).get(i) or {}).get("sha256", "")).lower()
        for r in _read_jsonl(run["dir"] / "judge.jsonl"):
            if r.get("id") == i and "accepted" in r:
                if str(r.get("cert_sha256", "")).lower() == sha and sha:
                    aj = r
                else:
                    stale = True
    items.append({"key": "ALPS judge run", "met": bool(aj and "accepted" in aj),
                  "detail": ("lab checker + ALPS judge accepted" if aj.get("accepted") else "lab checker accepted; ALPS judge did not certify")
                  if aj and "accepted" in aj else ("judge.jsonl has an entry for another certificate hash (stale)" if stale
                                                   else "no entry in alps_judge.json or judge.jsonl")})
    return items


def checklist(run: dict, controls: list, today: str = None) -> dict:
    """per solved law of the run: the A7 conditions that stored files show as met, and the missing ones.  `today`
    (YYYY-MM-DD, default the system clock's date) is the claim day the record check must carry."""
    today = today or datetime.date.today().isoformat()
    out = {}
    for i, s in run["states"].items():
        if not s.get("solved"):
            continue
        items = [_cert_item(run, i), _prov_item(run, i)] + _control_items(run, i, controls) + _extern_items(run, i, today)
        by = {it["key"]: it for it in items}
        missing = [it["key"] for it in items if not it["met"]]
        kind = arm_kind(run["prov"])
        if not by["certificate"]["met"]:
            status = "checker-accepted (prover only); not verified"
        else:
            status = "verified (Lean certificate on disk)"
        if kind != "lora":
            credit = f"result of a control arm ({kind})"
        elif by["no control solved the law"]["met"] is False and "solved by" in by["no control solved the law"]["detail"]:
            credit = "shared or the control's (a control also solved it)"
        elif by["necessity rerun"]["met"] is False and "SOLVED" in by["necessity rerun"]["detail"]:
            credit = "the prover's (the law was solved without the arm's cuts)"
        elif not missing or all(k in ("record check", "Trace-Tree check", "ALPS judge run") for k in missing):
            credit = "LoRA-made conditions met in the stored files" if by["certificate"]["met"] else "controls complete; certificate missing"
        else:
            credit = "not claimable yet"
        out[i] = {"law": s["law"], "cuts": len(s.get("cuts", [])), "prover_secs": s.get("secs"), "arm_kind": kind,
                  "items": items, "missing": missing, "status": status, "credit": credit,
                  "novelty": "new to this system (default wording, A7)"}
    return out


def format_checklist(run_name: str, res: dict) -> str:
    out = [f"claim checklist for run {run_name}: {len(res)} solved law(s); [x] met, [ ] missing or failed, [?] undecidable"]
    for i, r in res.items():
        out.append(f"{i}  {r['law']}   (cuts {r['cuts']}, prover s {r['prover_secs']}, arm kind {r['arm_kind']})")
        for it in r["items"]:
            mark = "x" if it["met"] else ("?" if it["met"] is None else " ")
            out.append(f"   [{mark}] {it['key']}: {it['detail']}")
        out.append(f"   status: {r['status']}; credit: {r['credit']}; wording: {r['novelty']}")
        out.append(f"   missing: {r['missing'] if r['missing'] else 'nothing'}")
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------- command line
def _other_runs(arms, name) -> list:
    return [load_run(d) for d in sorted(Path(arms).glob("*")) if (d / "states.json").exists() and d.name != name]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("cmd", choices=["table", "compare", "checklist"])
    ap.add_argument("--arms", default=str(ARMS))
    ap.add_argument("--a", default=None, help="compare: the arm")
    ap.add_argument("--b", default=None, help="compare: control run(s), comma-separated")
    ap.add_argument("--run", default=None, help="checklist: the run")
    ap.add_argument("--controls", default=None, help="checklist: control runs, comma-separated (default: every other run under --arms)")
    ap.add_argument("--alpha", type=float, default=0.05)
    ap.add_argument("--boot", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--no-texts", dest="no_texts", action="store_true", help="table: do not recompute distinct candidates from texts")
    ap.add_argument("--today", default=None, help="checklist: the claim day YYYY-MM-DD (default: the system clock's date)")
    ap.add_argument("--json", default=None, help="also write the result to this file")
    a = ap.parse_args(argv)
    if a.cmd == "table":
        res = table(a.arms, a.alpha, not a.no_texts)
        print(format_table(res))
    elif a.cmd == "compare":
        if not a.a or not a.b:
            ap.error("compare needs --a and --b")
        ra = load_run(resolve_run(a.a, a.arms))
        res = compare_many(ra, [load_run(resolve_run(x, a.arms)) for x in a.b.split(",") if x], a.alpha, a.boot, a.seed)
        print(format_compare(res))
    else:
        if not a.run:
            ap.error("checklist needs --run")
        r = load_run(resolve_run(a.run, a.arms))
        ctrl = [load_run(resolve_run(x, a.arms)) for x in a.controls.split(",") if x] if a.controls else _other_runs(a.arms, r["name"])
        res = checklist(r, ctrl, a.today)
        print(format_checklist(r["name"], res))
    if a.json:
        Path(a.json).parent.mkdir(parents=True, exist_ok=True)
        Path(a.json).write_text(json.dumps({"cmd": a.cmd, "written": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                                            "args": {k: v for k, v in vars(a).items()}, "result": res}, indent=1), encoding="utf-8")
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)
