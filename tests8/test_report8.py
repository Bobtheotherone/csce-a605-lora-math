"""Unit tests of p8.report8 on synthetic run directories (created under runs8/agents/report/synth; no prover, no
model, no Lean).  The synthetic 'laws' are commutativity and associativity: labels only, not targets.

  python -m pytest tests8/test_report8.py -q
"""
import hashlib
import json
import math
import random
import shutil
from pathlib import Path

import pytest

from p8 import report8 as R

LAB = Path(__file__).resolve().parents[1]
ROOT = LAB / "runs8" / "agents" / "report" / "synth"
LAWS = ["x*y = y*x", "x*(y*z) = (x*y)*z"]
TEXTS = ["x*x = x", "x*x = x", "(x*x)*x = x", "x*(x*x) = x", "((", "x = x"]      # 3 distinct valid candidates


def fresh(name) -> Path:
    d = ROOT / name
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    return d


def mk_run(arms, name, solved, n=10, prov=None, secs=None, law_fix=None, rounds=2, k=6):
    d = arms / name
    d.mkdir(parents=True)
    states = {}
    for j in range(n):
        i = f"S{j:03d}"
        sol = i in solved
        states[i] = {"law": (law_fix or {}).get(i, LAWS[j % 2]), "cuts": ["x*x = x"] if sol else [], "proofs": [],
                     "secs": (secs or {}).get(i, 2.0 if sol else 8.0), "legs": 2, "solved": sol, "tried": 6,
                     "history": [{"round": r, "proposed": len(TEXTS), "distinct_valid": 3, "new_cuts": 0} for r in range(rounds)]}
    (d / "states.json").write_text(json.dumps(states))
    p = {"arm": name, "model": "Qwen3-4B", "adapter": None, "symbolic": None, "adapter_sha256": None, "seed": 0, "k": k,
         "T": 1.0, "top_p": 0.95, "max_new": 72, "prompt": "p8step-v1", "prompt_head_sha256": "0" * 64, "rounds": rounds,
         "leg_seconds": 2.0, "budget_seconds": 120.0, "started": "synthetic", "n_laws": n, "finished": "synthetic",
         "solved": len(solved)}
    p.update(prov or {})
    (d / "prov.json").write_text(json.dumps(p))
    for r in range(rounds):
        (d / f"texts_r{r}.json").write_text(json.dumps({"round": r, "written": "synthetic", "gen_secs": 1.5,
                                                        "texts": {i: list(TEXTS) for i in states}}))
    return d


def ids(*js):
    return {f"S{j:03d}" for j in js}


LORA = {"adapter": "artifacts/phase8/synthetic", "adapter_sha256": "a" * 64, "train_seconds": 100.0}
BASE = {}
SRAND = {"model": None, "symbolic": "rand"}
SRETR = {"model": None, "symbolic": "retrieval"}
PLAIN = {"model": None, "symbolic": "none"}
CLAIM_DAY = "2026-11-13"


# ------------------------------------------------------------------------------------------------ statistics
def test_sign_test_exact():
    assert R.sign_test(5, 0) == 1 / 32
    assert R.sign_test(3, 1) == 5 / 16
    assert R.sign_test(0, 0) == 1.0
    assert R.sign_test(0, 5) == 1.0
    assert R.sign_test(4, 1) == 6 / 32


def test_clopper_pearson_closed_forms():
    assert R.cp_lower(0, 10, 0.05) == 0.0
    assert R.cp_upper(10, 10, 0.05) == 1.0
    assert abs(R.cp_upper(0, 10, 0.05) - (1 - 0.05 ** 0.1)) < 1e-9
    assert abs(R.cp_lower(10, 10, 0.05) - 0.05 ** 0.1) < 1e-9
    lo, hi = R.cp_interval(0, 10, 0.05)
    assert lo == 0.0 and abs(hi - (1 - 0.025 ** 0.1)) < 1e-9


def test_clopper_pearson_against_scipy():
    st = pytest.importorskip("scipy.stats")
    for x, n in [(1, 7), (3, 20), (17, 44), (150, 438), (437, 438)]:
        for alpha in (0.05, 0.0125):
            assert abs(R.cp_lower(x, n, alpha) - st.beta.ppf(alpha, x, n - x + 1)) < 1e-7
            assert abs(R.cp_upper(x, n, alpha) - st.beta.ppf(1 - alpha, x + 1, n - x)) < 1e-7


def test_binomial_tails():
    assert abs(R.binom_sf(3, 5, 0.5) - 0.5) < 1e-12
    assert abs(R.binom_cdf(2, 5, 0.5) - 0.5) < 1e-12
    assert R.binom_sf(0, 5, 0.3) == 1.0 and R.binom_sf(6, 5, 0.3) == 0.0
    assert abs(R.binom_sf(1, 400, 0.01) - (1 - 0.99 ** 400)) < 1e-12


def test_holm():
    adj = R.holm({"a": 0.01, "b": 0.04, "c": 0.03})
    assert abs(adj["a"] - 0.03) < 1e-12 and abs(adj["c"] - 0.06) < 1e-12 and abs(adj["b"] - 0.06) < 1e-12
    assert R.holm({"a": 0.6, "b": 0.9}) == {"a": 1.0, "b": 1.0}
    assert R.holm({}) == {}


def test_diff_lcb_sign_and_monotone():
    assert R.diff_lcb(20, 0, 40, 0.05) > 0
    assert R.diff_lcb(5, 5, 40, 0.05) < 0
    assert R.diff_lcb(0, 0, 40, 0.05) < 0                      # no evidence is never an advantage
    assert R.diff_lcb(20, 2, 40, 0.01) < R.diff_lcb(20, 2, 40, 0.05) < (20 - 2) / 40
    assert R.diff_lcb(0, 0, 0, 0.05) == -1.0


def test_diff_lcb_coverage_simulation():
    rng, n, p10, p01, reps, cover = random.Random(1), 40, 0.30, 0.10, 200, 0
    for _ in range(reps):
        n10 = n01 = 0
        for _ in range(n):
            u = rng.random()
            n10 += u < p10
            n01 += p10 <= u < p10 + p01
        cover += R.diff_lcb(n10, n01, n, 0.05) <= p10 - p01
    assert cover / reps >= 0.95


def test_diff_lcb_cond():
    assert R.diff_lcb_cond(6, 0, 300, 0.05) > 0 > R.diff_lcb(6, 0, 300, 0.05)       # sharper with few discordant laws
    assert R.diff_lcb_cond(5, 0, 300, 0.05) < 0                                     # 0.025 ** (1/5) < 1/2
    assert R.diff_lcb_cond(0, 0, 40, 0.05) == -R.cp_upper(0, 40, 0.0125)
    assert R.diff_lcb_cond(5, 5, 40, 0.05) < 0 and R.diff_lcb_cond(0, 0, 0, 0.05) == -1.0
    assert R.diff_lcb_cond(30, 2, 100, 0.05) < (30 - 2) / 100
    rng, n, p10, p01, reps, cover = random.Random(2), 100, 0.08, 0.01, 200, 0
    for _ in range(reps):
        n10 = n01 = 0
        for _ in range(n):
            u = rng.random()
            n10 += u < p10
            n01 += p10 <= u < p10 + p01
        cover += R.diff_lcb_cond(n10, n01, n, 0.05) <= p10 - p01
    assert cover / reps >= 0.95


def test_paired_bootstrap():
    z = R.paired_bootstrap([0.0] * 5, 0.05, 200, 0)
    assert z["mean"] == 0.0 and z["lo"] == 0.0 and z["hi"] == 0.0 and z["lcb"] == 0.0
    a, b = R.paired_bootstrap([1.0, 2.0, 3.0, 4.0], 0.05, 500, 7), R.paired_bootstrap([1.0, 2.0, 3.0, 4.0], 0.05, 500, 7)
    assert a == b and a["lo"] <= a["mean"] <= a["hi"] and a["lo"] <= a["lcb"] <= a["mean"]
    one = R.paired_bootstrap([1.5], 0.05, 500, 0)
    assert one["mean"] == 1.5 and one["lo"] is None and one["lcb"] is None
    assert R.paired_bootstrap([], 0.05, 500, 0)["mean"] is None


# ------------------------------------------------------------------------------------------------ run tables
def test_arm_stats_and_table():
    arms = fresh("table")
    d = mk_run(arms, "L1_syn_s0", ids(0, 1, 2), prov=LORA)
    (d / "lean_report.json").write_text(json.dumps({"S000": {"lean_ok": True}, "S001": {"lean_ok": True}, "S002": {"lean_ok": False}}))
    mk_run(arms, "Srand_syn_s0", ids(0), prov=SRAND)
    rows = R.table(arms)
    assert [r["run"] for r in rows] == ["L1_syn_s0", "Srand_syn_s0"]
    r = rows[0]
    assert (r["kind"], r["laws"], r["solved"], r["with_cut"], r["stalled"]) == ("lora", 10, 3, 3, 0)
    assert abs(r["prover_secs_per_law"] - (3 * 2.0 + 7 * 8.0) / 10) < 1e-9
    assert abs(r["secs_to_solution_mean"] - 2.0) < 1e-9
    assert r["proposals"] == 10 * 2 * len(TEXTS) == r["proposals_in_texts"]
    assert abs(r["valid_per_law_round_sum"] - 6.0) < 1e-9
    assert (r["lean_attempted"], r["lean_certified"]) == (3, 2)
    assert abs(r["gen_secs"] - 3.0) < 1e-9 and r["rounds_done"] == 2
    lo, hi = R.cp_interval(3, 10)
    assert (r["solved_cp_lo"], r["solved_cp_hi"]) == (lo, hi)
    assert rows[1]["kind"] == "symbolic" and rows[1]["lean_certified"] is None
    assert abs(r["total_cap_per_law"] - (120.0 + 3.0 / 10 + 100.0 / 10)) < 1e-9          # prover cap + GPU + training
    assert abs(rows[1]["total_cap_per_law"] - (120.0 + 3.0 / 10)) < 1e-9
    if r["distinct_valid_per_law"] is not None:                # needs the lab's term engine
        assert abs(r["distinct_valid_per_law"] - 3.0) < 1e-9
    txt = R.format_table(rows)
    assert "L1_syn_s0" in txt and "2/3" in txt
    assert R.arm_stats(R.load_run(d), use_texts=False)["distinct_valid_per_law"] is None


def test_paired_counts_and_effort():
    arms = fresh("paired")
    a = mk_run(arms, "A", ids(0, 1, 2, 3, 4, 5, 6), prov=LORA, secs={f"S{j:03d}": 2.0 for j in range(7)})
    b = mk_run(arms, "B", ids(0, 1, 2, 9), prov=BASE, secs={"S000": 4.0, "S001": 4.0, "S002": 4.0})
    r = R.paired(R.load_run(a), R.load_run(b), 0.05, 300, 0)
    assert (r["n"], r["both"], r["a_only"], r["b_only"], r["neither"]) == (10, 3, 4, 1, 2)
    assert r["sign_p"] == 6 / 32 and abs(r["diff"] - 0.3) < 1e-12
    assert r["diff_lcb"] == R.diff_lcb(4, 1, 10, 0.05) and r["diff_lcb"] < r["diff"]
    assert r["effort_n"] == 3 and abs(r["effort_logratio_mean"] - math.log(2)) < 1e-12
    assert abs(r["effort_logratio_lo"] - math.log(2)) < 1e-9 and abs(r["effort_logratio_hi"] - math.log(2)) < 1e-9
    assert (r["effort_a_faster"], r["effort_b_faster"]) == (3, 0) and abs(r["effort_secs_saved_mean"] - 2.0) < 1e-12
    assert r["same_settings"] is True and r["kind_a"] == "lora" and r["kind_b"] == "base"
    assert r["equal_budget"] is False                          # same settings, but the arm's training cost is not covered
    back = R.paired(R.load_run(b), R.load_run(a), 0.05, 300, 0)
    assert (back["a_only"], back["b_only"]) == (1, 4) and abs(back["effort_logratio_mean"] + math.log(2)) < 1e-12
    assert back["sign_p"] == sum(math.comb(5, i) for i in range(1, 6)) / 32


def test_effort_bootstrap_on_varied_times():
    arms = fresh("effort")
    rng = random.Random(3)
    n = 40
    sa = {f"S{j:03d}": round(1.0 + 3.0 * rng.random(), 2) for j in range(n)}
    sb = {i: round(2.0 * v * math.exp(0.2 * (rng.random() - 0.5)), 2) for i, v in sa.items()}       # the control needs about twice as long
    a = R.load_run(mk_run(arms, "A", ids(*range(n)), n=n, prov=LORA, secs=sa))
    b = R.load_run(mk_run(arms, "B", ids(*range(n)), n=n, prov=BASE, secs=sb))
    r = R.paired(a, b, 0.05, 1000, 0)
    assert r["effort_n"] == n and (r["both"], r["a_only"], r["b_only"]) == (n, 0, 0) and r["sign_p"] == 1.0
    assert r["effort_logratio_lo"] < r["effort_logratio_mean"] < r["effort_logratio_hi"]
    assert r["effort_logratio_lo"] <= r["effort_logratio_lcb"] and r["effort_logratio_lcb"] > 0.5
    assert abs(r["effort_logratio_mean"] - math.log(2)) < 0.1 and r["effort_logratio_hi"] - r["effort_logratio_lo"] < 0.1
    assert r["effort_a_faster"] == n and r["effort_sign_p"] == 0.5 ** n
    exact = sum(math.log(sb[i] / sa[i]) for i in sa) / n
    assert abs(r["effort_logratio_mean"] - exact) < 1e-12
    assert R.paired(a, b, 0.05, 1000, 0) == r and R.paired(a, b, 0.05, 1000, 1)["effort_logratio_lo"] != r["effort_logratio_lo"]


def test_paired_leaves_out_mismatched_laws():
    arms = fresh("mismatch")
    a = mk_run(arms, "A", ids(0, 1), n=6)
    b = mk_run(arms, "B", ids(0), n=8, law_fix={"S001": "x*x = x*x*x"})
    r = R.paired(R.load_run(a), R.load_run(b))
    assert (r["n"], r["law_text_mismatch"], r["only_in_a"], r["only_in_b"]) == (5, 1, 0, 2)
    assert (r["both"], r["a_only"], r["b_only"]) == (1, 0, 0)


def test_compare_many_holm_and_budget():
    arms = fresh("many")
    a = R.load_run(mk_run(arms, "L1", ids(*range(0, 14)), n=20, prov=LORA))              # cap 120 + 3/20 + 100/20
    c1 = R.load_run(mk_run(arms, "L0", ids(0, 1), n=20, prov={**BASE, "budget_seconds": 125.0}))
    c2 = R.load_run(mk_run(arms, "Srand", ids(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19), n=20, prov={**SRAND, "budget_seconds": 125.0}))
    c3 = R.load_run(mk_run(arms, "Sretr", ids(0, 1, 2, 3), n=20, prov={**SRETR, "budget_seconds": 60.0}))
    res = R.compare_many(a, [c1, c2, c3], 0.05, 200, 0)
    ps = [r["sign_p"] for r in res["rows"]]
    assert ps == [R.sign_test(12, 0), R.sign_test(3, 1), R.sign_test(10, 0)]
    adj = R.holm(dict(enumerate(ps)))
    assert [r["sign_p_holm"] for r in res["rows"]] == [adj[0], adj[1], adj[2]]
    assert [r["reject_holm"] for r in res["rows"]] == [True, False, True] and res["all_rejected_holm"] is False
    sim = [R.diff_lcb(12, 0, 20, 0.05 / 3), R.diff_lcb(3, 1, 20, 0.05 / 3), R.diff_lcb(10, 0, 20, 0.05 / 3)]
    assert [r["diff_lcb_simul"] for r in res["rows"]] == sim and res["advantage_lcb_vs_all"] == min(sim)
    assert all(r["diff_lcb_simul"] <= r["diff_lcb"] for r in res["rows"])
    assert [r["equal_budget"] for r in res["rows"]] == [True, True, False] and res["all_equal_budget"] is False
    assert [r["same_settings"] for r in res["rows"]] == [False, False, False]
    assert "Holm" in R.format_compare(res)
    nolog = R.load_run(mk_run(arms, "L1x", ids(0), n=20, prov={k: v for k, v in LORA.items() if k != "train_seconds"}))
    assert R.matched_budget(c1, nolog) is None and R.paired(nolog, c1)["equal_budget"] is None   # training cost unknown


def test_budget_profile_and_kinds():
    arms = fresh("kinds")
    lo = R.load_run(mk_run(arms, "L1", set(), n=4, prov={**LORA, "amortize_laws": 400}))
    p = R.budget_profile(lo)
    assert (p["kind"], p["proposals"]) == ("lora", 12) and abs(p["train_per_law"] - 0.25) < 1e-12
    assert abs(p["total_cap"] - (120.0 + 0.75 + 0.25)) < 1e-12
    pl = R.load_run(mk_run(arms, "P1", set(), n=4, prov={**PLAIN, "budget_seconds": 121.0, "k": 0}))
    assert R.budget_profile(pl)["kind"] == "plain" and R.matched_budget(pl, lo) is True       # proposals not required
    assert R.ten_times_budget(pl, lo) is False
    p10 = R.load_run(mk_run(arms, "P10", set(), n=4, prov={**PLAIN, "budget_seconds": 1210.0, "k": 0}))
    assert R.ten_times_budget(p10, lo) is True
    l0big = R.load_run(mk_run(arms, "L0big", set(), n=4, prov={**BASE, "budget_seconds": 5000.0, "rounds": 40}))
    assert R.matched_budget(l0big, lo) is True and R.ten_times_budget(l0big, lo) is False     # base is not classical
    other_b = R.load_run(mk_run(arms, "Sb", set(), n=4, prov={**SRAND, "budget_seconds": 500.0, "leg_seconds": 5.0}))
    assert R.matched_budget(other_b, lo) is False                                              # another leg time
    one_call = R.load_run(mk_run(arms, "P1one", set(), n=4, prov={**PLAIN, "budget_seconds": 121.0, "leg_seconds": 121.0, "k": 0}))
    assert R.matched_budget(one_call, lo) is True              # a plain control may spend its cap in one prover call
    for sym, kind in (("rand", "symbolic"), ("enum", "symbolic"), ("retrieval", "retrieval"), ("cutlib", "retrieval"),
                      ("lib", "retrieval"), ("none", "plain"), ("oracle", "oracle")):
        assert R.arm_kind({"symbolic": sym}) == kind, sym


# ------------------------------------------------------------------------------------------------ claim checklist
def lean_src(law_text) -> str:
    """a synthetic certificate FILE with the real problem statement of the law (never compiled; the body is a stub)."""
    try:
        from p8 import lean_cert as LC
        from protected.phase5.terms5 import parse_law
        return LC.problem_header(parse_law(law_text)) + "theorem solution : Problem.TrivialGoal := by\n  synthetic_stub\n" + LC.FOOTER
    except Exception:
        return "theorem t : True := trivial\n#print axioms t\n"


def test_checklist_certificate_must_state_the_law():
    arms, d = mk_claim_world("claim_statement")
    assert R._statement_ok(LAWS[0], lean_src(LAWS[0])) in (True, None)
    if R._statement_ok(LAWS[0], lean_src(LAWS[0])) is None:
        pytest.skip("p8.lean_cert not importable")
    assert R._statement_ok(LAWS[0], lean_src(LAWS[1])) is False and R._statement_ok(LAWS[1], lean_src(LAWS[1])) is True
    assert "states this law" in run_checklist(arms, d)["S000"]["items"][0]["detail"]
    f = d / "lean" / "S000.lean"
    f.write_text(lean_src(LAWS[1]), encoding="utf-8")                       # a valid-looking certificate of ANOTHER law
    rep = json.loads((d / "lean_report.json").read_text())
    rep["S000"]["sha256"] = hashlib.sha256(f.read_bytes()).hexdigest()
    (d / "lean_report.json").write_text(json.dumps(rep))
    res = run_checklist(arms, d)["S000"]
    assert "certificate" in res["missing"] and "does NOT state this law" in res["items"][0]["detail"]
    assert "matches the report" in res["items"][0]["detail"]


ARM_CAP = 120.0 + 3.0 / 4 + 100.0 / 4          # the claim world's L1: prover cap + GPU share + training share = 145.75
MATCH = {"budget_seconds": 145.0}               # + 0.75 GPU share of the synthetic texts = 145.75: matched


def mk_claim_world(name, with_10x=True, srand_solves=("S001",)):
    arms = fresh(name)
    d = mk_run(arms, "L1", ids(0, 1), n=4, prov=LORA)
    mk_run(arms, "L0", set(), n=4, prov={**BASE, **MATCH})
    mk_run(arms, "Srand", set(srand_solves), n=4, prov={**SRAND, **MATCH})
    mk_run(arms, "Sretr", set(), n=4, prov={**SRETR, **MATCH})
    mk_run(arms, "P1", set(), n=4, prov={**PLAIN, **MATCH, "k": 0})
    if with_10x:
        mk_run(arms, "Srand10", set(), n=4, prov={**SRAND, "budget_seconds": 10 * ARM_CAP}, rounds=20)
    (d / "necessity.json").write_text(json.dumps({"S000": {"without_arm_cuts_solved": False, "replacement": "none",
                                                           "written": "synthetic"}}))
    (d / "lean").mkdir()
    f = d / "lean" / "S000.lean"
    f.write_text(lean_src(LAWS[0]), encoding="utf-8")
    (d / "lean_report.json").write_text(json.dumps({
        "S000": {"law": LAWS[0], "lean_ok": True, "axioms": ["'t' does not depend on any axioms"],
                 "sha256": hashlib.sha256(f.read_bytes()).hexdigest(), "file": "lean/S000.lean"},
        "S001": {"law": LAWS[1], "lean_ok": False, "error": "CertError: synthetic"}}))
    (d / "record_check.json").write_text(json.dumps({"S000": {"date": "2026-11-13", "sources": {
        s: {"open": True, "ref": "synthetic"} for s in R.RECORD_SOURCES}}}))
    (d / "tt_check.json").write_text(json.dumps({"S000": {"verdict": "not found", "written": "synthetic"}}))
    (d / "alps_judge.json").write_text(json.dumps({"S000": {"accepted": True, "written": "synthetic"}}))
    return arms, d


def run_checklist(arms, d, today=CLAIM_DAY):
    run = R.load_run(d)
    return R.checklist(run, R._other_runs(arms, run["name"]), today)


def test_checklist_complete_and_shared():
    arms, d = mk_claim_world("claim_full")
    res = run_checklist(arms, d)
    assert set(res) == {"S000", "S001"}
    assert res["S000"]["missing"] == [] and res["S000"]["status"].startswith("verified")
    assert res["S000"]["credit"] == "LoRA-made conditions met in the stored files"
    assert all(it["met"] is True for it in res["S000"]["items"])
    miss = res["S001"]["missing"]
    assert {"certificate", "record check", "Trace-Tree check", "ALPS judge run", "no control solved the law",
            "necessity rerun"} <= set(miss)
    assert res["S001"]["credit"].startswith("shared") and res["S001"]["status"].startswith("checker-accepted")
    txt = R.format_checklist("L1", res)
    assert "[x] certificate" in txt and "[ ] certificate" in txt and "Srand" in txt


def test_checklist_missing_controls():
    arms, d = mk_claim_world("claim_no10x", with_10x=False)
    res = run_checklist(arms, d)["S000"]
    assert "classical control at 10x budget" in res["missing"] and "no control solved the law" in res["missing"]
    assert res["credit"] == "not claimable yet"
    by = {it["key"]: it for it in res["items"]}
    assert by["no control solved the law"]["met"] is None
    shutil.rmtree(arms / "L0")
    res = run_checklist(arms, d)["S000"]
    assert "control at matched budget: base" in res["missing"]
    only = R.checklist(R.load_run(d), [], CLAIM_DAY)["S000"]
    assert {"control at matched budget: base", "control at matched budget: symbolic", "control at matched budget: retrieval",
            "control at matched budget: plain"} <= set(only["missing"])


def test_checklist_unmatched_controls_and_training_cost():
    arms, d = mk_claim_world("claim_unmatched", with_10x=False)   # (a 10x symbolic run would also be a matched one)
    for c in ("L0", "Srand", "Sretr", "P1"):                    # same settings as the arm, but no training share
        p = json.loads((arms / c / "prov.json").read_text())
        p["budget_seconds"] = 120.0
        (arms / c / "prov.json").write_text(json.dumps(p))
    res = run_checklist(arms, d)["S000"]
    assert {"control at matched budget: base", "control at matched budget: symbolic"} <= set(res["missing"])
    assert res["credit"] == "not claimable yet"
    p = json.loads((d / "prov.json").read_text())
    del p["train_seconds"]
    (d / "prov.json").write_text(json.dumps(p))
    by = {it["key"]: it for it in run_checklist(arms, d)["S000"]["items"]}
    assert by["training cost recorded"]["met"] is False and "no control can be matched" in by["training cost recorded"]["detail"]


def test_checklist_ten_times_needs_both_budgets():
    arms, d = mk_claim_world("claim_10x_partial", with_10x=False)
    mk_run(arms, "Srand10", set(), n=4, prov={**SRAND, "budget_seconds": 10 * ARM_CAP}, rounds=2)   # 10x seconds, 1x proposals
    res = run_checklist(arms, d)["S000"]
    assert "classical control at 10x budget" in res["missing"]


def test_checklist_necessity_and_stale_record_check():
    arms, d = mk_claim_world("claim_necessity")
    (d / "necessity.json").write_text(json.dumps({"S000": {"without_arm_cuts_solved": True, "replacement": "none",
                                                           "written": "synthetic"}}))
    res = run_checklist(arms, d)["S000"]
    assert "necessity rerun" in res["missing"] and res["credit"].startswith("the prover's")
    (d / "necessity.json").unlink()
    res = run_checklist(arms, d)["S000"]
    assert "necessity rerun" in res["missing"] and res["credit"] == "not claimable yet"
    arms, d = mk_claim_world("claim_stale")
    res = run_checklist(arms, d, today="2026-11-16")["S000"]
    by = {it["key"]: it for it in res["items"]}
    assert by["record check"]["met"] is False and "NOT today" in by["record check"]["detail"]
    assert res["missing"] == ["record check"] and res["credit"] == "LoRA-made conditions met in the stored files"


def test_checklist_certificate_tamper_and_axioms():
    arms, d = mk_claim_world("claim_tamper")
    f = d / "lean" / "S000.lean"
    f.write_text(f.read_text(encoding="utf-8") + "-- edited after the report\n", encoding="utf-8")
    res = run_checklist(arms, d)["S000"]
    assert "certificate" in res["missing"] and "DOES NOT MATCH" in res["items"][0]["detail"]
    f.write_text("theorem t : True := by sorry\n", encoding="utf-8")
    rep = json.loads((d / "lean_report.json").read_text())
    rep["S000"]["sha256"] = hashlib.sha256(f.read_bytes()).hexdigest()
    (d / "lean_report.json").write_text(json.dumps(rep))
    assert "certificate" in run_checklist(arms, d)["S000"]["missing"]
    assert R._axioms(["'t' depends on axioms: [propext, Quot.sound]"])[0] is True
    assert R._axioms(["'t' depends on axioms: [propext, sorryAx]"])[0] is False
    assert R._axioms([])[0] is False


def test_checklist_control_arm_and_record_gaps():
    arms, d = mk_claim_world("claim_gaps", srand_solves=("S000",))
    rc = json.loads((d / "record_check.json").read_text())
    del rc["S000"]["sources"]["forum"]
    rc["S000"]["sources"]["github"]["open"] = False
    (d / "record_check.json").write_text(json.dumps(rc))
    res = run_checklist(arms, d)["S000"]
    by = {it["key"]: it for it in res["items"]}
    assert by["record check"]["met"] is False and "forum" in by["record check"]["detail"] and "github" in by["record check"]["detail"]
    assert by["no control solved the law"]["met"] is False and res["credit"].startswith("shared")
    ctrl = R.checklist(R.load_run(arms / "Srand"), [], CLAIM_DAY)
    assert set(ctrl) == {"S000"} and ctrl["S000"]["credit"].startswith("result of a control arm")


def test_checklist_reads_hunt8_ledgers_and_time_order():
    import os
    arms, d = mk_claim_world("claim_hunt8")
    for f in ("tt_check.json", "alps_judge.json"):
        (d / f).unlink()
    sha = json.loads((d / "lean_report.json").read_text())["S000"]["sha256"]
    (d / "tt.jsonl").write_text(json.dumps({"id": "S000", "trace_tree": "not found", "checked_at": "synthetic"}) + "\n")
    (d / "judge.jsonl").write_text(json.dumps({"id": "S000", "cert_sha256": "f" * 64, "accepted": True, "checked_at": "synthetic"}) + "\n")
    by = {it["key"]: it for it in run_checklist(arms, d)["S000"]["items"]}
    assert by["Trace-Tree check"]["met"] is True and by["ALPS judge run"]["met"] is False and "stale" in by["ALPS judge run"]["detail"]
    (d / "judge.jsonl").write_text(json.dumps({"id": "S000", "cert_sha256": sha, "accepted": False, "checked_at": "synthetic"}) + "\n")
    by = {it["key"]: it for it in run_checklist(arms, d)["S000"]["items"]}
    assert by["ALPS judge run"]["met"] is True and "did not certify" in by["ALPS judge run"]["detail"]
    (d / "legs").mkdir()
    leg = d / "legs" / "r0_r0.jsonl"
    leg.write_text("{}\n")
    t0 = (d / "texts_r0.json").stat().st_mtime
    os.utime(leg, (t0 + 5, t0 + 5))
    by = {it["key"]: it for it in run_checklist(arms, d)["S000"]["items"]}
    assert by["provenance (A5)"]["met"] is True and "older than the prover output in 1 round" in by["provenance (A5)"]["detail"]
    os.utime(leg, (t0 - 5, t0 - 5))
    by = {it["key"]: it for it in run_checklist(arms, d)["S000"]["items"]}
    assert by["provenance (A5)"]["met"] is False and "NEWER" in by["provenance (A5)"]["detail"]
    assert R.arm_kind({"symbolic": "oracle"}) == "oracle" and R.arm_kind({"control_kind": "retrieval", "model": "m"}) == "retrieval"
    assert R.arm_kind({}) == "unknown"


def test_table_notes_unchecked_round():
    arms = fresh("lost_round")
    d = mk_run(arms, "L1", ids(0), n=3)
    (d / "texts_r2.json").write_text(json.dumps({"round": 2, "written": "synthetic", "gen_secs": 1.0, "texts": {"S000": ["x*x = x"]}}))
    rows = R.table(arms)
    assert rows[0]["proposals_in_texts"] == rows[0]["proposals"] + 1 and "note L1" in R.format_table(rows)


def test_cli_writes_json():
    arms, d = mk_claim_world("cli")
    out = ROOT / "cli" / "out"
    assert R.main(["table", "--arms", str(arms), "--json", str(out / "table.json")]) == 0
    assert R.main(["compare", "--arms", str(arms), "--a", "L1", "--b", "L0,Srand,Sretr", "--boot", "100", "--json", str(out / "compare.json")]) == 0
    assert R.main(["checklist", "--arms", str(arms), "--run", "L1", "--today", CLAIM_DAY, "--json", str(out / "checklist.json")]) == 0
    t = json.loads((out / "table.json").read_text())
    assert t["cmd"] == "table" and len(t["result"]) == 6
    c = json.loads((out / "compare.json").read_text())
    assert c["result"]["controls"] == ["L0", "Srand", "Sretr"] and len(c["result"]["rows"]) == 3
    k = json.loads((out / "checklist.json").read_text())
    assert set(k["result"]) == {"S000", "S001"}


def test_real_smoke_run_if_present():
    d = LAB / "runs8" / "arms" / "smoke_dev_s0"
    if not (d / "states.json").exists():
        pytest.skip("no smoke run")
    r = R.arm_stats(R.load_run(d))
    assert r["laws"] == 6 and r["solved"] == 0 and r["kind"] == "lora"
    assert r["proposals"] == r["proposals_in_texts"] == 6 * 2 * 16
    assert R.checklist(R.load_run(d), []) == {}
