"""Unit tests of p8.ttt8 on SYNTHETIC run directories (no prover, no model, no GPU, no target law)."""
import json
import math
import random

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import steps8 as S
from p8 import ttt8 as TT


def eq(t):
    return show_law(parse_law(t))


def proof(tag, used, unused=()):
    """a minimal Vampire-style TPTP refutation whose core uses the axioms named in `used`."""
    lines, core, n = [f"% tag {tag}", "% SZS output start Proof for p"], [], 1
    for name in list(used) + list(unused):
        lines.append(f"fof(f{n},axiom,(\n  ! [X0,X1] : m(X0,X1) = X0),\n  file('/tmp/t/p.p','{name}')).")
        if name in used:
            core.append(f"f{n}")
        n += 1
    lines.append(f"fof(f{n},plain,(\n  $false),\n  inference(subsumption_resolution,[],[{','.join(core)}])).")
    lines.append("% SZS output end Proof for p")
    return "\n".join(lines) + "\n"


A = [eq("x*x = x"), eq("x*(y*x) = x"), eq("(x*y)*x = y*x")]
B = [eq("x*y = x"), eq("(x*y)*z = x")]
UNPROVED = eq("x*y = y*x")


def make_run(d):
    PA = [proof("a0", ["law"]), proof("a1", ["law", "lem0"]), proof("a2", ["law"], ["lem0", "lem1"]), proof("aF", ["law", "lem1"], ["lem2"])]
    PB = [proof("b0", ["law"]), proof("b1", ["law", "lem0"])]
    st = {
        "LA": {"law": "x = (y*x)*x", "cuts": A, "proofs": [[A[0], PA[0]], [A[1], PA[1]], [A[2], PA[2]], [None, PA[3]]], "secs": 5.8,
               "legs": 5, "solved": True, "history": [{"round": 0, "new_cuts": 2}, {"round": 1, "new_cuts": 1}]},
        "LB": {"law": "x = y*(x*y)", "cuts": B, "proofs": [[B[0], PB[0]], [B[1], PB[1]]], "secs": 7.3, "legs": 4, "solved": False,
               "history": [{"round": 0, "new_cuts": 1}, {"round": 1, "new_cuts": 1}]},
        "LC": {"law": "x = (x*y)*(y*y)", "cuts": [], "proofs": [], "secs": 4.0, "legs": 2, "solved": False, "history": []},
        "LD": {"law": "x = y*(y*x)", "cuts": [eq("x*x = x*y")], "proofs": [[eq("x*x = x*y"), "Time limit reached, no proof"]],
               "secs": 2.0, "legs": 1, "solved": False, "history": [{"round": 0, "new_cuts": 1}]},
        "LE": {"law": "x = (y*y)*x", "cuts": [eq("x*x = y*y")], "proofs": [[eq("x*x = y*y"), proof("e0", ["law", "lem5"])]],
               "secs": 2.0, "legs": 1, "solved": False, "history": [{"round": 0, "new_cuts": 1}]},
    }
    d.mkdir(parents=True, exist_ok=True)
    (d / "states.json").write_text(json.dumps(st))
    (d / "prov.json").write_text(json.dumps({"arm": "synth", "leg_seconds": 1.0, "budget_seconds": 20.0, "adapter_sha256": "ab" * 32}))
    tx0 = {"LA": [A[0], A[1], UNPROVED, "junk((", "x = y"], "LB": [B[0], UNPROVED, UNPROVED, "x*y = z"],
           "LC": [UNPROVED] * 4, "LD": [eq("x*x = x*y")], "LE": [eq("x*x = y*y")]}
    tx1 = {"LA": [A[2], A[0], UNPROVED], "LB": [B[1], eq("x*(y*z) = x")], "LC": [UNPROVED, eq("x*(x*x) = x")]}
    (d / "texts_r0.json").write_text(json.dumps({"round": 0, "gen_secs": 10.0, "texts": tx0}))
    (d / "texts_r1.json").write_text(json.dumps({"round": 1, "gen_secs": 6.0, "texts": tx1}))
    lg = d / "legs"
    lg.mkdir(exist_ok=True)

    def leg(name, recs):
        (lg / name).write_text("\n".join(json.dumps(r) for r in recs) + "\n")
    T, X = "Theorem", "Timeout"
    leg("r0_r0.jsonl", [{"id": "LA|D10", "status": T, "secs": 0.2, "proof": PA[0]}, {"id": "LA|LRS", "status": T, "secs": 0.3, "proof": proof("a0lrs", ["law"])},
                        {"id": "LB|D10", "status": T, "secs": 0.5, "proof": PB[0]}, {"id": "LB|LRS", "status": X, "secs": 1.0}])
    leg("r0_r1.jsonl", [{"id": "LA|D10", "status": X, "secs": 1.0}, {"id": "LA|LRS", "status": T, "secs": 0.6, "proof": PA[1]},
                        {"id": "LB|D10", "status": X, "secs": 1.0}, {"id": "LB|LRS", "status": X, "secs": 1.0}])
    leg("r0_r2.jsonl", [{"id": "LA|D10", "status": X, "secs": 1.0}, {"id": "LA|LRS", "status": X, "secs": 1.0}])
    leg("r1_r0.jsonl", [{"id": "LA|D10", "status": T, "secs": 0.1, "proof": PA[2]}, {"id": "LA|LRS", "status": X, "secs": 1.0},
                        {"id": "LB|D10", "status": T, "secs": 0.8, "proof": PB[1]}, {"id": "LB|LRS", "status": X, "secs": 1.0}])
    leg("r1_r1.jsonl", [{"id": "LA|D10", "status": T, "secs": 0.3, "proof": PA[3]}, {"id": "LA|LRS", "status": T, "secs": 0.3, "proof": proof("aFl", ["law"])},
                        {"id": "LB|D10", "status": X, "secs": 1.0}, {"id": "LB|LRS", "status": X, "secs": 1.0}])
    return TT.load_run(d)


@pytest.fixture()
def run(tmp_path):
    return make_run(tmp_path / "synth_s0")


def test_used_axioms():
    assert TT.used_axioms(proof("t", ["law", "lem1"], ["lem0"])) == {"law", "lem1"}
    assert TT.used_axioms("no refutation here") is None


def test_only_certified_cuts_become_rows(run):
    facts = TT.cut_facts(run)
    assert sorted((f["law_id"], f["j"]) for f in facts) == [("LA", 0), ("LA", 1), ("LA", 2), ("LB", 0), ("LB", 1)]
    assert run["dropped"] == 2                                   # LD: no refutation; LE: its proof names a later cut
    rows, info = TT.build_rows(facts)
    cuts = {"x = (y*x)*x": set(A), "x = y*(x*y)": set(B)}
    assert rows and all(r["target"] in cuts[r["law"]] for r in rows)
    assert all(r["target"] != UNPROVED for r in rows) and all(r["weight"] > 0 for r in rows)
    assert abs(sum(r["weight"] for r in rows) / len(rows) - 1.0) < 1e-4
    assert info["certified_cuts"] == 5 and info["laws"] == 2


def test_core_closure_and_rewards(run):
    f = {(x["law_id"], x["j"]): x for x in TT.cut_facts(run)}
    assert f[("LA", 1)]["in_core"] and f[("LA", 0)]["in_core"] and not f[("LA", 2)]["in_core"]
    assert f[("LB", 0)]["used_later"] == 1 and not f[("LB", 0)]["in_core"] and not f[("LB", 0)]["solved"]
    R = {k: TT.reward(v)[0] for k, v in f.items()}
    assert R[("LA", 0)] == pytest.approx(1 + 2 + 0.25 * 0.75 + 0.5 * 0.2)       # core, leg 0.5 s of 2 s, next leg 1.6 s
    assert R[("LA", 1)] == pytest.approx(1 + 2 + 0.25 * 0.2)                    # next leg timed out
    assert R[("LA", 2)] == pytest.approx(1 + 0.25 + 0.25 * 0.45 + 0.5 * 0.7)    # solved chain, cut not used
    assert R[("LB", 0)] == pytest.approx(1 + 1 + 0.25 * 0.25)                   # used by a later cut
    assert R[("LB", 1)] == pytest.approx(1 + 0.25 * 0.1)
    assert TT.reward(f[("LA", 0)], {**TT.DEFAULT, "require_lean": True})[0] < R[("LA", 0)]   # no Lean report: no core bonus


def test_prompt_format_and_contexts(run):
    rows, _ = TT.build_rows(TT.cut_facts(run))
    assert all(set(r) == {"prompt", "target", "law", "weight", "prov"} and r["prov"]["format"] == TT.ROW_FORMAT for r in rows)
    by = {(r["prov"]["law_id"], r["prov"]["cut_index"], r["prov"]["context"]): r for r in rows}
    assert by[("LA", 1, "proposal")]["prompt"] == S.prompt("x = (y*x)*x", [])            # proposed in round 0: nothing known
    assert by[("LA", 1, "chain")]["prompt"] == S.prompt("x = (y*x)*x", [A[0]])
    assert by[("LB", 1, "proposal")]["prompt"] == S.prompt("x = y*(x*y)", [B[0]])
    assert len({(r["prompt"], r["target"]) for r in rows}) == len(rows)
    flat = TT.materialise(rows, mult=4, seed=1)
    assert set(flat[0]) == {"prompt", "target", "law"} and len(flat) >= len(rows)
    mixed, mi = TT.mix([{"prompt": "p%d" % i, "target": "x*x = x", "law": "l"} for i in range(1000)], flat, 0.25, 0)
    assert abs(mi["new_frac"] - 0.25) < 0.01 and len(mixed) == mi["new"] + mi["base"]


def test_baseline_leaves_the_own_law_out(run):
    facts = TT.cut_facts(run)
    R1 = [TT.reward(f)[0] for f in facts]
    R2 = [TT.reward(f, {**TT.DEFAULT, "a_core": 9.0})[0] for f in facts]         # changes law LA's rewards only
    b1, b2 = TT.baselines(facts, R1), TT.baselines(facts, R2)
    for f, x, y in zip(facts, b1, b2):
        assert (x == pytest.approx(y)) == (f["law_id"] == "LA")
    i = next(k for k, f in enumerate(facts) if (f["law_id"], f["j"]) == ("LA", 0))
    assert b1[i] == pytest.approx(1 + 1 + 0.25 * 0.25)                           # the only other depth-0 cut: LB's first


def test_cap_keeps_distinct_targets(tmp_path):
    cuts = [eq("x*" * (i + 1) + "x = x") for i in range(20)]
    st = {"BIG": {"law": "x = (y*x)*x", "cuts": cuts, "proofs": [[c, proof("c%d" % i, ["law"])] for i, c in enumerate(cuts)],
                  "secs": 9.0, "legs": 20, "solved": False, "history": [{"round": r, "new_cuts": 5} for r in range(4)]},
          "ONE": {"law": "x = y*(x*y)", "cuts": [B[0]], "proofs": [[B[0], proof("o", ["law"])]], "secs": 1.0, "legs": 1,
                  "solved": False, "history": [{"round": 0, "new_cuts": 1}]}}
    d = tmp_path / "cap_s0"
    d.mkdir()
    (d / "states.json").write_text(json.dumps(st))
    facts = TT.cut_facts(TT.load_run(d))
    rows, info = TT.build_rows(facts, {"cap_rows": 8})
    big = [r for r in rows if r["prov"]["law_id"] == "BIG"]
    assert len(big) == 8 and len({r["target"] for r in big}) == 8               # distinct targets before second contexts
    _, tight = TT.build_rows(facts, {"cap_rows": 8, "cap_law_weight": 2.0})
    _, loose = TT.build_rows(facts, {"cap_rows": 8, "cap_law_weight": 1e9})
    assert tight["max_law_share"] < loose["max_law_share"]


def test_diversity_metrics_and_alarm(run, tmp_path):
    d = TT.diversity(run)
    assert [r["round"] for r in d["rounds"]] == [0, 1] and d["rounds"][0]["laws"] == 5
    one = {"name": "collapsed", "texts": {0: {"texts": {"L": [UNPROVED] * 8}}}}
    many = {"name": "spread", "texts": {0: {"texts": {"L": [eq("x*" * (i + 1) + "x = x") for i in range(8)]}}}}
    c, s = TT.diversity(one)["rounds"][0], TT.diversity(many)["rounds"][0]
    assert c["distinct"] == 1 and c["hill1"] == pytest.approx(1.0) and c["top1_share"] == 1.0
    assert s["distinct"] == 8 and s["hill1"] == pytest.approx(8.0) and s["distinct_frac"] == 1.0
    assert TT.collapse_alarm(TT.diversity(one), TT.diversity(many))["alarm"] is True
    assert TT.collapse_alarm(TT.diversity(many), TT.diversity(many))["alarm"] is False


def test_tanh_bound_and_gate():
    rng = random.Random(0)
    worst = 0.0
    for _ in range(4000):
        q, eps = rng.random(), rng.random() * 3
        odds = q / (1 - q) * math.exp(-eps)                       # the certified odds fall by exactly e^-eps
        q2 = odds / (1 + odds)
        assert q - q2 <= TT.one_draw_bound(eps) + 1e-12
        worst = max(worst, (q - q2) / TT.one_draw_bound(eps)) if eps > 0.01 else worst
    assert worst > 0.99                                           # the bound is attained (at Q = 1/(1+e^(-eps/2)))
    assert TT.one_draw_bound(TT.eps_for_delta(0.05)) == pytest.approx(0.05)
    g = TT.retention_gate([0.5, 0.2, 1e-9], [0.49, 0.2, 0.0], delta=0.05)
    assert not g["stop"] and g["kept"] == 2 and g["measured_mean_drop"] <= g["bound_mean_drop"]
    g = TT.retention_gate([0.5, 0.2], [0.30, 0.2], delta=0.05)
    assert g["stop"] and g["measured_max_drop"] <= g["bound_one_draw"] + 1e-12
    assert TT.retention_gate([0.5], [0.9])["eps_max"] == 0.0      # a gain is never a fall
    assert TT.cert_mass([math.log(0.2), math.log(0.3)]) == pytest.approx(0.5)
    assert TT.break_even(1000.0, 30.0, 20.0) == pytest.approx(100.0) and TT.break_even(1000.0, 20.0, 30.0) is None


def test_entropic_weights():
    w, eta = TT.entropic_weights([1.0, 1.0, 1.0, 5.0], ess_floor=0.5)
    assert TT.ess(w) >= 2.0 - 1e-6 and eta > 0 and w[3] > w[0] and sum(w) == pytest.approx(4.0)
    w, eta = TT.entropic_weights([2.0, 2.0, 2.0])
    assert w == pytest.approx([1.0, 1.0, 1.0])


def test_ttt_plan_and_ledger(run):
    jobs = TT.ttt_plan(run, secs_per_step=1.5, seed=0)
    assert [j["law_id"] for j in jobs] == ["LB"]                  # LA is solved; LC, LD, LE have no certified cuts
    j = jobs[0]
    assert all(r["target"] in B for r in j["rows"]) and sum(r["weight"] for r in j["rows"]) == pytest.approx(2.0)
    assert j["steps"] >= 1 and j["est_train_secs"] == pytest.approx(1.5 * j["steps"]) and j["eligible"]
    led = TT.ledger(run, shared_train_secs=100.0, ttt_secs={"LB": j["est_train_secs"]})
    p = led["per_law"]
    assert p["LB"]["ttt"] == j["est_train_secs"] and all(p[i]["ttt"] == 0.0 for i in p if i != "LB")
    assert p["LA"]["gen"] == pytest.approx(10.0 / 5 + 6.0 / 3) and p["LD"]["gen"] == pytest.approx(2.0)
    assert led["total"]["gen"] == pytest.approx(16.0) and led["total"]["train_share"] == pytest.approx(100.0)
    assert led["total"]["total"] == pytest.approx(sum(e["total"] for e in p.values()), abs=0.01)
    assert led["total"]["prover"] == pytest.approx(5.8 + 7.3 + 4.0 + 2.0 + 2.0)
    big = TT.ttt_plan(run, secs_per_step=1000.0)[0]
    assert not big["eligible"]


# ---------------------------------------------------------------- added at the takeover (2026-11-16)
def test_serendipity_legs_are_not_rounds(tmp_path):
    d = tmp_path / "ser_s0"
    run = make_run(d)
    before = run["legs"]
    (d / "legs" / "ser0_r0.jsonl").write_text(json.dumps({"id": "LA|D10", "status": "Theorem", "secs": 9.0,
                                                          "proof": proof("ser", ["law"])}) + "\n")
    after = TT.load_run(d)["legs"]
    assert after == before                                        # hunt8's ser<n>_r<k>.jsonl files are ignored


def test_carried_cuts_bounds_and_skip(tmp_path):
    d = tmp_path / "car_s0"
    make_run(d)
    st = json.loads((d / "states.json").read_text())
    st["LA"]["carried_cuts"] = 1                                   # A[0] came from the previous loop round
    st["LA"]["history"] = [{"round": 0, "new_cuts": 1}, {"round": 1, "new_cuts": 1}]
    (d / "states.json").write_text(json.dumps(st))
    run = TT.load_run(d)
    fa = {f["j"]: f for f in TT.cut_facts(run) if f["law_id"] == "LA"}
    assert sorted(fa) == [1, 2]                                    # the carried cut is not harvested again
    assert fa[1]["round"] == 0 and fa[1]["known_proposal"] == [A[0]] and fa[2]["round"] == 1
    allf = {f["j"]: f for f in TT.cut_facts(run, skip_carried=False) if f["law_id"] == "LA"}
    assert sorted(allf) == [0, 1, 2] and allf[0]["carried"] and not allf[1]["carried"]


def test_admissible_is_the_one_firewall_rule():
    assert TT.admissible({}, False) is True                       # non-target: always
    assert TT.admissible({"solved": True, "lean_ok": True}, True) is False            # target, no flag
    assert TT.admissible({"solved": True, "lean_ok": True}, True, True) is True       # target, certified chain, flag
    assert TT.admissible({"solved": False, "lean_ok": True}, True, True) is False     # an unsolved chain never
    assert TT.admissible({"solved": True, "lean_ok": False}, True, True) is False     # no Lean certificate: never
    r = TT.make_row("p", "t", "l", 2.0, law_id="X", kind="cut")
    assert r["weight"] == 2.0 and r["prov"]["format"] == TT.ROW_FORMAT and r["prov"]["law_id"] == "X"


def test_kl_anchor_on_cpu():
    torch = pytest.importorskip("torch")
    g = torch.Generator().manual_seed(0)
    a, b = torch.randn(5, 50, generator=g), torch.randn(5, 50, generator=g)
    lp = torch.log_softmax(a, -1)
    assert float(TT.kl_to_frozen(a, lp)) == pytest.approx(0.0, abs=1e-6)
    full = float(TT.kl_to_frozen(b, lp))
    idx, top = TT.freeze_topk(a, 8)
    coarse = float(TT.kl_to_frozen_topk(b, idx, top))
    assert 0.0 <= coarse <= full + 1e-5                           # the cached top-k form is a lower bound
    idx, top = TT.freeze_topk(a, 50)
    assert float(TT.kl_to_frozen_topk(b, idx, top)) == pytest.approx(full, abs=1e-4)
    b.requires_grad_(True)
    TT.kl_to_frozen_topk(b, *TT.freeze_topk(a, 8)).backward()
    assert b.grad is not None and float(b.grad.abs().sum()) > 0
