"""Tests of the iterate8 / ttt8 consolidation (2026-11-16 takeover): one row format, one firewall rule, one ledger.
SYNTHETIC run directories only: no prover, no Lean, no model, no GPU, no target law.
  python -m pytest -q -p no:cacheprovider tests8/test_iterate_consolidated.py     (from lab/, PYTHONPATH = lab/compat;lab)"""
import json

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import iterate8 as I
from p8 import steps8 as S
from p8 import ttt8 as TT


def eq(t):
    return show_law(parse_law(t))


def proof(tag, used, unused=()):
    """a minimal Vampire-style refutation whose core uses the axioms named in `used`."""
    lines, core, n = [f"% tag {tag}", "% SZS output start Proof for p"], [], 1
    for name in list(used) + list(unused):
        lines.append(f"fof(f{n},axiom,(\n  ! [X0,X1] : m(X0,X1) = X0),\n  file('/tmp/t/p.p','{name}')).")
        if name in used:
            core.append(f"f{n}")
        n += 1
    lines.append(f"fof(f{n},plain,(\n  $false),\n  inference(subsumption_resolution,[],[{','.join(core)}])).")
    lines.append("% SZS output end Proof for p")
    return "\n".join(lines) + "\n"


LAW_S, LAW_U = "x = (y*x)*x", "x = y*(x*y)"            # small synthetic texts (not from any law set)
CS = [eq("x*x = x"), eq("x*(y*x) = x")]
CU = [eq("x*y = x")]


def make_arm(d):
    d.mkdir(parents=True, exist_ok=True)
    PS = [proof("s0", ["law"]), proof("s1", ["law", "lem0"]), proof("sF", ["law", "lem1"])]
    st = {"S": {"law": LAW_S, "cuts": CS, "proofs": [[CS[0], PS[0]], [CS[1], PS[1]], [None, PS[2]]], "secs": 3.0,
                "legs": 3, "solved": True, "tried": 9, "history": [{"round": 0, "new_cuts": 2}]},
          "U": {"law": LAW_U, "cuts": CU + [eq("x*x = y*y")], "proofs": [[CU[0], proof("u0", ["law"])],
                                                                       [eq("x*x = y*y"), "no refutation here"]],
                "secs": 4.0, "legs": 2, "solved": False, "tried": 7, "history": [{"round": 0, "new_cuts": 2}]}}
    (d / "states.json").write_text(json.dumps(st))
    (d / "prov.json").write_text(json.dumps({"arm": "synth", "leg_seconds": 1.0, "budget_seconds": 20.0}))
    (d / "lean_report.json").write_text(json.dumps({"S": {"lean_ok": True, "sha256": "cd" * 32}}))
    (d / "texts_r0.json").write_text(json.dumps({"round": 0, "gen_secs": 4.0,
                                                 "texts": {"S": CS + ["junk(("], "U": CU + [eq("x*y = y*x")] * 3}}))
    (d / "legs").mkdir(exist_ok=True)
    (d / "legs" / "r0_r0.jsonl").write_text(json.dumps({"id": "S|D10", "status": "Theorem", "secs": 0.2, "proof": PS[0]}) + "\n")
    return d


def test_harvest_uniform_and_ttt_share_the_row_format(tmp_path):
    arm = make_arm(tmp_path / "arm")
    u = I.harvest_run(arm, rnd=2)
    t = I.harvest_run(arm, rnd=2, weighting="ttt")
    for h in (u, t):
        assert h["rows"] and all(set(r) == {"prompt", "target", "law", "weight", "prov"} for r in h["rows"])
        assert all(r["prov"]["format"] == TT.ROW_FORMAT and r["prov"]["round"] == 2 for r in h["rows"])
    # uniform: every stored cut (Vampire proved each one when chain.legs appended it), weight 1
    assert sorted(r["target"] for r in u["rows"] if r["prov"]["kind"] == "cut") == sorted(CS + CU + [eq("x*x = y*y")])
    assert all(r["weight"] == 1.0 for r in u["rows"])
    # ttt: the cut whose stored text holds no refutation is dropped; weights differ; arm round kept apart
    cut_t = [r for r in t["rows"] if r["prov"]["kind"] == "cut"]
    assert eq("x*x = y*y") not in {r["target"] for r in cut_t} and t["stats"]["ttt_dropped_uncertified"] == 1
    assert {r["target"] for r in cut_t} == set(CS + CU) and all(r["prov"]["arm_round"] == 0 for r in cut_t)
    assert len({r["weight"] for r in cut_t}) > 1
    s_rows = [r for r in cut_t if r["prov"]["law_id"] == "S"]
    assert all(r["prov"]["solved"] and r["prov"]["lean_ok"] and r["prov"]["lean_sha256"] == "cd" * 32 for r in s_rows)
    with pytest.raises(ValueError):
        I.harvest_run(arm, rnd=0, weighting="nonsense")


def test_merge_materialises_weights_and_applies_the_one_rule(tmp_path):
    arm = make_arm(tmp_path / "arm")
    rows = I.harvest_run(arm, rnd=0, weighting="ttt")["rows"]
    tr, dv, prov, info = I.merge_rows([], [], rows, set(), new_repeat=4)
    n_train = sum(1 for q in prov if q["split"] == "train")
    assert info["added_train"] == n_train and len(tr) >= n_train          # every admitted row at least once
    assert all(set(r) == {"prompt", "target", "law"} for r in tr + dv)   # what p8.lora8 reads
    tr2 = I.merge_rows([], [], rows, set(), new_repeat=4)[0]
    assert tr == tr2                                                      # deterministic (idempotent stage)
    bad = {K.key(parse_law(LAW_S)), K.key(parse_law(LAW_U))}             # pretend both laws are targets
    _, _, prov, info = I.merge_rows([], [], rows, bad)
    assert prov == [] and info["excluded"]["firewall"] == len(rows)
    _, _, prov, _ = I.merge_rows([], [], rows, bad, allow_certified_targets=True)
    assert prov and all(q["law_id"] == "S" and q["solved"] and q["lean_ok"] for q in prov)   # certified chain only


def test_new_frac_replay_mixture(tmp_path):
    arm = make_arm(tmp_path / "arm")
    rows = I.harvest_run(arm, rnd=0)["rows"]
    base = [{"prompt": "p%d" % i, "target": "x*x = x", "law": "x = y*(y*x)"} for i in range(2000)]
    tr0, _, _, info0 = I.merge_rows(base, [], rows, set())
    assert len(tr0) == len(base) + info0["new_copies"] and info0["mix"] is None
    tr, _, _, info = I.merge_rows(base, [], rows, set(), new_frac=0.25)
    assert info["mix"]["new"] == info0["new_copies"] and abs(info["mix"]["new_frac"] - 0.25) < 0.05
    assert len(tr) == info["mix"]["new"] + info["mix"]["base"] < len(tr0)
    assert tr == I.merge_rows(base, [], rows, set(), new_frac=0.25)[0]  # seeded: the stage stays idempotent


def test_one_ledger_has_the_ttt_view_and_test_time_seconds(tmp_path):
    loop = tmp_path / "loop"
    arm = make_arm(loop / "r0" / "arm")
    (loop / "laws.json").write_text(json.dumps({"laws": {"S": LAW_S, "U": LAW_U}, "holdout": []}))
    (loop / "r0" / "stage.json").write_text(json.dumps({"sample": {"done": True, "attempts": [{"wall_secs": 5.0}]}}))
    cfg = {"name": "t", "dry_run": True, "rounds": 1, "model": "m", "adapter0": None, "adapter_root": "x"}
    e = I.ledger_entry(cfg, loop, 0)
    assert e["laws_run"] == 2 and e["laws_solved"] == 1 and e["prover_seconds"] == 7.0
    assert e["gpu_seconds_ttt"] == 0.0 and e["cost_view"]["per_law_total"]["prover"] == pytest.approx(7.0)
    assert e["diversity"][0]["laws"] == 2 and e["distinct_candidates"] == 4
    (loop / "r0" / "ttt_secs.json").write_text(json.dumps({"U": 3.5}))
    led = I.write_ledger(cfg, loop)
    assert led["rounds"][0]["gpu_seconds_ttt"] == 3.5 and led["totals"]["gpu_seconds_ttt"] == 3.5
    assert led["rounds"][0]["cost_view"]["per_law_total"]["ttt"] == pytest.approx(3.5)
    assert led["totals"]["prover_seconds"] == 7.0                         # charged once, in the round that spent it
    assert led["before_round_0"] == {}                                    # dry run: no adapter 0


def test_adapter0_training_is_charged_before_round_0(tmp_path):
    ad = tmp_path / "step-r0"
    ad.mkdir()
    (ad / "train_info.json").write_text(json.dumps({"seconds_this_run": 1234.5, "lora_sha256": "ef" * 32}))
    loop = tmp_path / "loop"
    loop.mkdir()
    cfg = {"name": "t", "dry_run": False, "rounds": 1, "model": "m", "adapter0": str(ad), "adapter_root": "x"}
    led = I.write_ledger(cfg, loop)
    assert led["before_round_0"]["gpu_seconds_train_adapter0"] == 1234.5
    assert led["before_round_0"]["adapter0_sha256"] == "ef" * 32 and led["rounds"] == []
