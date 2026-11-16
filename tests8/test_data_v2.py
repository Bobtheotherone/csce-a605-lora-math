"""Tests of p8.steps8_v2 (CPU only, no prover, no model).  Run from lab/:  python -m pytest tests8/test_data_v2.py -q"""
import json
import random

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import steps8 as S
from p8 import steps8_v2 as V

PROOFS = [
    {"law": "x = (y*x)*((x*z)*y)", "strategy": "D10",
     "lemmas": ["(x*y)*((y*z)*x) = y", "x*((y*z)*x) = (z*y)*y", "x*x = x", "x*y = x*z", "(x*y)*z = x*z", "x*y = x", "x*y = z", "x = y"]},
    {"law": "x = y*((x*x)*y)", "strategy": "D10", "lemmas": ["x*x = y*y", "x*y = z", "x = y"]},
]


def test_kinds_and_keys():
    assert V.kind("x*x = x") == "idempotent" and V.kind("x = x*x") == "idempotent"
    assert V.kind("x*y = x") == "left projection" and V.kind("x*y = y") == "right projection"
    assert V.kind("x*y = z*w") == "constant product" and V.kind("x*x = y*y") == "constant square"
    assert V.kind("x*y = z") == "one-step collapse" and V.kind("x = y*y") == "one-step collapse"
    assert V.kind("(x*y)*x = z*z") == "constant term" and V.kind("(x*y)*x = y") == "variable side"
    assert V.okey("x*y = z") == V.okey("x = y*z")
    assert V.small_strong("x*y = x") and not V.small_strong("(x*y)*x = y")
    # reviewer's fix (2026-11-16): an equation equivalent to x = y is not counted as a small strong lemma
    assert not V.small_strong("x*y = z") and not V.small_strong("x = y*y") and V.small_strong("x*x = y*y")


def test_mirror_is_an_involution_and_keeps_the_class():
    for t in ["x = (y*x)*((x*z)*y)", "(x*y)*z = x*z", "x*((y*z)*x) = (z*y)*y", "x*x = x"]:
        m = V.mirror_text(t)
        assert V.mirror_text(m) == show_law(parse_law(t))
        assert K.key(parse_law(m)) == K.key(parse_law(t))
        assert S.is_dev(m) == S.is_dev(t)
    assert V.mirror_text("x*y = x") == "x*y = y"


def test_select_known():
    ks = ["(x*y)*z = x*z", "x*x = x", "x*(y*z) = (x*y)*x", "(x*y)*(z*x) = x*z", "x*(x*y) = (x*x)*y"]
    assert V.select_known(ks, "recent") == ks[-3:]
    assert V.select_known(ks, "mixed") == ["x*x = x"] + ks[-2:]
    assert V.select_known(ks[:2], "mixed") == ks[:2] and V.select_known([], "mixed") == []
    assert V.prompt_v2("x = y*x", ks, "recent") == S.prompt("x = y*x", ks)
    assert V.prompt_v2("x = y*x", ks, "mixed").count("Derived: ") == 3


def test_usable_drops_collapse_copies_and_big_lemmas():
    u = V.usable(PROOFS[0]["law"], PROOFS[0]["lemmas"] + ["x = (y*x)*((x*z)*y)", "x = x*x"])
    assert "x = y" not in u and "x*y = z" not in u and "x = (y*x)*((x*z)*y)" not in u
    assert u.count("x*x = x") == 1 and "x = x*x" not in u                    # same equation, other orientation
    assert "x*y = z" in V.usable(PROOFS[0]["law"], PROOFS[0]["lemmas"], drop_collapse=False)
    big = "x = " + "(" * 20 + "x" + "*y)" * 20
    assert big not in V.usable(PROOFS[0]["law"], [big])


def test_needed_on_a_small_dag():
    par = {"f1": ("file", []), "f2": ("superposition", ["f1", "f1"]), "f3": ("superposition", ["f2", "f1"]),
           "f4": ("superposition", ["f2", "f1"]), "f5": ("superposition", ["f3", "f4"]), "f6": ("subsumption_resolution", ["f5"])}
    dag = (par, "f6", {"A": {"f2"}, "B": {"f3"}, "C": {"f5"}})
    assert V.needed(dag) == 5
    assert V.needed(dag, {"f5"}) == 1 and V.needed(dag, {"f3"}) == 4 and V.needed(dag, {"f3", "f4"}) == 2
    row = {"law": "x = y*x", "lemmas": ["A", "B", "C", "x = y"]}
    idx = {w: i for i, w in enumerate(row["lemmas"])}
    assert V.gain_need(row, dag, idx, [], "C") == (4, 5, "dag")             # C removes f2..f5
    assert V.gain_need(row, dag, idx, ["A"], "B") == (1, 4, "dag")          # f2 is shared with f4: B alone saves one step
    assert V.gain_need(row, None, idx, ["A"], "C") == (2, 3, "pos")


def test_build_rows_shape_dedup_and_weights():
    rows = V.dedup(V.build_v2(PROOFS, None, seed=3))
    assert rows and len({(e["prompt"], e["target"]) for e in rows}) == len(rows)
    for e in rows:
        assert e["prompt"].startswith(S.HEAD) and e["prompt"].endswith("Derived:")
        assert e["prompt"] == S.prompt(e["law"], e["known"]) and len(e["known"]) <= 3
        assert e["target"] not in e["known"] and e["target"] != "x = y" and V.kind(e["target"]) != "one-step collapse"
        assert 0.25 <= e["w"] <= 1.0 and 1 <= e["gain"] <= e["need"]
        assert e["bucket"] == V.bucket(e["n_lemmas"]) and set(e["target"]) <= S.ALPHABET
        src = next(p for p in PROOFS if p["law"] == e["law"])
        pos = [src["lemmas"].index(w) for w in e["known"] + [e["target"]]]
        assert pos == sorted(pos)                                              # known lines and target in proof order
    for p in PROOFS:
        assert sum(1 for e in rows if e["law"] == p["law"] and not e["known"]) >= 1   # an empty-context row per law
    assert V.build_v2(PROOFS, None, seed=3) == V.build_v2(PROOFS, None, seed=3)    # deterministic


def test_dual_rows_and_curriculum():
    rows = V.build_v2(PROOFS, None, seed=1)
    du = V.dual_rows(rows)
    assert len(du) == len(rows)
    for e, d in zip(rows, du):
        assert d["aug"] == "dual" and d["law"] == V.mirror_text(e["law"]) and d["target"] == V.mirror_text(e["target"])
        assert d["prompt"] == S.prompt(d["law"], d["known"]) and S.is_dev(d["law"]) == S.is_dev(e["law"])
    assert V.curriculum(rows, 4) == rows and all(e["bucket"] <= 1 for e in V.curriculum(rows, 1))
    assert V.bucket(3) == 0 and V.bucket(4) == 1 and V.bucket(12) == 2 and V.bucket(25) == 4


def test_orient_is_one_text_per_equation():
    assert V.orient("x = x*y") == V.orient("x*y = x") == "x*y = x"
    assert V.orient("x*y = y*x") == V.orient("y*x = x*y") == "x*y = y*x"
    assert V.orient("x*x = (y*x)*x") == "(x*y)*y = y*y"
    rows = V.oriented(V.build_v2(PROOFS, None, seed=1))
    assert all(e["prompt"] == S.prompt(e["law"], e["known"]) and V.orient(e["target"]) == e["target"] for e in rows)


def test_firewall_rejects_a_blocked_class():
    rows = V.build_v2(PROOFS, None, seed=1)
    assert V.assert_firewall(rows, bad=set()) == len(rows)
    try:
        V.assert_firewall(rows, bad={K.key(parse_law(PROOFS[0]["law"]))})
    except AssertionError:
        return
    raise AssertionError("the firewall assertion did not fire")


def test_written_files_split_and_firewall():
    """the files a run of `python -m p8.steps8_v2 rows` wrote (skipped when they are not there)."""
    f = V.OUT / "step_rows_v2_recent.json"
    if not f.exists():
        return
    bad = K.firewall_keys()
    tr = json.loads(f.read_text())
    dv = json.loads((V.OUT / "step_rows_v2_recent_dev.json").read_text())
    du = json.loads((V.OUT / "step_rows_v2_recent_dual.json").read_text())
    assert V.assert_firewall(tr, bad) == len(tr) and V.assert_firewall(dv, bad) == len(dv) and V.assert_firewall(du, bad) == len(du)
    cls = lambda rows: {K.key(parse_law(t)) for t in {e["law"] for e in rows}}
    assert not cls(dv) & cls(du) and cls(tr) == cls(du)
    assert all(not S.is_dev(t) for t in {e["law"] for e in du}) and all(S.is_dev(t) for t in {e["law"] for e in dv})
    v1dev = {e["law"] for e in json.loads((V.DATA / "step_rows_dev.json").read_text())}
    assert not v1dev & {e["law"] for e in du}                                   # v1's held-out laws stay held out
    for e in random.Random(0).sample(du, 300):
        assert e["prompt"] == S.prompt(e["law"], e["known"])
