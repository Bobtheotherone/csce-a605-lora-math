"""Reviewer's tests of p8.chain2 (2026-11-16): mode multi_c and the ledger key.  No WSL, no Lean: the prover is
replaced by a scripted fake (the fake proof format of tests8/test_chain2.py).
Run from lab/:  python -m pytest -q -p no:cacheprovider tests8/test_chain2_review.py"""
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law
from p8 import chain2 as C2

LAW = "x = (x*y)*x"
C0, C1 = parse_law("x*x = x"), parse_law("x*y = y*x")
NEG0, NEGXY = "m(sK0,sK0) != sK0", "sK0 != sK1"


def fake_proof(used, neg):
    lines, cl = ["% SZS output start Proof for p"], []
    for n, a in enumerate(["law", "lem0", "lem1", "lem2"], 1):
        lines.append(f"fof(f{n},axiom,(\n  ! [X0,X1] : m(X0,X1) = X0),\n  file('/tmp/t/p.p','{a}')).")
        if a in used:
            lines.append(f"fof(f{n + 100},plain,(\n  ( ! [X0,X1] : (m(X0,X1) = X0) )),\n"
                         f"  inference(cnf_transformation,[],[f{n}])).")
            cl.append(f"f{n + 100}")
    lines.append("fof(f50,conjecture,(\n  ! [X0,X1] : X0 = X1),\n  file('/tmp/t/p.p','goal')).")
    lines.append(f"fof(f51,plain,(\n  {neg}),\n  inference(cnf_transformation,[],[f50])).")
    lines.append(f"fof(f99,plain,(\n  $false),\n  inference(superposition,[],[{','.join(cl + ['f51'])}])).")
    lines.append("% SZS output end Proof for p")
    return "\n".join(lines) + "\n"


def install(monkeypatch, script):
    calls = []

    def run_batch(jobs, out_path, workers=5, log=print):
        calls.append((str(out_path), [j["id"] for j in jobs]))
        return {j["id"]: dict(script(j), id=j["id"]) for j in jobs}
    monkeypatch.setattr(C2.T, "run_batch", run_batch)
    return calls


def test_multi_c_tries_x_eq_y_alone_in_the_same_round(monkeypatch, tmp_path):
    def script(job):
        _, kind, strat, _ = job["id"].split("|")
        if kind == "M":                                     # the multi-goal run proves the easy lemma C0 first
            return {"status": "Theorem", "secs": 0.1, "proof": fake_proof({"law"}, NEG0)}
        assert kind == "C" and strat == "D10"               # x = y alone, first strategy only
        return {"status": "Theorem", "secs": 0.3, "proof": fake_proof({"law"}, NEGXY)}
    calls = install(monkeypatch, script)
    st = {"A": C2.new_state(LAW)}
    info = C2.legs2(st, {"A": [C0, C1]}, 1.0, tmp_path, "mc", strategies=("D10", "LRS"), mode="multi_c")
    s = st["A"]
    assert s["solved"] and s["cuts"] == [] and s["proofs"][-1][0] is None      # solved in round 0, no cut kept
    assert len(calls) == 1 and len(calls[0][1]) == 3                             # M x 2 strategies + C x 1
    assert info["collapse_strategies"] == ["D10"] and info["rounds"][0]["solved"] == 1
    assert s["secs"] == pytest.approx(0.1 + 0.1 + 0.3) == C2.ledger_total(s)
    assert C2.prune(s)["chain"] == [s["proofs"][-1]]


def test_multi_c_without_candidates_runs_no_duplicate(monkeypatch, tmp_path):
    calls = install(monkeypatch, lambda job: {"status": "Timeout", "secs": 1.0})
    st = {"A": C2.new_state(LAW)}
    C2.legs2(st, {"A": []}, 1.0, tmp_path, "mc0", strategies=("D10",), mode="multi_c")
    assert [len(c[1]) for c in calls] == [1] and calls[0][1][0].split("|")[1] == "M"
    assert not st["A"]["solved"] and st["A"]["secs"] == 1.0


def test_multi_c_keeps_cut_when_collapse_fails(monkeypatch, tmp_path):
    def script(job):
        _, kind, strat, _ = job["id"].split("|")
        later = "lem0" in job["tptp"]
        if kind == "C":
            return ({"status": "Theorem", "secs": 0.2, "proof": fake_proof({"lem0"}, NEGXY)} if later
                    else {"status": "Timeout", "secs": 1.0})
        return {"status": "Theorem", "secs": 0.1, "proof": fake_proof({"law"}, NEG0)} if not later else \
            {"status": "Timeout", "secs": 1.0}
    install(monkeypatch, script)
    st = {"A": C2.new_state(LAW)}
    info = C2.legs2(st, {"A": [C0, C1]}, 1.0, tmp_path, "mc2", strategies=("D10",), mode="multi_c")
    s = st["A"]
    assert s["solved"] and s["cuts"] == [C0] and [r["new_cuts"] for r in info["rounds"]] == [1, 0]
    assert C2.prune(s)["kept"] == [0]
    assert s["secs"] == pytest.approx(0.1 + 1.0 + 1.0 + 0.2)


def test_same_tag_in_two_folders_is_charged_twice(monkeypatch, tmp_path):
    install(monkeypatch, lambda job: {"status": "Timeout", "secs": 0.5})
    st = {"A": C2.new_state(LAW)}
    C2.legs2(st, {"A": [C0]}, 0.5, tmp_path / "one", "t", strategies=("D10",), mode="multi")
    C2.legs2(st, {"A": [C0]}, 0.5, tmp_path / "two", "t", strategies=("D10",), mode="multi")
    assert len(st["A"]["ledger"]) == 2 and st["A"]["secs"] == 1.0              # two real runs, two charges
    C2.legs2(st, {"A": [C0]}, 0.5, tmp_path / "two", "t", strategies=("D10",), mode="multi")
    assert len(st["A"]["ledger"]) == 2 and st["A"]["secs"] == 1.0              # the same file again: no charge
    assert all(Path(e["key"].rsplit("|", 4)[0]).is_absolute() for e in st["A"]["ledger"])


def test_failed_collapse_run_is_not_repeated_with_the_same_axioms(monkeypatch, tmp_path):
    calls = install(monkeypatch, lambda job: {"status": "Timeout", "secs": 1.0})
    st = {"A": C2.new_state(LAW)}
    C2.legs2(st, {"A": [C0]}, 1.0, tmp_path, "r0", strategies=("D10",), mode="multi_c")
    assert [j.split("|")[1] for j in calls[0][1]] == ["M", "C"] and len(st["A"]["c_failed"]) == 1
    C2.legs2(st, {"A": [C1]}, 1.0, tmp_path, "r1", strategies=("D10",), mode="multi_c")   # next round, same cuts
    assert [j.split("|")[1] for j in calls[1][1]] == ["M"]
    C2.legs2(st, {"A": [C1]}, 2.0, tmp_path, "r2", strategies=("D10",), mode="multi_c")   # a longer b: tried again
    assert [j.split("|")[1] for j in calls[2][1]] == ["M", "C"]
    assert st["A"]["secs"] == pytest.approx(1.0 * 5)


def test_truncated_proof_keeps_every_earlier_cut():
    s = C2.new_state(LAW)
    s["cuts"] = [C0, C1]
    full_last = fake_proof({"lem1"}, NEGXY)
    cut_last = full_last[full_last.index("fof(f2,"):]                  # the start marker and first lines are lost
    assert C2.is_truncated(cut_last) and not C2.is_truncated(full_last)
    s["proofs"] = [(C0, fake_proof({"law"}, NEG0)), (C1, fake_proof({"law"}, NEG0)), (None, full_last)]
    s["solved"] = True
    assert C2.prune(s)["kept"] == [1]
    s["proofs"][-1] = (None, cut_last)
    assert C2.prune(s)["kept"] == [0, 1] and C2.deps(s)[-1] == [0, 1]


def test_unknown_mode_is_refused(tmp_path):
    with pytest.raises(AssertionError):
        C2.legs2({"A": C2.new_state(LAW)}, {"A": [C0]}, 1.0, tmp_path, "x", mode="fast")
