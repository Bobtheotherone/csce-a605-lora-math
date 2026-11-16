"""Tests of p8.chain2 (no WSL, no GPU; Lean only when CHAIN2_LEAN=1).  The prover is replaced by a scripted fake
that returns Vampire-style TPTP refutations.  Run from lab/:  python -m pytest tests8/test_chain2.py -q"""
import copy
import json
import os
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import chain2 as C2

AGENT = Path(__file__).resolve().parent.parent / "runs8" / "agents" / "chain2"
LAW = "x = (x*y)*x"
C0, C1, C2_ = parse_law("x*x = x"), parse_law("x*y = y*x"), parse_law("x*(y*y) = x")
NEG0, NEG1, NEGXY = "m(sK0,sK0) != sK0", "m(sK0,sK1) != m(sK1,sK0)", "sK0 != sK1"


def fake_proof(used, neg):
    """a refutation in Vampire's TPTP output format that uses the axioms named in `used` and the negated goal."""
    lines, cl = ["% SZS output start Proof for p"], []
    for n, a in enumerate(["law", "lem0", "lem1", "lem2", "lem3"], 1):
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
        calls.append((Path(out_path).name, [j["id"] for j in jobs]))
        return {j["id"]: dict(script(j), id=j["id"]) for j in jobs}
    monkeypatch.setattr(C2.T, "run_batch", run_batch)
    return calls


def test_charge_once():
    s = C2.new_state(LAW)
    s["secs"] = 1.5                                                 # charged earlier, by p8.chain.legs
    assert C2.charge(s, "f.jsonl|a", 0.25, status="Theorem")
    assert not C2.charge(s, "f.jsonl|a", 0.25, status="Theorem")    # the same run is never charged twice
    assert C2.charge(s, "f.jsonl|b", 0.5, status="Timeout")
    assert s["secs0"] == 1.5 and len(s["ledger"]) == 2
    assert s["secs"] == 2.25 == C2.ledger_total(s)
    json.dumps(s["ledger"])


def test_used_axioms_and_prune():
    assert C2.used_axioms(fake_proof({"law"}, NEG0)) == {"law"}
    assert C2.used_axioms(fake_proof({"law", "lem1"}, NEGXY)) == {"law", "lem1"}
    s = C2.new_state(LAW)
    s["cuts"] = [C0, C1, C2_]
    s["proofs"] = [(C0, fake_proof({"law"}, NEG0)), (C1, fake_proof({"law", "lem0"}, NEG1)),
                   (C2_, fake_proof({"law"}, "m(sK0,m(sK1,sK1)) != sK0")), (None, fake_proof({"lem1"}, NEGXY))]
    s["solved"] = True
    pr = C2.prune(s)
    assert pr["deps"] == [[], [0], [], [1]]
    assert pr["kept"] == [0, 1] and pr["dropped"] == [2]
    assert [g for g, _ in pr["chain"]] == [C0, C1, None]
    bad = copy.deepcopy(s)
    bad["proofs"][0] = (C0, fake_proof({"law", "lem1"}, NEG0))      # a cut proved from a later cut: refused
    with pytest.raises(ValueError):
        C2.prune(bad)
    unfinished = copy.deepcopy(s)
    unfinished["proofs"].pop()
    with pytest.raises(ValueError):
        C2.prune(unfinished)


def test_legs2_single(monkeypatch, tmp_path):
    def script(job):
        kind = job["id"].split("|")[1]
        later = "lem0" in job["tptp"]
        if kind == "C" and later:
            return {"status": "Theorem", "secs": 0.2, "proof": fake_proof({"law", "lem0"}, NEGXY)}
        if kind == "G0" and not later:
            return {"status": "Theorem", "secs": 0.1, "proof": fake_proof({"law"}, NEG0)}
        return {"status": "Timeout", "secs": 0.5}
    calls = install(monkeypatch, script)
    st = {"A": C2.new_state(LAW)}
    info = C2.legs2(st, {"A": [C0, C1, C0]}, 0.5, tmp_path, "t", strategies=("D10",), mode="single")
    s = st["A"]
    assert s["solved"] and [show_law(c) for c in s["cuts"]] == [show_law(C0)]
    assert len(s["proofs"]) == 2 and s["proofs"][-1][0] is None
    assert [len(c[1]) for c in calls] == [3, 2]                     # duplicate candidate dropped; C + 2, then C + 1
    assert len(s["ledger"]) == 5 and info["runs"] == 5 and info["driver_calls"] == 2
    assert s["secs"] == pytest.approx(0.5 + 0.1 + 0.5 + 0.2 + 0.5) == info["prover_secs"]
    assert C2.prune(s)["kept"] == [0]
    # the same legs again over the same result files: the same runs, so nothing is charged a second time
    before = s["secs"]
    s["solved"], s["cuts"], s["proofs"] = False, [], []
    info2 = C2.legs2(st, {"A": [C0, C1]}, 0.5, tmp_path, "t", strategies=("D10",), mode="single")
    assert s["solved"] and s["secs"] == before and len(s["ledger"]) == 5 and info2["prover_secs"] == 0
    # states of this format go through chain's dump / load unchanged
    C2.dump_states(st, tmp_path / "s.json")
    back = C2.load_states(tmp_path / "s.json")
    assert back["A"]["ledger"] == s["ledger"] and back["A"]["cuts"] == s["cuts"]


def test_legs2_multi_uses_every_proof(monkeypatch, tmp_path):
    def script(job):
        _, kind, strat, _ = job["id"].split("|")
        assert kind == "M"
        if "lem1" in job["tptp"]:
            if strat == "D10":
                return {"status": "Theorem", "secs": 0.3, "proof": fake_proof({"lem1"}, NEGXY)}
            return {"status": "Timeout", "secs": 2.0}
        if strat == "D10":
            return {"status": "Theorem", "secs": 0.1, "proof": fake_proof({"law"}, NEG0)}
        return {"status": "Theorem", "secs": 0.2, "proof": fake_proof({"law"}, NEG1)}
    calls = install(monkeypatch, script)
    st = {"A": C2.new_state(LAW), "B": C2.new_state(LAW)}
    st["B"]["solved"] = True                                        # solved laws are left alone
    info = C2.legs2(st, {"A": [C0, C1], "B": [C0]}, 2.0, tmp_path, "m", strategies=("D10", "LRS"), mode="multi")
    s = st["A"]
    assert s["solved"] and s["cuts"] == [C0, C1]                    # both strategies' proofs became cuts in round 0
    assert [c["strategy"] for c in s["cut_info"]] == ["D10", "LRS"]
    assert len(calls) == 2 and all(len(c[1]) == 2 for c in calls)
    assert s["secs"] == pytest.approx(0.1 + 0.2 + 0.3 + 2.0) and s["legs"] == 2
    assert st["B"]["legs"] == 0 and "ledger" not in st["B"]
    pr = C2.prune(s)
    assert pr["kept"] == [1] and pr["dropped"] == [0]
    assert [r["new_cuts"] for r in info["rounds"]] == [2, 0] and info["rounds"][1]["solved"] == 1


def test_missing_records_are_charged_at_the_timeout(monkeypatch, tmp_path):
    monkeypatch.setattr(C2.T, "run_batch", lambda jobs, out_path, workers=5, log=print: {})
    st = {"A": C2.new_state(LAW)}
    C2.legs2(st, {"A": [C0]}, 1.0, tmp_path, "x", strategies=("D10", "LRS"), mode="multi")
    assert st["A"]["secs"] == 2.0 and {e["status"] for e in st["A"]["ledger"]} == {"Missing"}
    assert not st["A"]["solved"] and st["A"]["cuts"] == []


@pytest.mark.parametrize("tag", ["multi", "single", "hybrid"])
def test_real_states_prune_and_translate(tag):
    """the stored runs on non-target development laws: every solved chain prunes and still translates to Lean."""
    f = AGENT / f"states_{tag}.json"
    if not f.exists():
        pytest.skip("no stored run")
    n = 0
    for i, s in C2.load_states(f).items():
        assert s["secs"] == C2.ledger_total(s)
        if not s["solved"]:
            continue
        pr = C2.prune(s)
        assert set(pr["kept"]) | set(pr["dropped"]) == set(range(len(s["cuts"])))
        assert all(j < k for k in pr["kept"] for j in pr["deps"][k])
        text = C2.lean_file(s, pruned=True)
        assert "theorem solution : Problem.TrivialGoal" in text and "sorry" not in text
        n += 1
    assert n > 0


def test_lean_compiles_one_pruned_chain(tmp_path):
    if os.environ.get("CHAIN2_LEAN") != "1":
        pytest.skip("set CHAIN2_LEAN=1 to compile with Lean")
    f = AGENT / "states_single.json"
    if not f.exists():
        pytest.skip("no stored run")
    s = next(s for s in C2.load_states(f).values() if s["solved"] and s["cuts"])
    p = tmp_path / "c.lean"
    p.write_text(C2.lean_file(s, pruned=True), encoding="utf-8")
    r = C2.compile_lean(p)
    assert r["ok"], r
