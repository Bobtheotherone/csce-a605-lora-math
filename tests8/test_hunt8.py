"""Unit tests of p8.hunt8 with stubs: no prover, no Lean, no model, no target file, no Trace-Tree access.
  python -m pytest tests8/test_hunt8.py -q        (from lab/, PYTHONPATH = lab/compat;lab)"""
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import chain as CH
from p8 import hunt8 as H

LAW_A, LAW_B, LAW_C = "x = (y * x) * (x * z)", "x = (y * z) * (x * y)", "x = y * (x * (z * y))"   # arbitrary small texts
CUT = show_law(parse_law("x * y = x * z"))
PROOF = """% SZS output start Proof for p
fof(f1,axiom,(
  ! [X0,X1] : m(X0,X1) = X0),
  file('/tmp/t/p.p','law')).
fof(f2,axiom,(
  ! [X0,X1] : m(X0,X1) = m(X1,X0)),
  file('/tmp/t/p.p','lem0')).
fof(f3,axiom,(
  ! [X0] : m(X0,X0) = X0),
  file('/tmp/t/p.p','lem1')).
fof(f4,conjecture,(
  ! [X0,X1] : X0 = X1),
  file('/tmp/t/p.p','goal')).
fof(f5,negated_conjecture,(
  ~! [X0,X1] : X0 = X1),
  inference(negated_conjecture,[],[f4])).
fof(f9,plain,(
  sK0 != sK1),
  inference(cnf_transformation,[],[f5])).
fof(f10,plain,(
  ( ! [X0,X1] : (m(X0,X1) = X0) )),
  inference(cnf_transformation,[],[f1])).
fof(f11,plain,(
  ( ! [X0,X1] : (m(X0,X1) = m(X1,X0)) )),
  inference(cnf_transformation,[],[f2])).
fof(f12,plain,(
  ( ! [X0,X1] : (X0 = X1) )),
  inference(superposition,[],[f10,f11])).
fof(f13,plain,(
  $false),
  inference(subsumption_resolution,[],[f9,f12])).
% SZS output end Proof for p
"""


def test_gate_refuses(tmp_path):
    ol, st = tmp_path / "open.json", tmp_path / "set.json"
    ol.write_text("{}")
    st.write_text(json.dumps({"laws": {"A": LAW_A}}))
    good = H.K.sha_file(ol)
    assert H.gate(st, ol, good)["open_list_sha256"] == good
    with pytest.raises(SystemExit):
        H.gate(st, ol, "0" * 64)                      # the list changed
    with pytest.raises(SystemExit):
        H.gate(tmp_path / "missing.json", ol, good)   # no law set
    with pytest.raises(SystemExit):
        H.gate(st, tmp_path / "nolist.json", good)    # no open list


def test_selection_and_thin(tmp_path):
    st = tmp_path / "set.json"
    st.write_text(json.dumps({"laws": {"L0001": LAW_A, "L0002": LAW_B, "L0400": LAW_C}}))
    assert list(H.load_laws(st, id_below="L0300")) == ["L0001", "L0002"]
    assert list(H.load_laws(st, ids=["L0400", "L0001"], limit=1)) == ["L0400"]
    with pytest.raises(SystemExit):
        H.load_laws(st, ids=["nope"])
    assert H.thin(list(range(10)), 4)[-1] == 9 and len(H.thin(list(range(10)), 4)) == 4
    assert H.thin([1, 2], 4) == [1, 2]


def test_link_axioms_and_deps():
    assert H.link_axioms(PROOF) == ["law", "lem0"]                  # lem1 is an input that the refutation does not use
    with pytest.raises(ValueError):
        H.link_axioms("no proof here")
    c0, c1 = parse_law("x * y = y * x"), parse_law("x * x = x")
    lem_proof = PROOF.replace("file('/tmp/t/p.p','lem0')", "file('/tmp/t/p.p','lemX')")   # a link that uses the law only
    s = {"law": LAW_A, "cuts": [c0, c1], "proofs": [(c0, lem_proof), (c1, lem_proof), (None, PROOF)], "solved": True}
    uses, essential = H.chain_deps(s)
    assert uses == [[], [], [0]] and essential == [0]


def _mk_run(tmp_path, solved_cut=True):
    run = tmp_path / "run"
    run.mkdir()
    a, b, c = CH.new_state(LAW_A), CH.new_state(LAW_B), CH.new_state(LAW_C)
    cut = parse_law(CUT)
    a.update(solved=True, cuts=[cut] if solved_cut else [], proofs=[(cut, "p1"), (None, "p2")] if solved_cut else [(None, "p2")], secs=0.5, legs=2)
    CH.dump_states({"A": a, "B": b, "C": c}, run / "states.json")
    (run / "prov.json").write_text(json.dumps({"arm": "T", "symbolic": "rand", "leg_seconds": 1, "seed": 0, "k": 4}))
    (run / "hunt.json").write_text(json.dumps({"set_file": "s", "set_sha256": "x", "open_list_sha256": "y"}))
    return run


def test_serendipity_records_sources(tmp_path, monkeypatch):
    run = _mk_run(tmp_path)
    calls = []

    def fake_legs(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
        calls.append({i: [show_law(c) for c in cs] for i, cs in cands.items()})
        assert (run / "ser_offer_p0.json").exists()                 # the offer is on disk before the prover is called
        s = states["B"]                                             # B takes the cut and is solved; C proves nothing
        s["cuts"].append(cands["B"][0])
        s["proofs"] += [(cands["B"][0], "pb1"), (None, "pb2")]
        s["solved"] = True
        s["secs"] += 0.7
    monkeypatch.setattr(H.CH, "legs", fake_legs)
    r = H.serendipity(run, 1.0, 2)
    assert calls == [{"B": [CUT], "C": [CUT]}]                      # offered to every OTHER unsolved law, not to A
    assert r["transfers"] == [{"law": "B", "cut": CUT, "sources": ["A"]}] and r["solved_in_pass"] == ["B"] == r["solved_with_taken_cut"]
    st = CH.load_states(run / "states.json")
    assert st["B"]["transferred"][0]["sources"] == ["A"] and st["C"]["ser_offered"] == [CUT] and st["B"]["ser_secs"] == 0.7
    r2 = H.serendipity(run, 1.0, 2)                                 # nothing new: no second prover call, B's cut is not re-pooled
    assert r2.get("note") == "nothing new to offer" and len(calls) == 1
    hits = {h["id"]: h for h in H.ledger(run)}
    # the stub proofs ("p1", "pb2", ...) cannot be analysed: the ledger says so instead of claiming a transfer
    assert set(hits) == {"A", "B"} and hits["B"]["source_laws"] == ["A"] and hits["B"]["solved_by"].startswith("undetermined")
    assert hits["B"]["solved_in"] == "serendipity pass 0" and hits["A"]["solved_by"].startswith("undetermined")
    assert all(h["acceptance"] == H.CHECKER and h["label"] == H.LABEL_NOJUDGE and h["trace_tree"] == "not run" and not h["reportable"]
               for h in hits.values())                              # no certificate, no judge, no Trace-Tree: nothing is promoted
    assert len((run / "hits.jsonl").read_text().splitlines()) == 2
    assert H.status_tables(run)["summary"]["ser_solved_in_pass"] == ["B"]


def test_ledger_hooks_and_labels(tmp_path, monkeypatch):
    run = _mk_run(tmp_path, solved_cut=False)
    lean = run / "lean"
    lean.mkdir()
    f = lean / "A.lean"
    src = H.LC.problem_header(parse_law(LAW_A)) + "theorem solution : Problem.TrivialGoal := by\n  intro M op h\n" + H.LC.FOOTER
    f.write_text(src, encoding="utf-8")
    monkeypatch.setattr(H.K, "LAB", tmp_path)
    rep = {"A": {"law": LAW_A, "cuts": 0, "lean_ok": True, "axioms": ["'solution' depends on axioms: [propext, Quot.sound]"],
                 "sha256": H.K.sha_file(f), "file": str(f.relative_to(tmp_path))}}
    (run / "lean_report.json").write_text(json.dumps(rep))
    seen = []

    class FakeTT:
        def verdict(self, law_text):
            seen.append(law_text)
            return "not found"
    h = H.ledger(run, judge=lambda law_text, lean_file, goal: {"accepted": True}, judge_name="fake", tt=True, tt_make=FakeTT)[0]
    assert h["solved_by"].startswith("prover alone") and h["acceptance"] == H.VERIFIED and h["label"] == H.LABEL_BOTH
    assert h["trace_tree"] == "not found" and h["reportable"] and seen == [LAW_A]            # Trace-Tree only for the solved law
    h = H.ledger(run, judge=lambda **k: 1 / 0, judge_name="boom")[0]                           # cached verdicts are reused
    assert h["label"] == H.LABEL_BOTH and len((run / "judge.jsonl").read_text().splitlines()) == 1 and seen == [LAW_A]
    (run / "judge.jsonl").unlink()
    h = H.ledger(run, judge=lambda **k: {"accepted": False}, judge_name="no")[0]
    assert h["label"] == H.LABEL_LAB
    f.write_text(src.replace("intro M op h", "sorry"), encoding="utf-8")                      # a tampered certificate is not verified
    h = H.ledger(run)[0]
    assert h["acceptance"] == H.CHECKER and h["lean"]["forbidden_tokens"] == ["sorry"] and not h["reportable"]
    rep["A"]["axioms"] = ["'solution' depends on axioms: [propext, sorryAx]"]
    f.write_text(src, encoding="utf-8")
    (run / "lean_report.json").write_text(json.dumps(rep))
    assert H.ledger(run)[0]["acceptance"] == H.CHECKER                                        # a non-standard axiom is not verified


def test_judge_slot_absent_is_skipped():
    assert H.resolve_judge("none") == (None, None)
    f, name = H.resolve_judge("auto")
    assert (f is None) == (name is None)                                                       # absent -> skipped, never an error
    with pytest.raises(SystemExit):
        H.resolve_judge("p8.no_such_module:judge")
    assert H.resolve_closure("none") == (None, None) and H.resolve_closure("auto") == (None, None)
    f, name = H.resolve_hook("json:dumps")                                                     # any importable callable fits the slot
    assert f is json.dumps and name == "json:dumps"


# ---------------------------------------------------------------- added at the takeover (2026-11-16)
def test_dev_guard_and_firewall_guard(tmp_path):
    dev = tmp_path / "dev.json"
    H.dev_guard(dev, {"L0000": LAW_A, "L0299": LAW_B})                                        # below L0300: fine
    with pytest.raises(SystemExit):
        H.dev_guard(dev, {"L0001": LAW_A, "L0300": LAW_B})                                    # the untouched part
    H.dev_guard(tmp_path / "other.json", {"L0400": LAW_A})                                    # other sets: no id rule
    bad = {H.K.key(parse_law(LAW_B))}
    H.firewall_guard({"A": LAW_A}, bad)
    with pytest.raises(SystemExit):
        H.firewall_guard({"A": LAW_A, "B": LAW_B}, bad)


def test_transfer_classified_from_real_refutations(tmp_path):
    """the solved-by label comes from the refutation cores: a transferred cut that the final proof uses makes a
    'transfer'; a transferred cut that it does not use leaves the credit with the law's own proposer."""
    c0, c1 = parse_law("x * y = y * x"), parse_law("x * x = x")
    law_only = PROOF.replace("file('/tmp/t/p.p','lem0')", "file('/tmp/t/p.p','zzz')")      # uses the law alone
    run = tmp_path / "run"
    run.mkdir()
    b = CH.new_state(LAW_B)
    b.update(solved=True, cuts=[c0, c1], proofs=[(c0, law_only), (c1, law_only), (None, PROOF)], secs=1.0, legs=3,
             transferred=[{"cut": show_law(c0), "sources": ["A"], "pass": 0}])
    c = CH.new_state(LAW_C)
    c.update(solved=True, cuts=[c0, c1], proofs=[(c0, law_only), (c1, law_only), (None, PROOF)], secs=1.0, legs=3,
             transferred=[{"cut": show_law(c1), "sources": ["A"], "pass": 0}])
    CH.dump_states({"B": b, "C": c}, run / "states.json")
    (run / "prov.json").write_text(json.dumps({"arm": "T", "symbolic": "rand", "leg_seconds": 1}))
    hits = {h["id"]: h for h in H.ledger(run)}
    assert hits["B"]["essential_cuts"] == [show_law(c0)] and hits["B"]["solved_by"].startswith("transfer")
    assert hits["B"]["source_laws"] == ["A"]
    assert hits["C"]["solved_by"].startswith("proposer:") and hits["C"]["source_laws"] == []


def test_closure_slot_with_a_fake_hook(tmp_path):
    run = _mk_run(tmp_path)                                                    # A solved; B and C unsolved
    seen = []

    def hook(solved, others, out_dir, tag):
        assert (run / "closure_offer_p0.json").exists()                       # provenance before the hook runs
        seen.append((sorted(solved), sorted(others), tag))
        return {"B": {"via": LAW_A, "chain": [(LAW_A, "proof B |- A"), (CUT, "p1"), (None, "p2")], "secs": 0.4, "kind": "x"},
                "C": {"via": LAW_A, "chain": None, "secs": 0.2}}
    r = H.closure_pass(run, hook, "fake")
    assert seen == [([LAW_A], ["B", "C"], "cl0")]
    assert [x["law"] for x in r["settled"]] == ["B"] and r["settled"][0]["sources"] == ["A"]
    assert [x["law"] for x in r["settled_without_chain"]] == ["C"]
    st = CH.load_states(run / "states.json")
    assert st["B"]["solved"] and st["B"]["solved_in"] == "closure pass 0" and len(st["B"]["cuts"]) == 2
    assert not st["C"]["solved"] and st["B"]["secs"] == 0.4
    r2 = H.closure_pass(run, hook, "fake")                     # B is solved now, so C is offered once more (and only C)
    assert len(seen) == 2 and seen[1][1] == ["C"] and r2["settled"] == []
    r3 = H.closure_pass(run, hook, "fake")                     # no new solve since: nothing is offered, no hook call
    assert r3.get("note") == "nothing to offer" and len(seen) == 2
    hits = {h["id"]: h for h in H.ledger(run)}
    assert hits["B"]["solved_by"].startswith("closure") and hits["B"]["source_laws"] == ["A"]
    assert H.status_tables(run)["summary"]["closure_settled"] == ["B"]


def test_run_refuses_ac_stages_on_battery(tmp_path, monkeypatch):
    st = tmp_path / "set.json"
    st.write_text(json.dumps({"laws": {"A": LAW_A}}))
    monkeypatch.setattr(H, "gate", lambda sp: {"open_list_sha256": "x", "set_file": str(sp), "set_sha256": "y"})
    monkeypatch.setattr(H.K, "on_ac", lambda: False)
    monkeypatch.setattr(H.K, "low_priority", lambda: None)
    rc = H.main(["run", "--set", str(st), "--out", str(tmp_path / "r"), "--stages", "propose", "--symbolic", "rand"])
    assert rc == 2 and not (tmp_path / "r").exists()
    with pytest.raises(SystemExit):                       # no default law set: a dev command cannot reach the targets
        H.main(["run", "--out", str(tmp_path / "r2"), "--stages", "ledger"])
    dev = tmp_path / "dev.json"
    dev.write_text(json.dumps({"laws": {"L0001": LAW_A}}))
    with pytest.raises(SystemExit):                       # never the Trace-Tree check in a development run
        H.main(["run", "--set", str(dev), "--out", str(tmp_path / "r3"), "--stages", "ledger", "--tt"])
