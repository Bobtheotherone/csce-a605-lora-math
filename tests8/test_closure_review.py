"""Reviewer's tests of p8.closure8 (2026-11-16): transfer_model on an instance pair needs no prover call, and the
transferred model is accepted by the exact clause checker (fact M); a law the model law does not imply is not
transferred.  Non-target data only (the first row of handoff/data/clause_rows.json, firewall checked).  No WSL."""
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law, show_law
from protected.phase6 import clause6 as C6
from protected.phase6 import clausedsl6 as D6
from p8 import closure8 as C
from p8 import common as K

ROWS = Path("D:/Claude/Project_LoRA/handoff/data/clause_rows.json")


def _row():
    if not ROWS.exists():
        pytest.skip("no clause rows")
    r = json.loads(ROWS.read_text())[0]
    a = parse_law(r["law"])
    assert K.key(a) not in K.firewall_keys()
    return a, r["program"]


def test_model_transfers_to_an_instance_without_a_prover_call(monkeypatch, tmp_path):
    a, prog = _row()
    nv = D6.nvars(a)
    b = C.apply_subst(a, {nv - 1: (nv - 1, nv - 1)})                  # last variable v -> v*v: an instance of a
    assert C.is_instance(b, a) and b != a
    assert K.key(b) not in K.firewall_keys()

    def no_prover(*args, **kw):
        raise AssertionError("an instance pair must not cost a prover call")
    monkeypatch.setattr(C, "ask", no_prover)
    res = C.transfer_model({"M": a}, {"B": b}, out_dir=tmp_path, tag="t", use_dual=False, shape=False)
    assert set(res) == {"B"} and res["B"]["kind"] == "instance" and res["B"]["via_id"] == "M"
    ok, _ = C6.check_law(b, D6.parse_program(prog, nv), max_branches=3000)
    assert ok                                                         # the model of a is a model of b


def test_no_pair_no_transfer(monkeypatch, tmp_path):
    a, _ = _row()
    other = parse_law("x = y*(x*z)")
    assert not C.is_instance(other, a)
    monkeypatch.setattr(C, "ask", lambda *a_, **k_: {})
    res = C.transfer_model({"M": a}, {"B": other}, out_dir=tmp_path, tag="t2", use_dual=False, shape=False)
    assert res == {}
    assert json.loads((tmp_path / "t2_pairs.json").read_text())["pairs"] == []
    assert show_law(other)
