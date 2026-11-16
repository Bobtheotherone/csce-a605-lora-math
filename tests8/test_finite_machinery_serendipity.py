"""Tests of the parts of p8/finmodel.py added at the takeover (2026-11-16): the A6 serendipity hook, the exclusion
keys and one real Lean compile.  Small public laws only (no target law, no GPU); a few seconds."""
import os

import pytest

from p8 import finmodel as fm

XOR = [[0, 1], [1, 0]]
LEFT3 = [[i] * 3 for i in range(3)]


def test_serendipity_finds_every_model_and_only_models():
    tables = {"xor": XOR, "left3": LEFT3, "one": [[0]]}
    laws = {"inv": "x = (x*y)*y", "lproj": "x = x*y", "triv": "x = y*y", "comm": "x*y = y*x"}
    hits = fm.serendipity(tables, laws)
    got = {(h["table_id"], h["law_id"]) for h in hits}
    assert got == {("xor", "inv"), ("xor", "comm"), ("left3", "inv"), ("left3", "lproj")}
    assert all(h["checkers"] == "fast+slow" for h in hits)            # small: both checkers ran
    # brute force agreement on every pair
    for tid, t in tables.items():
        for lid, law in laws.items():
            want = len(t) >= 2 and fm.check_table_slow(t, law) == 0
            assert ((tid, lid) in got) == want


def test_serendipity_raises_when_checkers_disagree(monkeypatch):
    monkeypatch.setattr(fm, "check_table_slow", lambda table, law: 1)
    with pytest.raises(AssertionError):
        fm.serendipity({"xor": XOR}, {"inv": "x = (x*y)*y"})


def test_excluded_keys_contain_the_firewall_and_spare_public_austin_laws():
    from p8.common import firewall_keys, key
    from protected.phase5.record5 import KNOWN_AUSTIN_10
    from protected.phase5.terms5 import parse_law
    ex = fm.excluded_keys()
    assert firewall_keys() <= ex and len(ex) > len(firewall_keys())
    assert not any(key(parse_law(t)) in ex for t in KNOWN_AUSTIN_10.values())
    assert not fm.is_excluded("x = (x*y)*y")


def test_dev_unsolved_scope():
    laws = fm.dev_unsolved()
    assert laws and all(i < "L0300" for i in laws)                  # ids L0300 and up stay untouched
    assert not any(fm.is_excluded(t) for t in laws.values())


def test_devscreen_on_stand_in_laws(tmp_path, monkeypatch):
    import argparse
    import json
    monkeypatch.setattr(fm, "dev_unsolved", lambda: {"A": "x = (x*y)*y", "B": "x = y*y"})
    args = argparse.Namespace(out=str(tmp_path), budget=30.0, sls_secs=0.0, sls_retry=False)
    fm.cmd_devscreen(args)
    rows = {r["id"]: r for r in map(json.loads, (tmp_path / "devscreen.jsonl").read_text().splitlines())}
    assert rows["A"]["n"] == 2 and rows["A"]["fast_ok"] and rows["A"]["slow_violations"] == 0
    assert rows["B"]["n"] is None                                    # trivial law: no model (bounded fact)
    args.sls_retry, args.sls_secs = True, 0.2
    fm.cmd_devscreen(args)
    sls = [json.loads(l) for l in (tmp_path / "devscreen_sls.jsonl").read_text().splitlines()]
    assert [r["id"] for r in sls] == ["B"] and sls[0]["n"] is None


@pytest.mark.skipif(not os.path.exists(fm.LEAN[0]), reason="lean.exe not found")
def test_lean_certificate_compiles_and_rejects(tmp_path):
    src = fm.lean_certificate(XOR, "x = (x*y)*y")
    p = tmp_path / "xor.lean"
    p.write_text(src, encoding="utf-8")
    r = fm.lean_compile(str(p), timeout=60)
    assert r["ok"] and r["axioms"] == [] and not r["timed_out"], r
    # a tampered table is rejected by the kernel (the generator itself refuses a wrong table)
    bad = src.replace("def tbl : Nat := 6", "def tbl : Nat := 7")          # NAND: (0*0)*0 = 1 != 0
    q = tmp_path / "bad.lean"
    q.write_text(bad, encoding="utf-8")
    assert not fm.lean_compile(str(q), timeout=60)["ok"]
