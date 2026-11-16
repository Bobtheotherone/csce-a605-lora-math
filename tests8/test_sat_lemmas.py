"""Pure-Python tests of p8.satlemmas (no WSL, no Vampire): parsing of driver records and ranking."""
import importlib.util
import re
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from p8 import satlemmas as S

LAW = "x = ((((y*(y*z))*z)*x)*x)*z"
REC = {"units": [
    [6, "m(m(m(m(m(X1,m(X1,X2)),X2),X0),X0),X2) = X0", "cnf transformation", [1], 5],
    [8, "m(m(m(m(m(m(m(m(m(X1,m(X1,X2)),X2),X0),X0),X0),X2),X3),X3),X2) = X3", "superposition", [6, 6], 6],
    [11, "m(m(m(m(X0,X0),X2),X2),X0) = X2", "superposition", [8, 6], 4],
    [14, "m(m(m(m(m(m(m(m(X1,X1),X0),X0),X0),X1),X2),X2),X1) = X2", "superposition", [6, 11], 0],
    [15, "m(m(m(m(X5,X5),X7),X7),X5) = X7", "superposition", [14, 11], 0],
    [16, "X0 = X0", "trivial", [], 0],
    [17, "m(sK0,X0) = X0", "superposition", [7, 11], 9],
]}


def test_units_of_skips_skolem_and_trivial():
    us = S.units_of(REC)
    assert [u["num"] for u in us] == [6, 8, 11, 14, 15]
    assert all("sK" not in u["key"] for u in us)
    assert us[2]["size"] == 6 and us[2]["uses"] == 4


def test_rank_drops_inputs_and_duplicates_and_orders_by_score():
    law = parse_law(LAW)
    cs = S.rank(S.units_of(REC), law, (), k=8, mode="size")
    keys = [show_law(c) for c in cs]
    assert len(keys) == len(set(keys))
    assert show_law(S.canon(*law)) not in keys                      # the law itself (clause 6) is not a candidate
    assert keys[0] == S.units_of(REC)[2]["key"]                      # the short, much-used clause 11 comes first
    assert len(cs) == 3                                              # clauses 11 and 15 are the same equation
    assert S.rank(S.units_of(REC), law, [cs[0]], k=8, mode="size") == cs[1:]      # a cut is not proposed again
    assert S.rank(S.units_of(REC), law, (), k=1, mode="size") == cs[:1]


def test_rank_modes():
    law = parse_law(LAW)
    us = S.units_of(REC)
    by_uses = [show_law(c) for c in S.rank(us, law, (), k=8, mode="uses")]
    assert by_uses == [us[1]["key"], us[2]["key"], us[3]["key"]]     # uses 6, 4, 0
    by_age = [show_law(c) for c in S.rank(us, law, (), k=8, mode="age")]
    assert by_age == [us[1]["key"], us[2]["key"], us[3]["key"]]      # activation order 8, 11, 14
    assert S.rank(us, law, (), k=8, mode="uses", max_size=8) == S.rank(us, law, (), k=8, mode="size", max_size=8)[:1]
    assert S.DEFAULT_MODE in S.RANK_MODES


def test_candidates_are_what_chain_expects():
    from p8 import chain as C
    law = parse_law(LAW)
    for c in S.rank(S.units_of(REC), law, (), k=8):
        assert C.norm_eq(show_law(c)) == c                           # canonical: survives print + parse


def test_driver_regex_reads_vampire_lines():
    spec = importlib.util.spec_from_file_location("wvs", Path(S.__file__).with_name("wsl_vampire_sat.py"))
    wvs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wvs)
    m = wvs.ACTIVE.match("[SA] active: 11. m(m(m(m(X0,X0),X2),X2),X0) = X2 [superposition 8,6]")
    assert m and m.group(1) == "11" and m.group(3).strip() == "superposition" and m.group(4).strip() == "8,6"
    m = wvs.ACTIVE.match("[SA] active: 7. sK0 != sK1 [cnf transformation 5]")
    assert m and m.group(3).strip() == "cnf transformation" and not wvs.is_unit(m.group(2))
    assert wvs.is_unit("m(X0,X1) = X0") and not wvs.is_unit("m(sK0,X1) = X0")
