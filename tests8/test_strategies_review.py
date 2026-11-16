"""Reviewer's tests of p8.strategies8 (2026-11-16).  No prover, no Lean: pure Python and stored result files."""
import json
from pathlib import Path

import pytest

from p8 import strategies8 as S8
from p8 import tptp as T

REV = Path(__file__).resolve().parent.parent / "runs8" / "agents" / "strategies" / "review" / "review_hard.json"


def test_both_sets_needs_two_strategies_on_the_unsolved_set():
    sp = {"A": {1, 2}, "B": {2, 3}, "C": {4}}
    assert S8.both_sets(sp, {"A": {9}}, ["A"]) is None                 # one strategy: no cover, no 'unique' list
    assert S8.both_sets(sp, {"A": {9}, "B": set()}, ["A", "B"]) == {"A": {1, 2, 9}, "B": {2, 3}}
    assert S8.both_sets(sp, {}, ["A", "X"]) is None                     # unknown names are ignored


def test_portfolio_is_plain_installable_and_not_the_old_pair():
    assert S8.PORTFOLIO == ("L10", "W0") and S8.CURRENT_PAIR == ("D10", "LRS")
    before = dict(T.CLEAN)
    try:
        S8.install(S8.PORTFOLIO)
        for n in S8.PORTFOLIO:
            assert S8.is_plain(T.CLEAN[n]) and T.CLEAN[n] == S8.STRATS[n]
    finally:
        for k in list(T.CLEAN):
            if k not in before:
                del T.CLEAN[k]


def test_stored_review_supports_the_portfolio():
    """the reviewer's two repeats on the six discriminating laws: the portfolio covers 6 of 6 each time, the old pair
    does not."""
    if not REV.exists():
        pytest.skip("no stored review run")
    d = json.loads(REV.read_text())
    for tag in ("rv1", "rv2"):
        rows = d[tag]["rows"]
        laws = set(rows["D10"])
        cov = lambda names: {i for n in names for i, (st, _) in rows[n].items() if st == "Theorem"}
        assert cov(S8.PORTFOLIO) == laws and len(laws) == 6
        assert cov(S8.CURRENT_PAIR) < laws
