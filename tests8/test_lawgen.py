"""Tests of p8.lawgen that need no prover and no GPU (pytest tests8/test_lawgen.py)."""
import itertools
import json
import random

import pytest

from protected.phase5.terms5 import canon, order, parse_law, show_law, variables
from p8 import common as K
from p8 import lawgen as G


@pytest.fixture(scope="module")
def bad():
    return G.excluded_keys()


def test_generate_invariants(bad):
    rows, cnt = G.generate(40, seed=123, bad=bad)
    assert len(rows) == 40
    keys = set()
    for r in rows:
        law = parse_law(r["law"])
        assert show_law(law) == r["law"] and canon(*law) == law
        assert law[0] == 0 and 0 in variables(law[1])                      # x = T with x in T
        assert order(law[1]) == r["ops"] and r["ops"] in G.OPS
        assert variables(law[1]) == set(range(r["nvars"])) and r["nvars"] in G.NVARS
        assert G.well_formed(law)
        k = K.key(law)
        assert k not in bad and k not in keys
        keys.add(k)
        assert r["id"] == G.law_id(r["law"])
    cells = {}
    for r in rows:
        cells[(r["ops"], r["nvars"])] = cells.get((r["ops"], r["nvars"]), 0) + 1
    assert set(cells.values()) == {5} and len(cells) == 8                 # evenly spread over the cells


def test_generate_is_deterministic(bad):
    a, _ = G.generate(16, seed=5, bad=bad)
    b, _ = G.generate(16, seed=5, bad=bad)
    c, _ = G.generate(16, seed=6, bad=bad)
    assert a == b and a != c


def test_excluded_covers_what_the_lab_holds(bad):
    rows = json.loads(G.PROOF_ROWS.read_text())
    assert all(K.key(parse_law(r["law"])) in bad for r in rows[:300])
    assert K.firewall_keys() <= bad


def test_generate_respects_exclusion():
    rng = random.Random(1)
    probe = {K.key(G.random_law(5, 3, random.Random(s))) for s in range(200)}
    rows, cnt = G.generate(8, seed=1, ops=(5,), nvars=(3,), bad=probe)
    assert all(K.key(parse_law(r["law"])) not in probe for r in rows)


def _brute(law, n):
    k = 1 + max(variables(law[0]) | variables(law[1]))
    for cells in itertools.product(range(n), repeat=n * n):
        table = [list(cells[i * n:(i + 1) * n]) for i in range(n)]
        if G.holds(table, law):
            return True
    return False


def test_finite_model_against_brute_force():
    rng = random.Random(7)
    seen = 0
    for _ in range(14):
        law = G.random_law(rng.choice((2, 3, 4)), rng.choice((2, 3)), rng)
        m = G.finite_model(law)
        want2 = _brute(law, 2)
        want3 = want2 or _brute(law, 3)
        assert (m is not None) == want3
        if m:
            assert G.holds(m["table"], law) and m["n"] == (2 if want2 else 3)
            seen += 1
    assert seen >= 1


def test_finite_model_known_cases():
    assert G.finite_model(parse_law("x = (x*y)*z"))["n"] == 2            # left projection
    assert G.finite_model(parse_law("x = y*(z*x)"))["n"] == 2            # right projection
    rows = json.loads(G.PROOF_ROWS.read_text())
    for r in rows[:150]:                                                  # Vampire-certified trivial laws: no model
        assert G.finite_model(parse_law(r["law"])) is None


def test_mutants_invariants(bad):
    rows, cnt = G.generate_mutants(20, seed=3, bad=bad)
    assert len(rows) == 20
    keys = set()
    for r in rows:
        law = parse_law(r["law"])
        assert G.well_formed(law) and show_law(law) == r["law"]
        k = K.key(law)
        assert k not in bad and k not in keys
        keys.add(k)
        assert r["edit"] in G.EDITS and r["origin"] == "mutant"
        assert order(parse_law(r["parent"])[1]) == r["ops"]              # an edit keeps the number of products
        assert K.key(parse_law(r["parent"])) in bad                      # the parent is a known (non-target) row


def test_tail_uses_vampire_time():
    """reviewer's fix (2026-11-16): the tail rule uses Vampire's own time when the record has it."""
    assert G.vampire_secs({"proof": "% SZS status Theorem\n% Time elapsed: 0.123 s\n"}) == 0.123
    assert G.vampire_secs({"tail": "no time here"}) is None and G.vampire_secs(None) is None
    rows = [{"id": "a", "ops": 6, "nvars": 3, "class": "TRIVIAL", "secs": 0.9, "vsecs": 0.05, "n_lemmas": 3,
             "proved_by": ["D10", "LRS"], "tail": False},
            {"id": "b", "ops": 6, "nvars": 3, "class": "TRIVIAL", "secs": 0.9, "vsecs": 0.7, "n_lemmas": 3,
             "proved_by": ["D10", "LRS"], "tail": True}]
    s = G.summarise(rows, [{"law": "x = (y*x)*z", "secs": 0.1, "lemmas": ["a"]}])
    assert s["tail"]["secs_gt_0.5"] == 1 and s["trivial_vampire_secs"][-1] == 0.7


def test_summarise_counts():
    ref = [{"law": "x = (y*x)*z", "secs": 0.1, "lemmas": ["a"] * 3}, {"law": "x = (y*x)*z", "secs": 0.2, "lemmas": ["a"] * 9}]
    rows = [
        {"id": "a", "ops": 5, "nvars": 3, "class": "TRIVIAL", "secs": 0.7, "n_lemmas": 9, "proved_by": ["D10", "LRS"], "tail": True},
        {"id": "b", "ops": 5, "nvars": 3, "class": "TRIVIAL", "secs": 0.1, "n_lemmas": 2, "proved_by": ["LRS"], "tail": True},
        {"id": "c", "ops": 6, "nvars": 4, "class": "FIN"},
        {"id": "d", "ops": 6, "nvars": 4, "class": "UNRESOLVED"},
        {"id": "e", "ops": 6, "nvars": 3, "class": "MASK"},
    ]
    s = G.summarise(rows, ref)
    assert s["total"] == {"TRIVIAL": 2, "MASK": 1, "FIN": 1, "UNRESOLVED": 1}
    assert s["by_ops"]["5"]["TRIVIAL"] == 2 and s["by_ops"]["6"]["n"] == 3
    assert s["tail"]["secs_gt_0.5"] == 1 and s["tail"]["one_strategy_only"] == 1 and s["tail"]["tail_any"] == 2
    assert s["tail"]["lemmas_ge_ref_q90"] == 1 and s["tail"]["one_strategy_which"] == {"LRS": 1}
    assert "| all | 5 | 2 | 1 | 1 | 1 |" in G.render(s, "t")
