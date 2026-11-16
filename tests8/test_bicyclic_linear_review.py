"""Review tests of p8/linmodel.py (2026-11-16): the exclusion used by the CLI, the held-out boundary, the ring facts
behind the docstring.  No target law; about 2 s."""
import json
import sys

from p8 import linmodel as LM
from p8.linmodel import Ring, augment, candidates, law_holds, shadow
from protected.phase5.terms5 import parse_law

P1, P2 = Ring("P1"), Ring("P2")
X1, X2, Y1, Y2 = {((0,), ()): 1}, {((1,), ()): 1}, {((), (0,)): 1}, {((), (1,)): 1}


def test_cuntz_relation_is_false_in_the_ring():
    # X1 Y1 + X2 Y2 != 1 in P2: a representation in which it holds (n -> 2n, n -> 2n+1 on N) is not faithful
    assert P2.add(P2.mul(X1, Y1), P2.mul(X2, Y2)) != P2.one


def test_unsolved_and_trivial_groups_stay_below_L0300():
    for g in ("unsolved", "trivial"):
        ids = list(LM.group_laws(g))
        assert ids and all(i < "L0300" for i in ids)


def test_augmentation_obstruction_on_random_small_laws():
    """Every Z[B] hit maps (S, T -> 1, then mod 2) to a linear model on Z/2: a nontrivial FINITE model."""
    import random
    rng = random.Random(11)

    def term(d):
        if d == 0 or rng.random() < 0.3:
            return rng.randrange(3)
        return (term(d - 1), term(d - 1))
    cands = candidates(P1, 1, 2)
    for _ in range(25):
        law = (0, term(3))                                       # x = T with T over the variables 0, 1, 2
        if isinstance(law[1], int):
            continue
        for a in cands[::3]:
            for b in cands[::3]:
                if law_holds(law, a, b, P1):
                    assert (augment(a) % 2, augment(b) % 2) in shadow(law, (2,))[2]


def test_cli_applies_the_exclusion(tmp_path, monkeypatch, capsys):
    out = tmp_path / "k.json"
    monkeypatch.setattr(sys, "argv", ["linmodel", "--group", "known", "--ring", "P1", "--level", "1", "--maxlen", "1",
                                      "--out", str(out)])
    LM.main()
    d = json.loads(out.read_text())
    assert d["n_laws"] == 10 and d["firewall_skipped"] == [] and "ALPS NO_FINITE_MODEL and OPEN" in d["exclusion"]
    assert d["n_with_hit"] == 0                                  # known Austin laws: no Z[B] model (obstruction)
