"""Tests of p8/treemodel.py (CPU only, no prover, no target law)."""
import pytest

from p8 import treemodel as tm
from protected.phase5.terms5 import parse_law

TOY = "<A,A>, A -> A ; A, B | A != B -> A"


def test_parse_show_roundtrip():
    progs = [TOY, "<<<<h1,y>,z>,x>,x>, h2 | op(y,z) ~ h1 & op(y,z) ~ h2 -> x",
             "<A,B>, C | op(A,C) == <D,E> & atom(D) -> E ; A, <B,C> | op(A,B) != A & pair(B) -> C",
             "op(A, B) | A = B -> <A,A>"]
    for p in progs:
        rules = tm.parse_program(p)
        assert tm.parse_program(tm.show_program(rules)) == rules
    assert tm.parse_program("free") == []
    assert tm.show_program([]) == "free"


def test_parse_errors():
    for bad in ["", "A, B -> C", "A, B | op(C,A) == B -> A", "A B -> A", "A, B | A != C -> A", "op, B -> B"]:
        with pytest.raises(tm.TMError):
            tm.parse_program(bad)


def test_evaluator_first_match_and_default():
    m = tm.Model(tm.parse_program(TOY))
    a, b = "a", "b"
    assert m.op(a, b) == a and m.fired(a, b) == 1          # rule 2 (index 1)
    assert m.op(a, a) == (a, a) and m.fired(a, a) == -1    # default: free pair
    assert m.op((a, a), a) == a and m.fired((a, a), a) == 0


def test_recursive_call_and_measure():
    # op(<A,B>, C) = E when op(A, C) is a pair <D,E> with D an atom
    m = tm.Model(tm.parse_program("<A,B>, C | op(A,C) == <D,E> & atom(D) -> E"))
    assert m.op(("a", "b"), "b") == "b"                    # op(a, b) = <a,b> (free), D = a, E = b
    # an illegal call (not smaller in the measure) makes the literal false: no infinite loop
    loop = tm.Model(tm.parse_program("A, B | op(A,B) == A -> B"))
    assert loop.op("a", "b") == ("a", "b")


def test_bounded_check_pass_and_obstruction():
    law = parse_law("x = (x*y)*y")
    ok = tm.bounded_check(law, tm.parse_program(TOY), n=3)
    assert ok["ok"] and ok["tested"] == 102 ** 2 and ok["adv_tested"] > 0
    bad = tm.bounded_check(law, tm.parse_program("A, B | A != B -> A"), n=3)
    assert not bad["ok"] and bad["env"] == {"x": "a", "y": "a"} and bad["pairings"] == 0
    assert bad["obstruction"].startswith("FAIL x = (x*y)*y at x=a, y=a")
    assert "[free pair]" in bad["obstruction"] and "[rule 1]" in bad["obstruction"]
    free = tm.bounded_check(law, [], n=2)
    assert not free["ok"]                                   # the free magma satisfies no law x = T


def test_check_returns_parse_errors():
    r = tm.check("x = (x*y)*y", "A, B -> C")
    assert not r["ok"] and r["phase"] == "parse"


def test_tree_counts():
    assert [len(tm.trees_exact(k)) for k in range(4)] == [2, 4, 16, 80]
    assert tm.n_trees(3) == 102


def test_from_clauses_forward_and_existential():
    from protected.phase6.clausedsl6 import parse_program as cparse
    law = parse_law("x = (((((y*z)*y)*z)*x)*x)*(y*z)")
    rules = tm.from_clauses(cparse("S(y,z,h1) & S(y,z,h2) => C(<<<<h1,y>,z>,x>,x>,h2,x)", 3), 3)
    assert tm.show_program(rules) == "<<<<h1,y>,z>,x>,x>, h2 | op(y,z) ~ h1 & op(y,z) ~ h2 -> x"
    assert tm.bounded_check(law, rules)["ok"]
    with pytest.raises(tm.NotTranslatable):                 # z is existential: an inverse query
        tm.from_clauses(cparse("S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,x)", 3), 3)


def test_to_lean_text():
    src = tm.to_lean(tm.parse_program(TOY), with_table=True)
    assert "def opF : Nat" in src and "| 0, a, b => T.pair a b" in src and "#eval" in src
    assert "sorry" not in src and "import" not in src
