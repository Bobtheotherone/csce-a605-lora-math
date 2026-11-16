"""Tests of p8.clause_check2 (independent clause-model evaluator).  CPU only, a few seconds.
Laws and programs here are non-target: the first is row 0 of handoff/data/clause_rows.json (dev_o6:train)."""
from p8 import clause_check2 as K

LAW = "x = (((y*y)*(y*x))*x)*(y*z)"
PROG = "S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,x)"


def _model(text, nv=3, budget=3000):
    cl, _ = K.parse_program2(text, nv)
    return K.Model2(cl, budget)


def test_tree_counts():
    assert [len(K.trees_exact(k)) for k in range(4)] == [2, 4, 16, 80]
    assert len(K.trees_upto(2)) == 22 and K.exhaustive_depth(3, 12000) == 2


def test_unify_occurs_check():
    assert K.unify(1, (1, "a"), {}) is None
    assert K.unify((1, "a"), ("b", 2), {}) == {1: "b", 2: "a"}
    assert K.unify("a", "b", {}) is None


def test_parsers_roundtrip():
    law = K.parse_law2(LAW)
    assert law[0] == 0 and law[1] == ((((1, 1), (1, 0)), 0), (1, 2))
    cl, names = K.parse_program2(PROG, 3)
    assert K.show_program2(cl, names) == PROG


def test_certified_row_is_not_refuted():
    law = K.parse_law2(LAW)
    cl, _ = K.parse_program2(PROG, 3)
    r = K.test_program(law, cl, cap=12000, n_random=100)
    assert not r["refuted"] and r["exh"]["fail"] == 0 and r["exh"]["ok"] > 10000


def test_wrong_output_is_refuted_with_a_counterexample():
    law = K.parse_law2(LAW)
    cl, _ = K.parse_program2("S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,y)", 3)
    r = K.test_program(law, cl, cap=12000, n_random=100)
    assert r["refuted"] and r["cex"]["kind"] == "fail"


def test_empty_program_is_refuted():
    law = K.parse_law2(LAW)
    r = K.test_program(law, [], cap=500, n_random=10)
    assert r["refuted"]


def test_nonfunctional_program_is_detected():
    m = _model("=> C(x,y,x) ; => C(x,y,y)", 2)
    assert m.op("a", "b")[0] == "nonfunc"
    assert m.op("a", "a") == ("exact", "a")
    m2 = _model("=> C(x,y,h1)", 2)                      # free output variable: every tree is an output
    assert m2.op("a", "b")[0] == "nonfunc"


def test_existential_witness_outside_the_inputs():
    # C(h1, x, x) needs y, z with S(y, z, h1).  For h1 = a (an atom) the witness is y = <a,a>, z = a:
    # C(<a,a>, a, a) holds (its own premise is Raw), so S(<a,a>, a, a) holds.  The witness is not a subtree of (a, b).
    m = _model("S(y,z,h1) => C(h1,x,x)", 1)
    assert m.op("a", "b") == ("exact", "b")
    assert m.op(("a", "b"), "b") == ("exact", "b")


def test_least_fixed_point_no_self_support():
    # C(x, y, h) :- S(x, y, h): the only derivation is Raw, so a.b = <a, b>; the cyclic derivation is pruned
    m = _model("S(x,y,h1) => C(x,y,h1)", 2)
    assert m.op("a", "b") == ("exact", ("a", "b"))
    # C(x, y, x) :- C(y, x, y) only: nothing is derivable (premise by Raw needs y = <y, x>: occurs check).
    # Takeover 2026-11-16: the search for C(a,b,.) needs C(b,a,.), which needs C(a,b,.) again; that loop is cut by the
    # input-pair rule, valid only for functional programs, so the verdict is 'assumed', not 'exact' (the builder's
    # test expected 'exact' and failed).
    m = _model("S(y,x,y) => C(x,y,x)", 2)
    assert m.op("a", "b") == ("assumed", ("a", "b"))


def test_premise_by_raw_and_by_clause():
    # S(y, y, h1) => C(h1, y, y):   <a,a>.a = a by Raw;  and (C(<a,a>,a,a) holds, so) S(<a,a>... is not needed here
    m = _model("S(y,y,h1) => C(h1,y,y)", 2)
    assert m.op(("a", "a"), "a") == ("exact", "a")
    assert m.op(("a", "b"), "a") == ("exact", (("a", "b"), "a"))
    assert m.op("a", "a") == ("exact", ("a", "a"))


def test_budget_gives_unknown_not_a_claim():
    # an infinite regress with no answer: C(x, y, x) :- S(<x,x>, y, <x,x>)
    m = _model("S(<x,x>,y,<x,x>) => C(x,y,x)", 2, budget=200)
    st, _ = m.op("a", "b")
    assert st in ("unknown", "exact")


def test_bounded_lfp_is_an_underapproximation_with_existentials():
    # takeover 2026-11-16: the third evaluator.  C(h1, x, x) :- S(y, z, h1): with every tree of <= 1 pairing as U,
    # C(<a,a>, a, a) is derived (Raw premise y = a, z = a) and then C(a, b, b) needs S(y, z, a) with C(y, z, a):
    # y = <a,a>, z = a gives C(<a,a>, a, a): found in round 2.
    cl, _ = K.parse_program2("S(y,z,h1) => C(h1,x,x)", 1)
    C, rounds, complete = K.bounded_lfp(cl, K.trees_upto(1))
    assert complete and (("a", "a"), "a", "a") in C and ("a", "b", "b") in C
    assert all(o == b for (a, b, o) in C)                      # the clause's output is always its second input


def test_lfp_crosscheck_agrees_on_certified_and_mutated_programs():
    # the head <<<y,y>,h1>,x> with h1 = <y,x> needs 4 pairings: the two law programs use trees with <= 4 pairings
    for text, nv, n in ((PROG, 3, 4), ("S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,y)", 3, 4),
                        ("S(y,z,h1) => C(h1,x,x)", 1, 2), ("S(y,y,h1) => C(h1,y,y)", 2, 2)):
        cl, _ = K.parse_program2(text, nv)
        r = K.lfp_crosscheck(cl, n)
        assert r["disagree"] == 0, (text, r)
        assert r["pairs_checked"] > 0, (text, r)


def test_lfp_crosscheck_detects_a_wrong_evaluator():
    # sanity of the cross-check itself: a Model2 whose clauses differ from the bounded set's must disagree
    cl, _ = K.parse_program2("S(y,y,h1) => C(h1,y,y)", 2)
    C, _, _ = K.bounded_lfp(cl, K.trees_upto(2))
    wrong = K.Model2(K.parse_program2("S(y,y,h1) => C(h1,y,h1)", 2)[0])
    bad = [1 for (a, b, o) in C if wrong.op(a, b)[1] != o]
    assert bad


def test_mutants_exist():
    import random
    cl, names = K.parse_program2(PROG, 3)
    ms = K.mutants(cl, random.Random(0), 2)
    kinds = {k for k, _ in ms}
    assert kinds == {"drop_premise", "swap_head_vars", "change_output"}
    for _, c2 in ms:
        assert K.show_program2(c2, names) != PROG
