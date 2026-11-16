"""Tests of p8.clause_ind (independent exact clause checker with well-founded induction).  Written by the takeover
reviewer (2026-11-16); the builder left no test file.  Non-target laws only (Table 20.1 and development rows of
handoff/data/clause_rows.json).  CPU, about a second."""
from protected.phase5.terms5 import parse_law
from protected.phase6.clause6 import Clause
from protected.phase6.clausedsl6 import parse_program, nvars
from p8 import clause_ind as CI

LAW = "x = (((y*y)*y)*x)*(y*z)"
PROG = "S(y,z,h1) => C(<<<y,y>,y>,x>,h1,x)"
LAW2 = "x = (((y*y)*(y*x))*x)*(y*z)"
PROG2 = "S(y,x,h1) & S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,x)"


def _pair(law_text, prog_text):
    law = parse_law(law_text)
    return law, parse_program(prog_text, nvars(law))


def _ctx(prog_text, nv):
    cl = CI.normalise(parse_program(prog_text, nv))
    return CI._Ctx(cl, 4000, 5.0, 2)


def test_accepts_certified_rows():
    for lt, pt in ((LAW, PROG), (LAW2, PROG2), ("x = (y*((x*x)*y))*(z*z)", "=> C(<y,<<x,x>,y>>,<z,z>,x)")):
        law, cl = _pair(lt, pt)
        ok, why = CI.check_law(law, cl, time_limit=5.0)
        assert ok, (lt, pt, why)


def test_rejects_mutants():
    for lt, pt in ((LAW, "S(y,z,h1) => C(<<<y,y>,y>,x>,h1,y)"),          # output changed
                   (LAW, "S(y,z,h1) => C(<<<x,x>,x>,y>,h1,x)"),          # x and y swapped in the head
                   (LAW2, "S(y,z,h2) => C(<<<y,y>,h1>,x>,h2,x)"),        # premise dropped (h1 now free)
                   (LAW, "")):
        if not pt:
            ok, _ = CI.check_law(parse_law(lt), [], time_limit=2.0)
        else:
            law, cl = _pair(lt, pt)
            ok, _ = CI.check_law(law, cl, time_limit=2.0)
        assert not ok, (lt, pt)


def test_functionality_rejects_two_outputs():
    ok, _ = CI.check_F(parse_program("=> C(x,y,x) ; => C(x,y,y)", 2))
    assert not ok
    ok, _ = CI.check_F(parse_program("=> C(x,y,h1)", 2))                  # free output variable
    assert not ok
    ok, _ = CI.check_F(parse_program(PROG, 3))
    assert ok


def test_induction_refutes_an_atom_without_base_case():
    # C(x, y, x) :- S(y, x, y): no instance is derivable (every derivation needs another, Raw needs y = <y, x>),
    # so S(a, b, a) holds only if a = <a, b>, impossible.  Refuting it needs the back-link (induction on rank).
    ctx = _ctx("S(y,x,y) => C(x,y,x)", 2)
    a, b = 0, 1
    assert CI.refute([(a, b, a)], [], [], [], [], ctx)
    assert ctx.stats["backlinks"] >= 1


def test_satisfiable_node_is_not_refuted():
    # C(h1, y, y) :- S(y, y, h1): S(a, b, b) holds with a = <b, b> (C(<b,b>, b, b) by a Raw premise)
    ctx = _ctx("S(y,y,h1) => C(h1,y,y)", 2)
    assert not CI.refute([(0, 1, 1)], [], [], [], [], ctx)
    # and a disequality that is satisfiable stays unrefuted, a violated one is refuted
    ctx = _ctx("S(y,y,h1) => C(h1,y,y)", 2)
    assert not CI.refute([], [], [], [], [(0, 1)], ctx)
    assert CI.refute([], [], [], [], [((0, 1), (0, 1))], ctx)


def test_no_fire_atom_contradicts_a_provable_firing():
    # site (<b,b>, b) with 'no clause fires' while S(b, b, <b,b>) is Raw: the clause provably fires -> refuted (NF)
    ctx = _ctx("S(y,y,h1) => C(h1,y,y)", 2)
    b = 1
    assert CI.refute([], [], [], [((b, b), b)], [], ctx)
