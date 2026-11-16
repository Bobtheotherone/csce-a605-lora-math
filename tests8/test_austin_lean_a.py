"""Tests for p8/austin_lean_a.py (premise-free single-clause programs -> core-Lean proof of Problem.AustinGoal).
Non-target laws only: the two premise-free rows of handoff/data/clause_rows.json (public Table 20.1 laws).
The Lean tests need lean.exe (about 1.5 s each); they are skipped when it is missing."""
import os
import sys

import pytest

from p8 import austin_lean_a as A

LAW1, PROG1 = "x = (y*((x*x)*y))*(z*z)", "=> C(<y,<<x,x>,y>>,<z,z>,x)"
LAW2, PROG2 = "x = (y*y)*((z*(x*x))*z)", "=> C(<y,y>,<<z,<x,x>>,z>,x)"
HAVE_LEAN = os.path.exists(A.LEAN)
OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "runs8", "agents", "austin-lean-a",
                   "pytest")


def test_generation_shape():
    src, stats = A.full_file(LAW1, PROG1)
    assert "theorem solution : Problem.AustinGoal" in src
    assert "example : Problem.AustinGoal := solution" in src and "#print axioms solution" in src
    assert "∀ x y z : M, x = (op (op y (op (op x x) y)) (op z z))" in src
    assert stats["nodes"] == 5 and stats["leaves"] == 1 and stats["splits"] == 4 and stats["occurs_closed"] == 4
    code = src.split("end Problem", 1)[1]
    for tok in A.BANNED:
        assert tok not in code.replace("-- GENERATED", "")


def test_rejects_other_shapes():
    with pytest.raises(A.AustinCertError):                      # a clause with a premise is part B
        A.full_file(LAW1, "S(x,x,h1) => C(<y,<h1,y>>,<z,z>,x)")
    with pytest.raises(A.AustinCertError):                      # two clauses
        A.full_file(LAW1, PROG1 + " ; " + PROG1)
    with pytest.raises(A.AustinCertError):                      # the checker rejects the wrong law's clause
        A.full_file(LAW1, PROG2)


def test_generator_alone_refuses_a_wrong_clause():
    """Without the clause checker the generator still follows its own exploration and must fail at the root."""
    with pytest.raises(A.AustinCertError):
        A.full_file(LAW1, PROG2, require_checker=False)


def test_header_matches_alps_answer_spec():
    lab = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    judge, gen = os.path.join(lab, "external", "ALPS", "judge"), os.path.join(lab, "external", "ALPS", "generator")
    if not os.path.exists(os.path.join(gen, "etp_terms.py")):
        pytest.skip("ALPS etp_terms.py not found")
    sys.path[:0] = [judge, gen]
    try:
        import answer_spec
    except Exception as e:                                       # pragma: no cover
        pytest.skip(f"answer_spec not importable: {e!r}")
    finally:
        del sys.path[:2]
    law = A.parse_law(LAW1)
    # ALPS binds the variables in first-seen order, which is parse_law's canonical numbering: the i-th `intro` of
    # the generated proof is the canonical variable i whatever the names in ALPS's own law text are
    assert answer_spec.lean_law("x = (z ◇ x) ◇ y")[1] == ["x", "z", "y"]
    assert answer_spec.problem_header(A._law_alps(law)) == A.problem_header(law)
    assert answer_spec.problem_footer("austin") == A.FOOTER
    body, _ = A.certificate(law, A.parse_pair(LAW1, PROG1)[1])
    assert answer_spec.scan_submission(body) == []


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
@pytest.mark.parametrize("law,prog,name", [(LAW1, PROG1, "t1"), (LAW2, PROG2, "t2"),
                                           (LAW1, "=> C(<y,<<h1,x>,y>>,<z,z>,x)", "t3")])
def test_lean_accepts(law, prog, name):
    rec = A.certify(law, prog, os.path.join(OUT, name + ".lean"))
    assert rec["ok"], rec
    assert set(rec["axioms"]) <= A.ALLOWED_AXIOMS


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
def test_dual_orientation_certifies_the_stored_law():
    """Takeover 2026-11-16: a clause model of dual(L) certifies L itself through the opposite operation."""
    from protected.phase5.terms5 import dual
    target = A.show_law(dual(A.parse_law(LAW1)))           # PROG1 is a model of LAW1 = dual(target)
    with pytest.raises(A.AustinCertError):
        A.full_file(target, PROG1, orientation="law")        # not a model of the target itself
    rec = A.certify(target, PROG1, os.path.join(OUT, "dual.lean"), orientation="dual")
    assert rec["ok"], rec
    src = open(os.path.join(OUT, "dual.lean"), encoding="utf-8").read()
    assert "(fun a b => aop b a)" in src and A.problem_header(A.parse_law(target)) in src


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
def test_lean_rejects_a_corrupted_certificate():
    """Mutation: the same proof script against a different operation (output changed) must not compile."""
    src, _ = A.full_file(LAW1, PROG1)
    bad = src.replace("then (Tree.l (Tree.l (Tree.r a))) else", "then (Tree.l a) else", 1)
    assert bad != src
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, "mutant.lean")
    with open(p, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(bad)
    rec = A.compile_lean(p)
    assert not rec["ok"]
