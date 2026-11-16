"""Tests of p8.austin_lean_b on NON-TARGET laws only (a development law of handoff/data/clause_rows.json and the
task's own example).  The Lean test is skipped when lean.exe is missing."""
import os
import tempfile

import pytest

from protected.phase5.terms5 import parse_law
from protected.phase6.clause6 import check_law
from protected.phase6.clausedsl6 import parse_program, nvars
from p8 import austin_lean_b as alb

LAW = "x = (((y*y)*y)*x)*(y*z)"
PROG = "S(y,z,h1) => C(<<<y,y>,y>,x>,h1,x)"


def _clause():
    law = parse_law(LAW)
    cl = parse_program(PROG, nvars(law))
    assert len(cl) == 1 and check_law(law, cl)[0]
    return law, cl[0]


def test_shape():
    _, c = _clause()
    sh = alb.shape(c)
    assert sh["premises"] == 1 and sh["h_head_occurrences"] == [1] and sh["out_in_head"]


def test_text_is_a_legal_submission():
    law, c = _clause()
    body = alb.certificate(law, c, "law", 1)
    assert alb.scan(body) == []                      # no token ALPS's judge bans
    assert "theorem solution : Problem.AustinGoal" in body
    assert "import" not in body                      # core Lean only
    full = alb.full_file(law, c, "law", 1)
    assert full.startswith("namespace Problem") and "example : Problem.AustinGoal := solution" in full
    assert "| mk {q0 q1 q2 q3 : Tree} : S q1 q2 q3 → C (node (node (node q1 q1) q1) q0) q3 q0" in full


def test_rejects_wrong_program():
    with tempfile.TemporaryDirectory() as d:
        r = alb.certify(LAW, "S(y,z,h1) => C(<y,x>,h1,x)", d)
    assert not r["ok"] and "check_law" in r["why"]


@pytest.mark.skipif(not os.path.exists(alb.LEAN[0]), reason="lean.exe not installed")
def test_lean_accepts_example():
    with tempfile.TemporaryDirectory() as d:
        r = alb.certify(LAW, PROG, d, depths=(1,))
    assert r["ok"], r.get("why")
    assert set(r["axioms"]) <= alb.ALLOWED_AXIOMS and r["orientation"] == "law"


@pytest.mark.skipif(not os.path.exists(alb.LEAN[0]), reason="lean.exe not installed")
def test_lean_rejects_a_false_law():
    """Soundness guard: the same clause with a DIFFERENT law must not compile (the generator does not call
    check_law here, so the only gate is Lean)."""
    law, c = _clause()
    other = parse_law("x = (((y*y)*y)*x)*(z*y)")
    with tempfile.TemporaryDirectory() as d:
        res = alb.compile_lean(alb.full_file(other, c, "law", 1), os.path.join(d, "Bad.lean"))
    assert not res["ok"]
