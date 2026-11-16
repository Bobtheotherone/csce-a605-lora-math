"""Tests of p8.clause6_trace (instrumented copy of the clause checker) and p8.austin_lean_c (trace replay as a
core-Lean proof of Problem.AustinGoal, plus the consolidated router).  Non-target laws only: public Table 20.1 rows
and development rows of handoff/data/clause_rows.json.  Written by the takeover reviewer (2026-11-16); the builder
left no test file.  The Lean tests need lean.exe (about 1 s per file) and are skipped without it."""
import os

import pytest

from protected.phase5.terms5 import parse_law
from protected.phase6 import clause6
from protected.phase6.clausedsl6 import parse_program, nvars
from p8 import clause6_trace as CT
from p8 import austin_lean_c as AC

FREE = ("x = (y*((x*x)*y))*(z*z)", "=> C(<y,<<x,x>,y>>,<z,z>,x)")
PREM = ("x = (((y*y)*y)*x)*(y*z)", "S(y,z,h1) => C(<<<y,y>,y>,x>,h1,x)")
HAVE_LEAN = os.path.exists(AC.LEAN)
OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "runs8", "agents", "austin-lean-c",
                   "pytest")


def _pair(t):
    law = parse_law(t[0])
    return law, parse_program(t[1], nvars(law))


def test_copy_outside_the_instrumentation_is_byte_identical():
    """clause6_trace.py = clause6.py with one inserted section (from the instrumentation marker to `def _ren(`)."""
    src = open(clause6.__file__, encoding="utf-8").read()
    cp = open(CT.__file__, encoding="utf-8").read()
    head, rest = cp.split("# ================================================================ p8 instrumentation")
    tail = rest[rest.index("def _ren("):]
    assert src.startswith(head.rstrip("\n"))
    assert src.endswith(tail)
    assert len(head.rstrip("\n")) + len(tail) >= len(src) - 4      # nothing of clause6 is missing


@pytest.mark.parametrize("row", [FREE, PREM, (FREE[0], PREM[1]), (PREM[0], "=> C(<<<y,y>,y>,x>,z,x)")])
def test_trace_verdict_equals_trusted_verdict(row):
    law, cl = _pair(row)
    a = clause6.check_law(law, cl, 3000)
    b = CT.check_law_trace(law, cl, 3000)
    assert (a[0], a[1]) == (b[0], b[1])


def test_trace_of_the_premise_free_row():
    law, cl = _pair(FREE)
    ok, why, tr = CT.check_law_trace(law, cl, 3000)
    st = CT.trace_stats(tr)
    assert ok and st["root"] == 1 and st["split"] == 4 and st["closed_unify"] == 4 and st["closed_premises"] == 0


def test_replay_refuses_what_it_cannot_replay():
    law, cl = _pair(PREM)
    with pytest.raises(AC.Unsupported):                 # the checker closes a branch by its premise reasoning
        AC.lean_certificate(law, cl, 3000)
    law, cl = _pair((FREE[0], "S(x,x,h1) => C(<y,<h1,y>>,<z,z>,x)"))
    with pytest.raises(AC.Unsupported):                 # output only in a premise: functionality needs premises
        AC.lean_certificate(law, cl, 3000)


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
def test_replay_compiles_premise_free_row():
    law, cl = _pair(FREE)
    c = AC.lean_certificate(law, cl, 3000)
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, "free.lean")
    with open(p, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(c["full"])
    r = AC.compile_lean(p)
    assert r["ok"], r
    assert set(r["axioms"]) <= AC.ALLOWED


def test_router_classes():
    assert AC.program_class(_pair(FREE)[1]) == "free1"
    assert AC.program_class(_pair(PREM)[1]) == "prem1"
    assert AC.prem_shape(_pair(PREM)[1][0]) == "p1"
    # a bare clause (no law needed for the shape); takeover 2026-11-16: the law first used here is in a firewall
    # class (p8.common.firewall_keys) and was removed
    c = parse_program("S(x,z,h1) & S(h1,y,h2) => C(<y,h2>,<<x,x>,y>,x)", 3)[0]
    assert AC.prem_shape(c) == "p2-nested"
    assert AC.program_class(parse_program(FREE[1] + " ; " + FREE[1], 3)) == "multi"


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
@pytest.mark.parametrize("law_text,prog,routes,want_route,want_ori", [
    (FREE[0], FREE[1], None, "A", "law"),
    (FREE[0], FREE[1], ("C",), "C", "law"),
    (PREM[0], PREM[1], None, "B", "law"),
])
def test_router_compiles(law_text, prog, routes, want_route, want_ori):
    r = AC.certify_any(law_text, prog, os.path.join(OUT, "router"), routes=routes)
    assert r["ok"], r
    assert r["route"] == want_route and r["orientation"] == want_ori
    assert set(r["axioms"]) <= AC.ALLOWED


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
@pytest.mark.parametrize("routes", [None, ("C",)])
def test_router_dual_orientation(routes):
    """The program is a model of dual(target): the certificate is for the target, via the opposite operation."""
    from protected.phase5.terms5 import dual, show_law
    for base in (FREE,) if routes else (FREE, PREM):
        target = show_law(dual(parse_law(base[0])))
        r = AC.certify_any(target, base[1], os.path.join(OUT, "router"), routes=routes)
        assert r["ok"] and r["orientation"] == "dual", r


def test_router_examples_exclude_firewall_classes():
    from p8.clause_check2 import firewalled, load_pairs
    ex = AC.route_examples()
    assert ex and not any(firewalled(e["law"]) for e in ex)
    assert not any(firewalled(p["law"]) for p in load_pairs())


def test_router_refuses_unchecked_and_multi_clause_programs():
    r = AC.certify_any(FREE[0], PREM[1], os.path.join(OUT, "router"))
    assert not r["ok"] and "neither" in r["why"]
    r = AC.certify_any("x = (((y*y)*y)*x)*(y*z)", PREM[1] + " ; => C(<<<y,y>,y>,<x,x>>,z,y)",
                       os.path.join(OUT, "router"), orientation="law")
    assert not r["ok"]


@pytest.mark.skipif(not HAVE_LEAN, reason="lean.exe not found")
def test_replay_text_against_a_different_law_does_not_compile():
    """The Lean kernel is the acceptor: the replay of a correct trace, put under the header of another law, fails."""
    law, cl = _pair(FREE)
    c = AC.lean_certificate(law, cl, 3000)
    other = parse_law("x = (y*((x*x)*y))*(z*y)")
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, "wrong_law.lean")
    with open(p, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(AC.problem_header(other) + "\n" + c["submission"] + AC.FOOTER)
    assert not AC.compile_lean(p)["ok"]
