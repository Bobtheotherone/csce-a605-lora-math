"""p8.saturate8 (ALPS's construction channel): pure-Python tests, no prover call.
Run from lab/ with PYTHONPATH = lab/compat;lab :  python -m pytest tests8/test_extra_axiom.py -q"""
import json

import p8.saturate8 as s8
from protected.phase5.terms5 import parse_law, show_law

LAW = "x = y*(x*(x*(y*(z*z))))"          # public Austin law 4916 (ALPS's own selftest law)


def test_problems_text():
    a, b = s8.problems([LAW, "x*y = x*z"], LAW)
    assert a.count("axiom") == 2 and a.count("conjecture") == 1 and "nt" not in a
    assert b.count("axiom") == 3 and "conjecture" not in b and s8.NONTRIVIAL in b
    assert "fof(e0,axiom,![X0,X1,X2]: (X0 = m(X1,m(X0,m(X0,m(X1,m(X2,X2)))))))." in a
    assert "fof(e1,axiom,![X0,X1,X2]: (m(X0,X1) = m(X0,X2)))." in b
    assert a.rstrip().endswith("fof(goal,conjecture,![X0,X1,X2]: (X0 = m(X1,m(X0,m(X0,m(X1,m(X2,X2))))))).")


def test_alps_arguments():
    # external/ALPS/judge/llm_construct.py, certify
    assert s8.A_ARGS == ["--mode", "casc"]
    assert s8.B_ARGS == ["-sa", "otter", "--show_active", "on"]
    assert s8.NONTRIVIAL == "fof(nt,axiom,?[U,V]: U != V)."


def test_verdict_logic():
    v = lambda a, b: s8.verdict([LAW], LAW, a, b)
    r = v({"status": "Theorem"}, {"status": "Satisfiable", "tail": "% SZS status Satisfiable for p"})
    assert r["proves_law"] and r["saturates"] and r["certified"] and not r["collapses"]
    r = v({"status": "Theorem"}, {"status": "Satisfiable", "tail": "Refutation not found, incomplete strategy"})
    assert not r["saturates"] and not r["certified"]
    r = v({"status": "Theorem"}, {"status": "Timeout", "tail": ""})
    assert r["proves_law"] and not r["saturates"] and not r["certified"] and not r["collapses"]
    r = v({"status": "Theorem"}, {"status": "Unsatisfiable", "proof": "..."})
    assert r["collapses"] and not r["saturates"] and not r["certified"]
    r = v({"status": "CounterSatisfiable"}, {"status": "Satisfiable", "tail": ""})
    assert not r["proves_law"] and r["saturates"] and not r["certified"]
    r = v({"status": "member"}, {"status": "Satisfiable", "tail": ""})
    assert r["proves_law"] and r["certified"]
    r = v({}, {})
    assert not r["proves_law"] and not r["saturates"] and r["a_status"] == "missing" and r["b_status"] == "missing"
    # GaveUp (an incomplete strategy that saturated) is never a model
    assert not v({"status": "Theorem"}, {"status": "GaveUp", "tail": ""})["saturates"]


def test_same_eq():
    assert s8.same_eq("x*y = y*x", "y*x = x*y")
    assert s8.same_eq("x*(y*y) = x", "z = z*(w*w)")
    assert not s8.same_eq("x*y = x", "x*y = y")


def test_extra_equations():
    for law in (LAW, "x = (y*(z*y))*(((x*(y*x))*x)*y)", "x = (y*z)*(x*(z*(z*z)))"):
        eqs = s8.extra_equations(law)
        names = [n for n, _ in eqs]
        assert len(eqs) <= 40 and len(set(names)) == len(names)
        for want in ("idem", "lproj", "rproj", "left-only", "right-only"):
            assert want in names
        for i, (_, e) in enumerate(eqs):
            assert not s8.same_eq(e, law)
            assert not any(s8.same_eq(e, f) for _, f in eqs[:i])
        subs = [(n, e) for n, e in eqs if n.startswith("sub:")]
        assert 0 < len(subs) <= 12
        rhs_text = show_law(parse_law(law)).split(" = ", 1)[1]
        for n, e in subs:
            assert isinstance(e[1], int) or isinstance(e[0], int)      # 'subterm = variable'
            assert n[4:].rsplit("=", 1)[0] in rhs_text                 # the subterm occurs in the law
    assert len(s8.extra_equations(LAW, cap=5)) == 5
    assert len(s8.FIXED) == 28


def test_proper_subterms_and_shape():
    law = parse_law(LAW)
    subs = s8.proper_subterms(law[1])
    assert [s8.show(t) for t in subs] == ["z*z", "y*(z*z)", "x*(y*(z*z))", "x*(x*(y*(z*z)))"]
    sh = s8.shape(LAW)
    assert sh["order"] == 5 and sh["nvars"] == 3 and sh["x_count"] == 2 and sh["root"] == "R"
    assert sh["x_first"] is False and sh["x_last"] is False and sh["skeleton"] == ".*(.*(.*(.*(.*.))))"


def test_check_many_jobs(monkeypatch, tmp_path):
    seen = {}

    def fake(jobs, out_path, workers, log):
        seen["jobs"], seen["workers"] = jobs, workers
        return {j["id"]: {"id": j["id"], "status": "Theorem" if j["id"].endswith("|A") else "Timeout", "secs": 0.1,
                          "tail": ""} for j in jobs}
    monkeypatch.setattr(s8, "run_batch", fake)
    res = s8.check_many([("p", [LAW, "x*x = x"], LAW), ("q", ["x*y = x"], LAW)], tmp_path / "o.jsonl", timeout=2.0,
                        member_shortcut=True)
    ids = [j["id"] for j in seen["jobs"]]
    assert ids == ["p|B", "q|A", "q|B"] and seen["workers"] == 2      # the law is a member of p's E: no query (A)
    assert all(j["timeout"] == 2 for j in seen["jobs"])
    assert [j["args"] for j in seen["jobs"]] == [s8.B_ARGS, s8.A_ARGS, s8.B_ARGS]
    assert res["p"]["a_status"] == "member" and res["p"]["proves_law"] and not res["p"]["saturates"]
    assert res["q"]["proves_law"] and res["q"]["b_status"] == "Timeout"
    res = s8.check_many([("p", [LAW], LAW)], tmp_path / "o2.jsonl")
    assert [j["id"] for j in seen["jobs"]] == ["p|A", "p|B"]           # default: both queries, as ALPS runs them


def test_stored_selftest_matches_alps():
    """the stored live run of ALPS's three selftest cases (python -m p8.saturate8 selftest)."""
    f = s8.OUT / "selftest.json"
    if not f.exists():
        import pytest
        pytest.skip("no stored selftest")
    d = json.loads(f.read_text(encoding="utf-8"))
    assert d["ok"] and [r["certified"] for r in d["rows"]] == [True, False, False]
