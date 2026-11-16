"""Review tests of p8/treemodel.py (2026-11-16): the measure condition of the clause translation and the exclusion in
the cross-check.  CPU only, no target law; a few seconds (one small process pool)."""
import json

import p8.finmodel as fm
from p8 import treemodel as tm
from protected.phase5.terms5 import parse_law
from protected.phase6.clausedsl6 import parse_program as cparse

LAW = "x = (((((y*z)*y)*z)*x)*x)*(y*z)"
PROG = "S(y,z,h1) & S(y,z,h2) => C(<<<<h1,y>,z>,x>,x>,h2,x)"


def test_measure_safe():
    assert tm.measure_safe(cparse(PROG, 3))
    assert tm.measure_safe(cparse("S(x,y,h1) => C(<x,y>,y,x)", 2))
    assert not tm.measure_safe(cparse("S(<x,y>,y,h1) => C(<x,y>,y,x)", 2))      # input = a whole head input
    assert not tm.measure_safe(cparse("S(y,z,h1) & S(h1,x,h2) => C(<y,z>,x,h2)", 3))  # input bound only by a premise


def test_illegal_call_changes_nothing_when_measure_safe():
    """On a measure-safe program the TM operation equals the clause semantics on small trees."""
    from protected.phase6.clause6 import Concrete
    cl = cparse(PROG, 3)
    m, cm = tm.Model(tm.from_clauses(cl, 3)), Concrete(cl)
    trees = [t for k in range(3) for t in tm.trees_exact(k)]
    pool = trees + tm.adversarial_pool(m.rules)[:20]
    assert all(m.op(a, b) == cm.op(a, b) for a in pool for b in pool)


def test_crosscheck_skips_excluded_rows(tmp_path, monkeypatch, capsys):
    assert not fm.is_excluded(LAW)                                   # precondition: a development law
    rows = [{"law": LAW, "program": PROG}, {"law": LAW, "program": PROG, "orientation": "law"}]
    rp = tmp_path / "rows.json"
    rp.write_text(json.dumps(rows), encoding="utf-8")
    calls = []

    def fake_excluded(law):
        calls.append(law)
        return len(calls) == 2                                       # flag the second row only
    monkeypatch.setattr(fm, "is_excluded", fake_excluded)
    out = tmp_path / "x.jsonl"
    done = tm.crosscheck(str(rp), str(out), seconds=60, workers=1, clause_branches=500, budget=2000)
    recs = [json.loads(l) for l in out.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert done == 1 and [r["i"] for r in recs] == [0] and recs[0]["status"] == "translated" and recs[0]["tm_ok"]
    assert recs[0]["measure_safe"] is True
    assert "1 rows of 2 skipped" in capsys.readouterr().out
