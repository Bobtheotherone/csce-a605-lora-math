"""Review tests of p8/presb.py (2026-11-16): the diagnostic (relativised) mode never certifies, and the closure test
that decides whether a relativised hit is a model.  Control laws only (no target); a few seconds, one Lean compile."""
import z3

from p8 import presb as P
from protected.phase5 import terms5 as T

PARITY = (((("mod", 1, 0, 0, 2, 0),), (1, 0, 1, 1)), (None, (1, 0, -1, 1)))     # x+1 if x even else x-1
HALF = ((None, (1, 0, 0, 2)),)                                                 # x // 2


def _closed_on_4z(op) -> str:
    X, Y = z3.Ints("X Y")
    s = z3.Solver()
    s.add(P.op_z3(op)(4 * X, 4 * Y) % 4 != 0)
    return str(s.check())


def test_relativised_hits_get_no_certificate(monkeypatch, tmp_path):
    monkeypatch.setattr(P, "family", lambda name, seed=0, n_rand=0: iter([PARITY]))
    res = P.search({"C0": "x = (x*y)*z"}, ["digit2"], str(tmp_path), embed=(4, 0))
    assert res["hits"] and all("lean" not in h for h in res["hits"])
    res = P.search({"C0": "x = (x*y)*z"}, ["digit2"], str(tmp_path), embed=None)
    assert res["hits"] and all("lean" in h for h in res["hits"]) or not res["hits"]


def test_closure_decides_submagma():
    assert _closed_on_4z(((None, (1, 1, 0, 1)),)) == "unsat"          # x + y keeps 4Z: closed
    assert _closed_on_4z(PARITY) == "sat"                              # 4x + 1 leaves 4Z
    assert _closed_on_4z(HALF) == "sat"                                # 4x // 2 = 2x leaves 4Z


def test_z3_unknown_is_not_a_hit():
    law = T.parse_law("x = (x*y)*z")
    r = P.z3_check(PARITY, law, timeout_ms=1)
    assert r["status"] in ("valid", "unknown")                         # never 'invalid' for a true law
    # the search counts only 'valid' as a hit: a stand-in that always answers 'unknown'
    import p8.presb as PP
    orig = PP.z3_check
    try:
        PP.z3_check = lambda *a, **k: {"status": "unknown", "seconds": 0.0}
        res = PP.search({"C0": "x = (x*y)*z"}, ["digit3x"], "unused", time_limit=5)
        assert res["hits"] == [] and sum(s["z3_unknown"] for s in res["stats"]["digit3x"].values()) > 0
    finally:
        PP.z3_check = orig
