"""Review tests of p8.saturate8 (2026-11-16): the development guard in front of every prover call.  No prover call,
no target law (the exclusion predicate is replaced by a harmless stand-in)."""
import p8.finmodel as fm
import p8.saturate8 as s8

LAW = "x = y*(x*(x*(y*(z*z))))"          # public Austin law 4916
FLAG = "x = (y*x)*(x*y)"                 # a harmless stand-in for an excluded law (it is not one)


def _fake_batch(seen):
    def fake(jobs, out_path, workers, log):
        seen.extend(j["id"] for j in jobs)
        return {j["id"]: {"id": j["id"], "status": "Satisfiable", "secs": 0.1, "tail": ""} for j in jobs}
    return fake


def test_guard_drops_items_before_the_prover(monkeypatch, tmp_path):
    seen = []
    monkeypatch.setattr(s8, "run_batch", _fake_batch(seen))
    monkeypatch.setattr(fm, "is_excluded", lambda law: s8.same_eq(law, FLAG))
    res = s8.check_many([("ok", [LAW], LAW), ("bad", [LAW, FLAG], LAW), ("rev", [LAW, "(y*x)*(x*y) = x"], LAW)],
                        tmp_path / "o.jsonl", member_shortcut=True)
    assert seen == ["ok|B"]                                   # the excluded law reached no prover job
    for i in ("bad", "rev"):                                  # both orientations of the law are caught
        assert res[i]["skipped"] and not res[i]["certified"] and res[i]["law"] is None and res[i]["E"] is None
    assert res["ok"]["certified"] and not res["ok"].get("skipped")


def test_guard_can_be_disabled_explicitly(monkeypatch, tmp_path):
    seen = []
    monkeypatch.setattr(s8, "run_batch", _fake_batch(seen))
    monkeypatch.setattr(fm, "is_excluded", lambda law: True)
    s8.check_many([("x", [LAW], LAW)], tmp_path / "o.jsonl", exclude=None)
    assert seen == ["x|A", "x|B"]


def test_non_law_equations_are_never_flagged(monkeypatch):
    monkeypatch.setattr(fm, "is_excluded", lambda law: True)
    assert not s8.dev_excluded(["x*y = y*x", "(x*y)*z = x*(y*z)"])
    assert s8.dev_excluded(["x*y = y*x", "x = x*x"])


def test_real_guard_spares_public_austin_laws_and_small_equations():
    assert not s8.dev_excluded([LAW] + [e for _, e in s8.FIXED])


def test_affected_stage_is_refused(monkeypatch):
    import sys
    import pytest
    monkeypatch.setattr(sys, "argv", ["saturate8", "pilot-g"])
    with pytest.raises(SystemExit):
        s8.main()
