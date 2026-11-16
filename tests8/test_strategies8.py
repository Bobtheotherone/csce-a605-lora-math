"""Tests for p8.strategies8 that need no prover, no GPU and no network (pure Python, temporary directories)."""
import json

import pytest

from p8 import strategies8 as S8
from p8 import tptp as T


def test_every_strategy_is_plain_and_distinct():
    assert set(S8.PORTFOLIO) <= set(S8.STRATS)
    assert len(S8.PORTFOLIO) == len(set(S8.PORTFOLIO)) >= 2
    seen = {}
    for n, a in S8.STRATS.items():
        assert S8.is_plain(a), n
        assert "-sa" in a and a[a.index("-sa") + 1] in ("discount", "lrs", "otter"), n
        assert len(a) % 2 == 0, n                                   # option / value pairs only
        key = tuple(sorted(zip(a[0::2], a[1::2])))
        assert key not in seen, (n, seen.get(key))
        seen[key] = n


def test_baseline_pair_is_the_lab_pair():
    assert S8.STRATS["D10"] == T.CLEAN["D10"]
    assert S8.STRATS["LRS"] == T.CLEAN["LRS"]


def test_is_plain_rejects_portfolio_and_missing_flags():
    assert not S8.is_plain(["--mode", "casc"])
    assert not S8.is_plain(["-sa", "lrs", "-av", "off", "-tgt", "off"])                   # no TPTP proof output
    assert not S8.is_plain(["-sa", "lrs", "-av", "on", "-tgt", "off", "-p", "tptp"])
    assert not S8.is_plain(["-sa", "lrs", "-av", "off", "-tgt", "off", "-p", "tptp", "-ep", "RS"])
    assert S8.is_plain(["-sa", "lrs", "-av", "off", "-tgt", "off", "-p", "tptp"])


def test_install_registers_without_overwriting():
    before = {k: list(v) for k, v in T.CLEAN.items()}
    try:
        added = S8.install()
        assert set(added) == set(S8.STRATS) - set(before)
        for k, v in before.items():
            assert T.CLEAN[k] == v
        for n in S8.STRATS:
            assert T.CLEAN[n] == S8.STRATS[n]
        assert S8.install() == []                                   # idempotent
    finally:
        for k in list(T.CLEAN):
            if k not in before:
                del T.CLEAN[k]


def test_make_jobs_and_slices():
    probs = {f"p{i}": f"fof(a{i},axiom,$true)." for i in range(70)}
    jobs = S8.make_jobs(probs, ["D10", "LRS"], 2.0)
    assert len(jobs) == 140 and len({j["id"] for j in jobs}) == 140
    assert jobs[0]["id"] == "p0|D10" and jobs[70]["id"] == "p0|LRS" and jobs[0]["timeout"] == 2.0
    parts = S8.slices(jobs)
    assert [len(p) for p in parts] == [60, 60, 20] and max(map(len, parts)) <= S8.MAX_BATCH
    assert sum(parts, []) == jobs
    with pytest.raises(ValueError):
        S8.make_jobs(probs, ["D10"], 30.0)


def test_greedy_cover_and_unique():
    solved = {"A": {1, 2, 3}, "B": {3, 4}, "C": {1, 2, 3, 4, 5}, "D": {6}, "E": set()}
    assert S8.greedy_cover(solved) == [("C", 5, 5), ("D", 1, 6)]
    assert S8.greedy_cover(solved, first=("A", "B")) == [("A", 3, 3), ("B", 1, 4), ("C", 1, 5), ("D", 1, 6)]
    assert S8.greedy_cover({"A": {1}, "B": {1}}) == [("A", 1, 1)]   # tie -> name order; B adds nothing
    assert S8.unique_solves(solved) == {"A": [], "B": [], "C": [5], "D": [6], "E": []}


def test_summarise_and_solved_sets():
    res = {"x|D10": {"status": "Theorem", "secs": 0.5}, "y|D10": {"status": "Timeout", "secs": 2.0},
           "z|D10": {"status": "Theorem", "secs": 0.1}, "x|LRS": {"status": "Theorem", "secs": 1.5}}
    rows = S8.summarise(res, ["x", "y", "z"], ["D10", "LRS"])
    assert rows[0] == {"strategy": "D10", "ran": 3, "proved": 2, "status": {"Theorem": 2, "Timeout": 1},
                       "median_secs": 0.3, "max_secs": 0.5}
    assert rows[1]["ran"] == 1 and rows[1]["proved"] == 1 and rows[1]["median_secs"] == 1.5
    assert S8.solved_sets(res, ["x", "y", "z"], ["D10", "LRS"]) == {"D10": {"x", "z"}, "LRS": {"x"}}


def test_run_jobs_is_resumable_and_keeps_the_ledger(tmp_path, monkeypatch):
    calls = []

    def fake_run_batch(jobs, out_path, workers, log=print):
        calls.append((len(jobs), workers))
        with open(out_path, "a") as fh:
            for j in jobs:
                fh.write(json.dumps({"id": j["id"], "status": "Timeout", "secs": j["timeout"]}) + "\n")
        return {}

    monkeypatch.setattr(T, "run_batch", fake_run_batch)
    probs = {f"p{i}": "fof(a,axiom,$true)." for i in range(50)}
    jobs = S8.make_jobs(probs, ["D10", "LRS"], 2.0)                  # 100 jobs = 2 batches
    r1 = S8.run_jobs(jobs, "t", max_batches=1, out_dir=tmp_path, log=lambda *a: None)
    assert calls == [(60, S8.MAX_WORKERS)] and len(r1) == 60
    r2 = S8.run_jobs(jobs, "t", max_batches=5, out_dir=tmp_path, log=lambda *a: None)
    assert calls == [(60, 2), (40, 2)] and len(r2) == 100
    r3 = S8.run_jobs(jobs, "t", max_batches=5, out_dir=tmp_path, log=lambda *a: None)
    assert len(calls) == 2 and r3 == r2                             # nothing left: no prover call
    ledger = [json.loads(l) for l in (tmp_path / "batches.jsonl").read_text().splitlines()]
    assert [(b["batch"], b["jobs"]) for b in ledger] == [(0, 60), (1, 40)]
    assert S8.load(["t"], tmp_path) == r2
    with pytest.raises(ValueError):                                 # another job list under the same tag
        S8.run_jobs(jobs[:10], "t", out_dir=tmp_path, log=lambda *a: None)


def test_translate_reports_failure_instead_of_raising():
    ok, why = S8.translate("x = (y*x)*y", "no proof here")
    assert ok is False and isinstance(why, str) and why
