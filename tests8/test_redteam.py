"""Checks of the red-team evidence (deliverable redteam, completed by the attribution bundle): the reviewer's reruns
of 2026-11-16 (runs8/agents/redteam/rerun_20261116/) reproduce the stopped builder's outputs of 2026-11-13, and the
claims the red team makes from them hold in the stored files.  Reads stored JSON only: no prover, no Lean.

  python -m pytest tests8/test_redteam.py -q
"""
import json
from pathlib import Path

import pytest

RT = Path(__file__).resolve().parents[1] / "runs8" / "agents" / "redteam"
RR = RT / "rerun_20261116"


def _j(p):
    return json.loads(Path(p).read_text(encoding="utf-8"))


def _strip(d):
    if isinstance(d, dict):
        return {k: _strip(v) for k, v in d.items() if k not in ("written", "wall_secs")}
    if isinstance(d, list):
        return [_strip(x) for x in d]
    return d


@pytest.mark.parametrize("name", ["leak_result.json", "stats_table.json"])
def test_cpu_reruns_reproduce_the_builder(name):
    assert _strip(_j(RT / name)) == _strip(_j(RR / name))


def test_prover_and_lean_reruns_reproduce_the_builder():
    for name in ("legs_result.json", "statement_result.json"):
        if not (RR / name).exists():
            pytest.skip(f"{name} not rerun (needs AC power)")
        assert _strip(_j(RT / name)["summary"]) == _strip(_j(RR / name)["summary"]), name


def test_leg_soundness_claims():
    s = _j(RR / "legs_result.json")["summary"] if (RR / "legs_result.json").exists() else _j(RT / "legs_result.json")["summary"]
    assert s["all_refutations"] == s["refutations_with_exactly_one_negated_disjunct"] == 53
    assert s["refutations_with_other_count"] == [] and s["A_misidentified"] == 0
    assert (s["B_refutations"], s["B_lemma_proved"], s["B_direct_collapse(-1)"]) == (31, 30, 1)


def test_statement_claims():
    d = _j(RR / "statement_result.json") if (RR / "statement_result.json").exists() else _j(RT / "statement_result.json")
    verdicts = {r.get("verdict") for r in d["rows"]}
    assert verdicts <= {"identical text", "same statement up to bound-variable names"}
    assert d["summary"]["cases"] == 360 and d["summary"]["kernel_accepted"] == d["summary"]["kernel_tests"] == 10
    assert all(not r["alps_scan_submission"] and not r["alps_check_axioms"] and r["returncode"] == 0 for r in d["kernel"])


def test_leak_numbers_used_in_the_findings():
    k = _j(RR / "leak_result.json")
    assert k["proof_rows_in_firewall"] == k["step_rows_in_firewall"] == k["dev_in_firewall"] == 0
    assert k["dev_class_in_training"] == 7 and k["dev_laws_with_a_TRIVIAL_training_law_as_instance"] == 14
    assert k["heldout_training_laws_with_a_train_law_as_instance"] == 66 and k["step_targets_that_are_firewalled_laws"] == 44
    assert k["dev_used"] == 244                                   # development ids below L0300 only
