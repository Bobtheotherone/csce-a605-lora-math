"""Tests of the recommended first-run row files (runs8/agents/data-v2/first_run/, written by
runs8/agents/data-v2/final_rows.py around p8.steps8_v2).  CPU only, no prover, no model.  Skipped when the files are
not there.  Run from lab/:  python -m pytest -q -p no:cacheprovider tests8/test_data_v2_first_run.py"""
import json

import pytest

from protected.phase5.terms5 import parse_law
from p8 import common as K
from p8 import steps8 as S
from p8 import steps8_v2 as V

D = V.OUT / "first_run"
pytestmark = pytest.mark.skipif(not (D / "first_run_info.json").exists(), reason="first-run files not built")


@pytest.fixture(scope="module")
def files():
    info = json.loads((D / "first_run_info.json").read_text())
    tr = json.loads((D / "step_rows_train.json").read_text())
    dv = json.loads((D / "step_rows_dev.json").read_text())
    return info, tr, dv


def test_hashes_and_counts(files):
    info, tr, dv = files
    assert K.sha_file(D / "step_rows_train.json") == info["train"]["sha256"]
    assert K.sha_file(D / "step_rows_dev.json") == info["dev"]["sha256"]
    assert len(tr) == info["train"]["rows"] and len(dv) == info["dev"]["rows"]
    assert info["prompt"] == S.PROMPT_ID and all(info["rebuild_equals_module_files_after_fix"].values())
    assert all(info["builders_files_reproduced_before_fix"].values())


def test_firewall_split_and_prompt(files):
    _, tr, dv = files
    bad = K.firewall_keys()
    assert V.assert_firewall(tr, bad) == len(tr) and V.assert_firewall(dv, bad) == len(dv)
    assert not any(S.is_dev(t) for t in {e["law"] for e in tr})
    assert all(S.is_dev(t) for t in {e["law"] for e in dv})
    cls = lambda rows: {K.key(parse_law(t)) for t in {e["law"] for e in rows}}
    assert not cls(tr) & cls(dv)
    v1dev = {e["law"] for e in json.loads((S.OUT / "step_rows_dev.json").read_text())}
    assert not v1dev & {e["law"] for e in tr}
    # leakage fix (2026-11-16): no class of the phase-5 HARD development pool (it contains runs8/sets/dev.json)
    pool = {K.key(parse_law(t)) for _, t in K.dev_laws("train", ("HARD",))}
    assert not (cls(tr) | cls(dv)) & pool
    for e in tr + dv:                                                        # nor as a target or a known line
        assert all(K.key(parse_law(t)) not in pool for t in [e["target"]] + e["known"])
    for e in tr + dv:
        assert e["prompt"] == S.prompt(e["law"], e["known"]) and e["prompt"].endswith("Derived:")
        assert set(e["target"]) <= S.ALPHABET and e["target"] != "x = y"


def test_targets_are_certified_lemmas_and_not_collapse_equivalent(files):
    _, tr, dv = files
    lem = {r["law"]: r["lemmas"] for r in json.loads(V.SRC.read_text())}
    for e in tr + dv:
        ls = lem[e["law"]]
        assert e["target"] in ls and all(k in ls for k in e["known"])
        assert V.kind(e["target"]) not in ("one-step collapse", "collapse", "trivial")
    assert len({(e["prompt"], e["target"]) for e in tr}) == len(tr)
