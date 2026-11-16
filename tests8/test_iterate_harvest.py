"""Unit tests of p8.iterate8 (harvest, merge and its firewall, arm-resume repair).  CPU only, no prover, no model.
Fixtures use non-target laws of runs8/sets/dev.json (ids below L0300); firewall keys are synthetic."""
import hashlib
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law
from p8 import common as K
from p8 import iterate8 as I
from p8 import steps8 as S

DEV = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
LAW0, LAW1, LAW2 = DEV["L0000"], DEV["L0001"], DEV["L0002"]
C1, C2 = I.norm_text("x*x = x"), I.norm_text("x*y = y*x")


def make_run(tmp_path: Path) -> Path:
    run = tmp_path / "arm"
    run.mkdir()
    st = {"L0000": {"law": LAW0, "cuts": [C1, C2], "proofs": [[C1, ""], [C2, ""]], "secs": 2.0, "legs": 2, "solved": False, "tried": 9},
          "L0001": {"law": LAW1, "cuts": [C1], "proofs": [[C1, ""], [None, ""]], "secs": 1.0, "legs": 2, "solved": True, "tried": 4},
          "L0002": {"law": LAW2, "cuts": [], "proofs": [], "secs": 2.0, "legs": 1, "solved": False, "tried": 5}}
    (run / "states.json").write_text(json.dumps(st))
    (run / "lean_report.json").write_text(json.dumps({"L0001": {"lean_ok": True, "sha256": "ab" * 32}}))
    return run


def test_harvest_rows_have_the_run_time_prompt(tmp_path):
    h = I.harvest_run(make_run(tmp_path), rnd=3)
    cut = [r for r in h["rows"] if r["prov"]["kind"] == "cut"]
    assert [(r["prov"]["law_id"], r["target"]) for r in cut] == [("L0000", C1), ("L0000", C2), ("L0001", C1)]
    assert cut[0]["prompt"] == S.prompt(LAW0, []) and cut[1]["prompt"] == S.prompt(LAW0, [C1])
    assert all(r["prov"]["round"] == 3 for r in h["rows"])
    assert cut[0]["prov"]["solved"] is False and cut[0]["prov"]["lean_ok"] is False
    assert cut[2]["prov"]["solved"] is True and cut[2]["prov"]["lean_ok"] is True and cut[2]["prov"]["lean_sha256"] == "ab" * 32
    seq = [r for r in h["rows"] if r["prov"]["kind"] == "seq"]
    assert seq and all(r["prov"]["law_id"] == "L0001" for r in seq)      # whole sequence only for the solved chain
    assert h["stats"]["solved"] == 1 and h["stats"]["with_cut"] == 2 and h["stats"]["laws"] == 3


def test_carried_cuts_are_not_harvested_twice(tmp_path):
    run = make_run(tmp_path)
    st = json.loads((run / "states.json").read_text())
    st["L0000"]["carried_cuts"] = 1
    (run / "states.json").write_text(json.dumps(st))
    h = I.harvest_run(run, rnd=1)
    assert [r["target"] for r in h["rows"] if r["prov"]["law_id"] == "L0000"] == [C2]
    assert h["stats"]["cuts_carried"] == 1


def test_merge_dedup_idempotent_and_split(tmp_path):
    h = I.harvest_run(make_run(tmp_path), rnd=0)["rows"]
    base = [{"prompt": S.prompt(LAW2, []), "target": C1, "law": LAW2}]
    tr, dv, prov, info = I.merge_rows(base, [], h, set())
    tr2, dv2, prov2, info2 = I.merge_rows(base, [], h, set())
    assert (tr, dv, prov, info) == (tr2, dv2, prov2, info2)                    # deterministic
    keys = [(r["prompt"], r["target"]) for r in tr + dv]
    assert len(keys) == len(set(keys))                                          # no duplicate row
    assert info["excluded"].get("duplicate", 0) >= 1                            # the seq row equal to the cut row
    assert tr[:1] == base and info["added_train"] + info["added_dev"] == len(prov) == 3
    for q in prov:
        assert q["split"] == ("dev" if S.is_dev(q["law"]) else "train") and q["target_law"] is False
    tr3, _, _, _ = I.merge_rows(base, [], h, set(), new_repeat=2)
    assert len(tr3) - len(base) == 2 * info["added_train"]
    again = I.merge_rows(tr, dv, h, set())[3]                                   # merging the same harvest again adds nothing
    assert again["added_train"] + again["added_dev"] == 0


def test_merge_firewall(tmp_path):
    h = I.harvest_run(make_run(tmp_path), rnd=0)["rows"]
    bad = {K.key(parse_law(LAW0)), K.key(parse_law(LAW1))}                      # synthetic: pretend both are targets
    _, _, prov, info = I.merge_rows([], [], h, bad)
    assert prov == [] and info["excluded"]["firewall"] == len(h)                # no flag: nothing of a target law
    tr, dv, prov, info = I.merge_rows([], [], h, bad, allow_certified_targets=True)
    assert prov and all(q["law_id"] == "L0001" and q["lean_ok"] and q["target_law"] for q in prov)   # only the Lean-certified chain
    assert all(r["law"] == LAW1 for r in tr + dv)
    assert info["excluded"]["firewall"] == 2                                    # the two cuts of the uncertified chain
    with pytest.raises(AssertionError):                                         # a target law in the base rows is refused
        I.merge_rows([{"prompt": "p", "target": "t", "law": LAW0}], [], [], bad, allow_certified_targets=True)


def test_merge_holdout_and_unsolved(tmp_path):
    h = I.harvest_run(make_run(tmp_path), rnd=0)["rows"]
    _, _, prov, info = I.merge_rows([], [], h, set(), holdout=["L0001"])
    assert all(q["law_id"] == "L0000" for q in prov) and info["excluded"]["holdout"] >= 2
    _, _, prov, info = I.merge_rows([], [], h, set(), unsolved="drop")
    assert all(q["law_id"] == "L0001" for q in prov) and info["excluded"]["unsolved"] == 2
    _, _, prov, info = I.merge_rows([], [], h, set(), per_law_cap=1)
    assert len(prov) == 2 and info["excluded"]["cap"] >= 1


def test_repair_arm_resume_sets_aside_unchecked_texts(tmp_path):
    run = tmp_path / "arm"
    run.mkdir()
    (run / "texts_r0.json").write_text(json.dumps({"round": 0, "texts": {}}))
    (run / "texts_r1.json").write_text(json.dumps({"round": 1, "texts": {}}))
    (run / "states.json").write_text(json.dumps({"L0000": {"law": LAW0, "cuts": [], "proofs": [], "solved": False,
                                                           "history": [{"round": 0}]}}))
    assert I.repair_arm_resume(run) == ["texts_r1.json"]
    assert (run / "texts_r0.json").exists() and not (run / "texts_r1.json").exists()
    assert (run / "orphan0_texts_r1.json").exists()                              # set aside, not deleted
    assert I.repair_arm_resume(run) == []


def test_full_sequence_matches_the_base_proof_rows():
    row = json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())[0]
    pid = "P" + hashlib.sha1(row["law"].encode()).hexdigest()[:12] + "|" + row["strategy"]
    proof = None
    with open(K.LAB / "runs8" / "data" / "prove_clean_t5.jsonl", encoding="utf-8") as f:
        for line in f:
            if pid in line[:200] or pid in line:
                rec = json.loads(line)
                if rec.get("id") == pid and rec.get("proof"):
                    proof = rec["proof"]
                    break
    if proof is None:
        pytest.skip("proof text of the first base row not found under the documented id")
    seq, bad = I.full_sequence({"law": row["law"], "cuts": [], "proofs": [[None, proof]], "solved": True})
    assert bad == 0
    assert seq == [w for w in row["lemmas"] if w not in ("x = y", I.norm_text(row["law"]))]
