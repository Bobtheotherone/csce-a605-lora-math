"""Checks of section 8 (amendments of 2026-11-16) of research/PHASE8_DESIGN.md: every number it cites equals the
value in the stored file it names.  CPU only; reads stored JSON files only.

  python -m pytest tests8/test_design_doc_amendments.py -q
"""
import json
import re
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
DOC = LAB / "research" / "PHASE8_DESIGN.md"
AG = LAB / "runs8" / "agents"


def _sec8() -> str:
    text = DOC.read_text(encoding="utf-8")
    return text.split("## 8. Amendments of 2026-11-16")[1].split("## Appendix: number table")[0]


def _j(p):
    return json.loads((AG / p).read_text(encoding="utf-8"))


def test_section_8_exists_and_names_its_sources():
    s = _sec8()
    for a in ("A1.", "A2.", "A3.", "A4.", "A5.", "A6.", "A7."):
        assert f"**{a}" in s, a
    for f in ("c0_overlap.json", "leak_result.json", "instance_check.json", "legs_result.json", "pilot_summary.json"):
        assert f in s, f


def test_section_8_numbers_match_the_files():
    s = _sec8()
    c0 = _j("design-doc/c0_overlap.json")
    leak = _j("redteam/rerun_20261116/leak_result.json")
    inst = _j("controls/instance_check.json")
    legs = _j("redteam/legs_result.json")["summary"]
    tri = _j("collapse-anatomy/pilot_triv/pilot_summary.json")["summary"]
    assert c0["c0_class_key_in_train_rows"] == leak["dev_class_in_training"] == 7 and "found 7 laws" in s
    assert c0["c0_text_in_proof_rows"] == 3 and "(3 with the same text)" in s
    assert leak["dev_laws_with_a_TRIVIAL_training_law_as_instance"] == 14 and "and 14 laws" in s
    assert inst["dev_with_an_instance_training_law"] == 8 and "8 C0 laws" in s
    assert inst["same_class_neighbours_used"] == 0
    assert (legs["B_refutations"], legs["B_lemma_proved"], legs["B_direct_collapse(-1)"]) == (31, 30, 1)
    assert "30 of 31" in s
    assert tri["laws"] == 32 and tri["laws with at least one library lemma proved"] == 27
    assert tri["control: laws solved by the plain prover (x = y only, same b and strategy)"] == 28
    assert tri["laws solved with the library (all legs)"] == 0 and tri["legs run"] == 7
    assert "27 trivial laws" in s and "28 of the 32" in s and "27 of 27" in s
    close = (AG / "collapse-anatomy" / "pilot_close_triv.md").read_text(encoding="utf-8")
    assert "| closing_call_solved | 27 |" in close
    assert leak["step_targets_that_are_firewalled_laws"] == 44 and "44 distinct targets" in s


def test_section_8_has_no_law_text():
    s = _sec8()
    assert not re.search(r"\bE\d{4,5}\b", s) and not re.search(r"\bH\d{4}\b", s)
    assert not re.search(r"[xyzwuv)] \* [(xyzwuv]|[xyzwuv)]\*[(xyzwuv]", s)


def test_section_9_claim_protocol():
    text = DOC.read_text(encoding="utf-8")
    s = text.split("## 9. Claim protocol")[1].split("## Appendix: number table")[0]
    steps = re.findall(r"^(\d)\. \*(\w[\w -]*?)\.?\*", s, flags=re.M)
    assert [n for n, _ in steps] == [str(k) for k in range(1, 10)], steps
    names = [t for _, t in steps]
    assert names[:5] == ["Lean", "ALPS judge", "Provenance", "Controls", "Necessity"], names
    for p in ("P1", "P2", "P3", "P4", "P5", "P6", "P7"):
        assert re.search(r"\b" + p + r"\s+`p8/", s), p
    assert "record_check_20261116.md" in s and (LAB / "research" / "record_check_20261116.md").exists()
    assert "_bundles" not in text                                   # every reference points to a file on disk
    assert not re.search(r"[xyzwuv)] \* [(xyzwuv]|[xyzwuv)]\*[(xyzwuv]", s)
