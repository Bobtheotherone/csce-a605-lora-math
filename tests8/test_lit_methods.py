"""Structural checks of research/PHASE8_LIT_METHODS.md (a WEB deliverable: methods, not answers).
Added at the 2026-11-16 takeover.  No network, no prover, no model.
  python -m pytest -q -p no:cacheprovider tests8/test_lit_methods.py     (from lab/)"""
import re
from pathlib import Path

DOC = Path(__file__).resolve().parents[1] / "research" / "PHASE8_LIT_METHODS.md"
TEXT = DOC.read_text(encoding="utf-8")


def sections():
    parts = re.split(r"(?m)^### (R\d+)\. ", TEXT)
    return {parts[i]: parts[i + 1] for i in range(1, len(parts) - 1, 2)}


def test_at_most_twelve_ranked_recommendations():
    s = sections()
    assert 1 <= len(s) <= 12
    assert list(s) == [f"R{i}" for i in range(1, len(s) + 1)]            # ranked, numbered in order


def test_each_recommendation_has_source_change_cost_and_test():
    for name, body in sections().items():
        body = body.split("\n## ")[0]
        assert ("http" in body) or ("Source: none" in body), name        # a URL, or says plainly that it has none
        assert ("Changes in p8" in body) or ("What:" in body), name
        assert "Cost" in body and "Test" in body, name


def test_source_and_inference_are_kept_apart():
    assert "**Source says**" in TEXT and "**Inference**" in TEXT
    assert TEXT.count("Inference") >= 10 and TEXT.count("Source says") >= 10


def test_no_answer_file_or_answer_field_is_referenced():
    banned = ("model_witness", "baseline_resolution", "_quarantine_trace_tree", "runs8/sweep", "hunt_open_list",
              "targets.json", "runs7h", "llm_runs", "ALPS/certs")
    assert not [b for b in banned if b in TEXT]


def test_unverified_items_are_listed_and_the_file_is_stamped():
    assert "## 5. Not verified" in TEXT
    assert re.search(r"Stamped 20\d\d-\d\d-\d\d \d\d:\d\d:\d\d \(system clock", TEXT)


def test_no_long_verbatim_quotes():
    quotes = re.findall(r"\"([^\"\n]{120,})\"", TEXT)                      # nothing long between double quotes
    assert not quotes
