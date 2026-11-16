"""Checks of the public record check of 2026-11-16 (deliverable record-status, completed by the attribution bundle).

Run from lab/:  python -m pytest tests8/test_record_status.py -q
The tests read only files written for this deliverable; they open no target file and no web page.
"""
import json
import re
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
AG = LAB / "runs8" / "agents" / "record-status"
DAY = "20261116"
LOG = AG / f"observations_{DAY}.jsonl"
TABLE = AG / f"table_{DAY}.txt"
DOC = LAB / "research" / f"record_check_{DAY}.md"

# text that would mean a law, a construction or an answer field leaked into the record
LAWLIKE = [
    re.compile("[a-z]\\s*[◇∘⋄·]\\s*[a-z(]"),       # x <diamond> y
    re.compile(r"\b[a-z]\s\*\s[a-z(]"),                                  # x * y
    re.compile(r"[xyzwuv)]\*[(xyzwuv]"),                                 # x*y
    re.compile(r"\b[xyzwuv]\s*=\s*[xyzwuv(]"),                           # x = (...
]
FORBIDDEN = ["model_witness", "baseline_resolution", "cert_id", "_quarantine", "hunt_open_list"]


def rows():
    return [json.loads(l) for l in LOG.read_text(encoding="utf-8").splitlines() if l.strip()]


def test_log_wellformed_and_clock_window():
    rs = rows()
    assert len(rs) >= 12 and len({r["id"] for r in rs}) == len(rs)
    for r in rs:
        for k in ("id", "group", "source", "url", "status", "window_start", "logged_at", "stage"):
            assert r.get(k), (r.get("id"), k)
        assert r["group"] in "123456"
        assert r["window_start"] < r["logged_at"] and r["logged_at"].startswith("2026-11-16")
        assert "http" in r["url"] or r["url"].startswith("WebSearch")
    assert {r["group"] for r in rs} == set("123456")


def test_document_is_built_from_the_log():
    doc = DOC.read_text(encoding="utf-8")
    table = TABLE.read_text(encoding="utf-8")
    for r in rows():
        assert f"| {r['id']} |" in doc and f"| {r['id']} |" in table, r["id"]
        assert r["status"].replace("|", "/") in doc, r["id"]                  # transcribed, not paraphrased
    for law in ("E9663", "E36487", "E23357", "E23653"):
        assert law in doc
    assert "What could not be checked" in doc and "Firewall statement" in doc
    assert "09:41:44 to 09:44:52" in doc and "09:41:44" in rows()[0]["window_start"]


def test_key_rows():
    by = {r["id"]: r for r in rows()}
    assert "INFINITE-MODEL CERTIFICATES PENDING 4: E9663, E36487, E23357, E23653" in by["O1"]["status"]
    assert "e831af76" in by["A2"]["status"] and "Exactly 1 commit" in by["A2"]["status"]
    assert "v3 2026-09-22" in by["T1"]["status"]
    assert by["Z1"]["status"].startswith("NOT READABLE")


def test_no_law_text_or_answer_field():
    for p in (LOG, TABLE, DOC):
        t = p.read_text(encoding="utf-8")
        for rx in LAWLIKE:
            m = rx.search(t)
            assert m is None, (p.name, m.group(0))
        for w in FORBIDDEN:
            assert w not in t, (p.name, w)
