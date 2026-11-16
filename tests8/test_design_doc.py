"""Checks of research/PHASE8_DESIGN.md (agent design-doc).  CPU only, no prover, no model, no target file.

  python -m pytest tests8/test_design_doc.py -q
What is checked: (1) every number tagged [Nxx] equals the value stored in runs8/agents/design-doc/numbers.json at
the path given in the appendix, and equals the number printed next to the tag in the text; (2) every framework
label cited exists in the framework files; (3) the derived statistics are recomputed independently; (4) the
document contains no law text and no target id; (5) the six required sections are present.
"""
from __future__ import annotations

import json
import math
import re
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
DOC = LAB / "research" / "PHASE8_DESIGN.md"
NUM = LAB / "runs8" / "agents" / "design-doc" / "numbers.json"
FRAME = LAB.parent / "handoff" / "framework"
ROW = re.compile(r"^\| (N\d\d) \| (\S+) \| (.*) \|\s*$")
NUMERIC = re.compile(r"^-?\d+(\.\d+)?$")


def _doc() -> str:
    return DOC.read_text(encoding="utf-8")


def _table() -> dict:
    out = {}
    for line in _doc().splitlines():
        m = ROW.match(line)
        if m:
            assert m.group(1) not in out, f"duplicate tag {m.group(1)}"
            out[m.group(1)] = (m.group(2), m.group(3).strip())
    return out


def _resolve(obj, path: str):
    for part in path.split("/"):
        obj = obj[int(part)] if isinstance(obj, list) else obj[part]
    return obj


def test_appendix_matches_numbers_file():
    numbers = json.loads(NUM.read_text(encoding="utf-8"))
    table = _table()
    assert len(table) >= 50
    for tag, (path, shown) in table.items():
        assert str(_resolve(numbers, path)) == shown, f"{tag}: {path} is {_resolve(numbers, path)!r}, document says {shown!r}"


def test_every_tag_in_the_text_is_in_the_appendix_and_agrees():
    table = _table()
    body = _doc().split("## Appendix: number table")[0]
    used = re.findall(r"\[(N\d\d)\]", body)
    assert used, "no tagged number in the text"
    assert set(used) <= set(table), sorted(set(used) - set(table))
    assert set(table) <= set(used), f"appendix rows never cited: {sorted(set(table) - set(used))}"
    checked = 0
    for m in re.finditer(r"(\S+) \[(N\d\d)\]", body):
        token, tag = m.group(1).strip("`(|"), m.group(2)
        shown = table[tag][1]
        if NUMERIC.match(shown) and NUMERIC.match(token):
            assert float(token) == float(shown), f"{tag}: text has {token}, appendix has {shown}"
            checked += 1
    assert checked >= 40, checked


def test_cited_framework_labels_exist():
    src = "".join((FRAME / n).read_text(encoding="utf-8", errors="replace")
                  for n in ("blueprint.md", "lora_discovery_specification.md", "mathematical_audit.md"))
    src += (LAB.parent / "handoff" / "INVARIANTS.md").read_text(encoding="utf-8", errors="replace")
    labels = set(re.findall(r"(?<![A-Za-z0-9])([DTPCLR]\d{1,2}\.\d{1,2})(?![\d.])", _doc()))
    assert len(labels) >= 25, sorted(labels)
    missing = sorted(l for l in labels if not re.search(r"(?<![A-Za-z0-9])" + re.escape(l) + r"(?!\d)", src))
    assert not missing, missing
    for must in ("D12.1", "T6.7", "D6.13", "D12.8", "T12.3", "T9.3", "D6.9", "D9.1", "T10.1"):
        assert must in labels, must


def test_derived_statistics_recomputed():
    n = json.loads(NUM.read_text(encoding="utf-8"))
    q1 = n["q1_design"]
    k, alpha, n1 = q1["comparisons_K"], q1["alpha"], q1["n_reserved"]
    assert k == 7 and n1 == n["dev_set"]["n_reserved_from_L0300"]
    assert n["dev_set"]["n_below_L0300"] + n1 == n["dev_set"]["n"]

    def tail(a, b):
        return sum(math.comb(a + b, j) for j in range(a, a + b + 1)) / 2 ** (a + b)
    for b, rec in q1["sign_test_min_discordant"].items():
        a = rec["min_lora_only"]
        assert tail(a, int(b)) <= alpha / k < tail(a - 1, int(b)), (a, b)
    hw = 2 * math.sqrt(math.log(k / alpha) / (2 * n1))
    assert abs(hw - q1["hoeffding_halfwidth_paired_range2"]) < 1e-4
    assert q1["hoeffding_net_laws_needed"] == math.ceil(hw * n1)
    be = n["break_even"]
    big = be["per_law_budget_B_secs"]
    assert big == 120.0 and be["D_train_4B_measured"] is None
    for sc in be["scenarios"].values():
        d = sc["D_seconds"]
        assert sc["min_N_if_saving_equals_full_budget"] == math.ceil(d / big)
        assert abs(sc["required_share_lora_only_if_saving_is_full_budget"]["q1_reserved"] - d / (n1 * big)) < 1e-5
    t1 = n["plain_prover_dev_below_L0300"]["triv_tier1"]
    assert t1["records_below_L0300"] == n["dev_set"]["n_below_L0300"]
    assert n["proof_rows"]["sha256_matches_info"] and n["step_rows"]["sha256_matches_info"]
    assert all(v is not None for v in n["quotes"].values())


def test_no_law_text_no_target_id_no_unfilled_stamp():
    text = _doc()
    assert "@@STAMP@@" not in text
    assert not re.search(r"\bE\d{4,5}\b", text), "an order-five law id is named in the document"
    # a product of the lab's law format: variable or ')' , '*' with a space on both sides or on neither, variable or '('
    # (an italic closer such as "entropy* (sum" has a space on one side only and is not a term)
    assert not re.search(r"[xyzwuv)] \* [(xyzwuv]|[xyzwuv)]\*[(xyzwuv]", text), "a magma term is written in the document"
    assert not re.search(r"\bH\d{4}\b", text), "a frozen-list entry id is named in the document"


def test_required_sections_and_arms():
    text = _doc()
    heads = [l for l in text.splitlines() if l.startswith("## ")]
    for k in ("## 1. ", "## 2. ", "## 3. ", "## 4. ", "## 5. ", "## 6. "):
        assert any(h.startswith(k) for h in heads), k
    for arm in ("**L1**", "**L0**", "**Srand**", "**Ssat**", "**Sret**", "**Slib**", "**P1**", "**P10**"):
        assert arm in text, arm
    for word in ("NOT MEASURED", "LoRA-made", "budget second", "FirstVerified", "Disc_B", "l_step", "l_law", "V_close"):
        assert word in text, word
