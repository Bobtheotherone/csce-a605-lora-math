"""Tests of p8.grindlinks (lemma chains checked by Lean with one automation call per link).  Toy laws only."""
import os

import pytest

from protected.phase5.terms5 import parse_law
from p8 import grindlinks as G
from p8.lean_cert import Clause


def test_chain_of_densities():
    ws = [parse_law(t) for t in ["x*x = x", "x*y = x", "x = y*x", "x*y = y*x", "x = (x*x)*x", "x = y"]]
    assert G.chain_of(ws, "dense") == ws
    assert G.chain_of(ws, "half") == [ws[1], ws[3], G.XY]
    assert G.chain_of(ws, "third") == [ws[2], G.XY]
    assert G.chain_of(ws, "only") == [G.XY]
    assert G.chain_of([], "dense") == [G.XY]              # x = y is always the last link


def test_find_step_instance_and_superposition():
    law = parse_law("x = y*y")
    ax = Clause("ax0", law[0], law[1], True)
    ex = G.find_step([ax], G.XY)                           # x = z*z and y = z*z give x = y
    assert ex is not None and len(ex) == 2
    # an instance of a known statement is found with one parent
    ex = G.find_step([ax], parse_law("x*x = y*y")) or []
    assert len(ex) in (1, 2)
    # nothing within one step: x = y from idempotence alone
    idem = parse_law("x = x*x")
    assert G.find_step([Clause("ax0", idem[0], idem[1], True)], G.XY) is None


def test_emit_shapes():
    law = parse_law("x = y*y")
    for style in ("split", "single"):
        text, links = G.emit(law, [G.XY], "step", style=style)
        assert text.startswith("namespace Problem")
        assert "theorem solution : Problem.TrivialGoal := by" in text
        assert text.rstrip().endswith("#print axioms solution")
        assert [ln["name"] for ln in links] == ["fin"] and links[0]["how"] == "step"
        assert "sorry" not in text and "import" not in text
    with pytest.raises(ValueError):
        G.emit(law, [parse_law("x*x = x")], "step")


def test_failed_links_attribution():
    links = [{"name": "lem1", "line": 10, "how": "step"}, {"name": "fin", "line": 14, "how": "auto"}]
    assert G.failed_links(links, [16], 30) == ["fin"]
    assert G.failed_links(links, [10, 12], 30) == ["lem1"]
    assert G.failed_links(links, [], 30) == []


def _two_step_case(max_rows=60):
    """(law, lemmas ws, index i, search result) from a stored proof of a training law (runs8/data/proof_rows.json):
    ws[i+1] is NOT one inference from the law and ws[:i] (ws[i] skipped), but the two-step search derives it."""
    import json
    rows = json.loads((G.LAB / "runs8" / "data" / "proof_rows.json").read_text(encoding="utf-8"))
    for r in rows[:max_rows]:
        law = parse_law(r["law"])
        ws = [parse_law(w) for w in r["lemmas"] if w != "x = y"]
        known = [Clause("ax0", law[0], law[1], True)]
        for i, w in enumerate(ws):
            if i + 1 < len(ws) and G.find_step(known, ws[i + 1], 1.0) is None:
                r2 = G.find_step2(known, ws[i + 1], 4.0)
                if r2 is not None:
                    return law, ws, i, r2
            known.append(Clause(f"lem{i + 1}", w[0], w[1], True))
    return None


def test_consequences_are_canonical_and_new():
    law = parse_law("x = (y*x)*y")
    out = G.consequences([Clause("ax0", law[0], law[1], True)], limit=50)
    keys = [G.show_law(e) for e, _ in out]
    assert out and len(keys) == len(set(keys))
    assert all(e[0] != e[1] for e, _ in out)


def test_two_step_search_finds_a_skipped_lemma():
    case = _two_step_case()
    assert case is not None, "no skipped lemma recovered by the two-step search in the first 60 stored proofs"
    law, ws, i, (w, exw, ex) = case
    assert ex and exw and any(pc.name == "w1" for pc, _ in ex)


@pytest.mark.skipif(not os.path.exists(G.LEAN), reason="Lean toolchain not found")
def test_two_step_link_compiles(tmp_path):
    """the stored proof's chain with ws[i+1] moved before ws[i]: the link of ws[i+1] needs the two-step script
    (W, then the link), every other link is one inference.  Lean accepts the whole TrivialGoal file."""
    case = _two_step_case()
    assert case is not None
    law, ws, i, _ = case
    chain = ws[:i] + [ws[i + 1], ws[i]] + ws[i + 2:] + [G.XY]
    text, links = G.emit(law, chain, "step2")
    assert links[i]["how"] == "step2", [ln["how"] for ln in links]
    p = tmp_path / "two.lean"
    p.write_text(text, encoding="utf-8")
    r = G.compile_file(p, 60)
    assert r["ok"], r["out_head"]


@pytest.mark.skipif(not os.path.exists(G.LEAN), reason="Lean toolchain not found")
def test_compiles_and_rejects(tmp_path):
    law = parse_law("x = y*y")
    text, links = G.emit(law, [G.XY], "step")
    p = tmp_path / "ok.lean"
    p.write_text(text, encoding="utf-8")
    r = G.compile_file(p, 60)
    assert r["ok"], r
    assert "sorryAx" not in (r["axioms"] or [])
    # a false chain must not be accepted: idempotence does not give x = y
    text, links = G.emit(parse_law("x = x*x"), [G.XY], "step")
    p = tmp_path / "bad.lean"
    p.write_text(text, encoding="utf-8")
    r = G.compile_file(p, 60)
    assert not r["ok"]
    assert G.failed_links(links, r["err_lines"], text.count("\n") + 1) == ["fin"]
