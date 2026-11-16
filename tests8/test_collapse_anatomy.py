"""Tests of p8.cutlib8 (the static cut library).  No prover, no GPU, non-target data only.
  python -m pytest tests8/test_collapse_anatomy.py -q
"""
import json

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import cutlib8 as C
from p8 import tptp as T


def test_canon_swap_is_invariant_under_renaming_and_side_swap():
    assert C.key(parse_law("x*x = x")) == C.key(parse_law("y = y*y"))
    assert C.key(parse_law("(a*b)*a = b")) == C.key(parse_law("y = (x*y)*x"))
    assert C.key(parse_law("x*y = x")) != C.key(parse_law("x*y = y"))          # duality is NOT folded
    for t in ("x*x = x", "x*y = z*w", "x = (y*x)*(x*z)", "(x*y)*z = x*(y*z)"):
        e = C.canon_swap(parse_law(t))
        assert C.canon_swap(e) == e
        assert C.canon_swap((e[1], e[0])) == e


@pytest.mark.parametrize("text,name", [
    ("x*x = x", "idempotence"), ("x = x*x", "idempotence"),
    ("x*y = x", "left projection"), ("y = x*y", "right projection"),
    ("x*y = z*w", "constant"), ("x*y = y*z", "constant"), ("x*y = z*x", "constant"), ("x*x = y*z", "constant"),
    ("x*x = y*y", "constant squares"),
    ("x*y = x*z", "left-determined"), ("x*y = x*x", "left-determined"),
    ("x*y = z*y", "right-determined"), ("x*y = y*y", "right-determined"),
    ("x*y = y*x", "commutativity"),
    ("x*y = z", "x = T without x"), ("x = (y*y)*y", "x = T without x"),
    ("(x*x)*x = x", "x = T(x)"), ("(x*y)*x = y", "x = T(x, others)"),
    ("x*(y*z) = x*(z*y)", "S*a = S*b regular"), ("x*(y*z) = x*y", "S*a = S*b erasing"),
    ("(y*z)*x = y*x", "a*S = b*S erasing"), ("(x*y)*z = x*(y*z)", "T = T' regular"),
    ("x = y", "x = y"),
])
def test_shape(text, name):
    eq = parse_law(text)
    assert C.shape(eq) == name
    assert C.shape((eq[1], eq[0])) == name                                      # side swap does not change the class


def test_mirror_names_are_an_involution():
    for a, b in C.MIRROR_NAME.items():
        assert C.MIRROR_NAME[b] == a


def test_law_lemmas_skips_collapse_law_and_repeats():
    row = {"law": "x = (y*x)*x", "lemmas": ["(x*y)*y = y", "x*x = x", "y = y*y", "x = (y*x)*x", "x*y = z", "x = y"]}
    ll = C.law_lemmas(row)
    assert [w for _, w, _ in ll] == ["x*x = x", "x*y = z"]                       # the law (twice) and the repeat are dropped
    assert [i for _, _, i in ll] == [1, 4]


def test_build_counts_each_law_once_and_skips_held_out(monkeypatch):
    import p8.steps8 as S
    rows = [{"law": "x = (y*x)*x", "lemmas": ["x*x = x", "x = x*x", "x*y = y", "x = y"]},
            {"law": "x = (x*y)*x", "lemmas": ["x*x = x", "x*y = x", "x = y"]},
            {"law": "x = (x*x)*y", "lemmas": ["x*x = x", "x*y = z", "x = y"]},          # marked held-out below
            {"law": "x = x*(y*x)", "lemmas": ["x*y = x", "x = y"]}]
    monkeypatch.setattr(S, "is_dev", lambda t: t == "x = (x*x)*y")
    lib = C.build(rows, top=10)
    assert lib["train_laws"] == 3 and lib["held_out_laws_skipped"] == 1
    got = {e["eq"]: e["laws"] for e in lib["lemmas"]}
    assert got == {"x*x = x": 2, "x*y = x": 2, "x*y = y": 1}                    # x*y = z occurs only in the held-out law
    assert [e["laws"] for e in lib["lemmas"]] == sorted((e["laws"] for e in lib["lemmas"]), reverse=True)
    assert [e["rank"] for e in lib["lemmas"]] == [1, 2, 3]
    pen = {e["eq"]: e["penultimate"] for e in lib["lemmas"]}
    assert pen == {"x*x = x": 0, "x*y = x": 2, "x*y = y": 1}


def test_candidates_static_topk_and_skips_the_law(tmp_path):
    lib = {"lemmas": [{"eq": "x*y = z", "key": C.key(parse_law("x*y = z"))},
                      {"eq": "x*x = x", "key": C.key(parse_law("x*x = x"))},
                      {"eq": "x*y = x", "key": C.key(parse_law("x*y = x"))},
                      {"eq": "(x*y)*x = y", "key": C.key(parse_law("(x*y)*x = y"))}]}
    p = tmp_path / "lib.json"
    p.write_text(json.dumps(lib))
    a = C.candidates("x = (y*x)*(x*z)", 3, p)
    b = C.candidates("x = ((y*y)*x)*x", 3, p)
    assert a == b and [show_law(e) for e in a] == ["x*y = z", "x*x = x", "x*y = x"]
    assert [show_law(e) for e in C.candidates("x = x*x", 3, p)] == ["x*y = z", "x*y = x", "(x*y)*x = y"]
    assert [show_law(e) for e in C.candidates("x = (y*x)*x", 2, p, skip_collapse_like=True)] == ["x*x = x", "x*y = x"]
    assert len(C.candidates("x = (y*x)*x", 99, p)) == 4
    # the form p8.chain.legs feeds to the prover: one disjunct per candidate and x = y
    txt = T.multi_problem(parse_law("x = (y*x)*(x*z)"), [], a)
    assert txt.count(" | ") == 3 and "![X,Y]:(X=Y)" in txt


def test_stored_library_matches_a_rebuild_and_holds_no_held_out_material():
    if not C.LIB.exists() or not C.ROWS.exists():
        pytest.skip("cutlib.json or proof_rows.json is absent")
    from p8.steps8 import is_dev
    lib = json.loads(C.LIB.read_text())
    rows = json.loads(C.ROWS.read_text())
    assert lib["train_laws"] == sum(1 for r in rows if not is_dev(r["law"]))
    assert len(lib["lemmas"]) == 200
    assert [e["laws"] for e in lib["lemmas"]] == sorted((e["laws"] for e in lib["lemmas"]), reverse=True)
    assert all(not C.is_collapse(parse_law(e["eq"])) for e in lib["lemmas"])
    assert len({e["key"] for e in lib["lemmas"]}) == 200
    re = C.build(rows, 200)
    assert [(e["key"], e["laws"]) for e in re["lemmas"]] == [(e["key"], e["laws"]) for e in lib["lemmas"]]
    # counting by hand over the training rows only gives the stored count of the first entry
    k0 = lib["lemmas"][0]["key"]
    n = sum(1 for r in rows if not is_dev(r["law"]) and any(k == k0 for k, _, _ in C.law_lemmas(r)))
    assert n == lib["lemmas"][0]["laws"]
    cs = C.candidates("x = (y*x)*(x*z)", 30)
    assert len(cs) == 30 and len({show_law(c) for c in cs}) == 30
