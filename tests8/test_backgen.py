"""Tests of p8.backgen's syntactic operators and filters (no prover, no GPU, no target law)."""
from protected.phase5.terms5 import order, parse_law, show_law, variables

from p8 import backgen as B

A = parse_law("x = ((y*(x*x))*((x*z)*(y*w)))*y")          # a stored non-target trivial law (proof_rows.json)


def test_shape_ok():
    assert B.shape_ok(A)
    assert not B.shape_ok(parse_law("x = (y*z)*(w*u)"))                    # too few operations, x not in T
    assert not B.shape_ok(parse_law("x = ((y*y)*(y*z))*((z*w)*(y*y))"))    # x does not occur in T
    assert not B.shape_ok(parse_law("x*y = ((y*x)*x)*((x*y)*(y*x))"))      # not x = T


def test_gen_ops_generalise():
    for fn in (B.gen_split, B.gen_abs):
        out = fn(A)
        assert out
        for L, _ in out:
            assert B.instance_of(L, A)                                      # L |- A by one instantiation
            assert L != A
    assert all(order(L[1]) == order(A[1]) for L, _ in B.gen_split(A))
    assert all(order(L[1]) < order(A[1]) for L, _ in B.gen_abs(A))


def test_spec_ops_specialise():
    for fn in (B.inst_merge, B.inst_prod):
        out = fn(A)
        assert out
        for L, _ in out:
            assert B.instance_of(A, L)                                      # A |- L by one instantiation
    assert all(len(variables(L[1])) < len(variables(A[1])) for L, _ in B.inst_merge(A))


def test_rewrite_uses_lemma_both_ways():
    a = parse_law("x = (((y*y)*(x*z))*(y*(x*z)))*y")
    out = {show_law(L) for L, _ in B.rewrite(a, ["x*y = x", "x = y"])}
    assert "x = ((y*y)*(x*z))*(y*(x*z))" in out                            # top-level step by x*y -> x
    assert all(show_law(L) != show_law(a) for L, _ in B.rewrite(a, ["x*y = x"]))
    assert B.rewrite(a, ["x = y"]) == []                                    # the collapse itself is never used


def test_candidates_shape_and_direction():
    cs = B.candidates_of(A, ["x*y = x"])
    assert {op for op, _, _ in cs} >= {"gen_split", "gen_abs", "inst_merge"}
    for op, L, _ in cs:
        assert B.shape_ok(L)


def test_generate_respects_exclusions():
    ex = B.exclusion_keys()
    src, cands, counts = B.generate(n_sources=20, seed=3, ex=ex)
    assert cands
    from p8 import common as K
    from p8 import steps8 as S
    keys = [K.key(parse_law(c["L"])) for c in cands]
    assert len(keys) == len(set(keys))
    for k in keys:
        assert all(k not in s for s in ex.values())
    assert all(not S.is_dev(r["law"]) for r in src)
    assert all(B.cid(c["L"]) == c["id"] for c in cands)


def test_chain_lemmas_order():
    c = {"L": "x = (y*((x*z)*(w*u)))*w", "A": "x = ((y*(x*x))*((x*z)*(y*w)))*y"}
    lem = B.chain_lemmas(c, "", ["x*y = x", "x = y"])
    assert lem == [c["A"], "x*y = x", "x = y"]


P1_COLLAPSES = """% SZS output start Proof for p
fof(f1,axiom,(
  ! [X0,X1] : m(X0,X1) = X0),
  file('p.p','law')).
fof(f6,plain,(
  ( ! [X0,X1] : (m(X0,X1) = X0) )),
  inference(cnf_transformation,[],[f1])).
fof(f8,plain,(
  ( ! [X0] : (m(X0,X0) = X0) )),
  inference(superposition,[],[f6,f6])).
fof(f10,plain,(
  ( ! [X0,X1] : (X0 = X1) )),
  inference(superposition,[],[f8,f6])).
% SZS output end Proof for p
"""


def test_chain_lemmas_stop_at_the_first_collapse():
    """reviewer's test (2026-11-16): when the proof of L |- A already derives x = y, the chain ends there."""
    c = {"L": "x = (y*((x*z)*(w*u)))*w", "A": "x = ((y*(x*x))*((x*z)*(y*w)))*y"}
    lem = B.chain_lemmas(c, P1_COLLAPSES, ["x*y = x", "x = y"])
    assert lem == ["x*x = x", "x = y"]


def test_step_rows_drop_collapse_equivalent_targets():
    """reviewer's test (2026-11-16): rows come from p8.steps8_v2 (p8step-v1 prompt), x*y = z style targets dropped."""
    from p8 import steps8 as S
    ch = [{"law": "x = ((y*(x*x))*((x*z)*(y*w)))*y",
           "lemmas": ["x*x = x", "x*y = z", "(x*y)*x = x", "x*y = x", "x = y"]}]
    rows = B.step_rows(ch)
    assert rows and {e["target"] for e in rows} <= {"x*x = x", "(x*y)*x = x", "x*y = x"}
    for e in rows:
        assert e["prompt"] == S.prompt(e["law"], e["known"]) and e["prompt"].startswith(S.HEAD)
