"""Unit tests of p8.controls8 (enumeration and retrieval controls).  No prover, no GPU, non-target data only."""
import json
from itertools import islice

import pytest

from protected.phase5.terms5 import canon, dual, is_var, order, parse_law, show_law, size, variables
from p8 import common as K
from p8 import controls8 as C


def _terms(ops, nv):
    if ops == 0:
        return list(range(nv))
    return [(l, r) for a in range(ops) for l in _terms(a, nv) for r in _terms(ops - 1 - a, nv)]


def _brute(n, nv=4):
    """independent enumeration: every pair of terms over nv variable names, classes under renaming and side swap."""
    keys = set()
    for a in range(n + 1):
        for l in _terms(a, nv):
            for r in _terms(n - a, nv):
                if l == r or (is_var(l) and is_var(r)):
                    continue
                keys.add(min(show_law(canon(l, r)), show_law(canon(r, l))))
    return keys


def _cls(e):
    return min(show_law(canon(e[0], e[1])), show_law(canon(e[1], e[0])))


def test_level_one_is_the_five_equations():
    got = [show_law(e) for e in C.level_iter(1)]
    assert got == ["x*x = x", "x*x = y", "x*y = x", "x*y = y", "x*y = z"]


@pytest.mark.parametrize("n", [1, 2, 3])
def test_levels_complete_and_without_duplicates(n):
    got = [_cls(e) for e in C.level_iter(n)]
    assert len(got) == len(set(got)), "a class appears twice"
    assert set(got) == _brute(n), "the stream differs from the brute-force enumeration"
    assert C.level_size(n) == len(got)


def test_stream_properties():
    seen, last = set(), 0
    items = list(C.enum_stream(max_ops=4))
    assert [i for i, _ in items] == list(range(len(items)))
    assert len(items) == sum(C.level_size(n) for n in range(1, 5))
    for _, e in items:
        n = order(e[0]) + order(e[1])
        assert 1 <= n <= 4 and n >= last, "not in size order"
        last = n
        assert C.admissible(e) and e[0] != e[1]
        assert len(variables(e[0]) | variables(e[1])) <= 4
        assert e == C.orient(e) == canon(*e), "not the canonical representative"
        assert order(e[0]) >= order(e[1])
        k = C.eq_key(e)
        assert k not in seen
        seen.add(k)
    assert "x = y" not in seen and "x = x" not in seen
    for txt in ("x*y = y*x", "x*(y*z) = (x*y)*z", "(x*y)*y = y", "x*x = y*y", "(x*y)*z = w"):
        assert C.eq_key(parse_law(txt)) in seen, txt


def test_max_vars_is_respected():
    for _, e in C.enum_stream(max_ops=3, max_vars=2):
        assert len(variables(e[0]) | variables(e[1])) <= 2
    assert {_cls(e) for e in C.level_iter(2, 2)} == _brute(2, 2)


def test_stream_resumes_from_any_offset():
    full = list(C.enum_stream(max_ops=4))
    for off in (0, 1, 4, 5, 6, 37, 200, len(full) - 3, len(full), len(full) + 10):
        assert list(islice(C.enum_stream(max_ops=4, offset=off), 20)) == full[off:off + 20]


def test_enum_candidates_cursor_and_skips():
    src = C.EnumSource(max_ops=4)
    law = "x = (y*x)*x"
    st = {"cuts": [parse_law("x*x = x")]}
    a = src.candidates(law, 10, st)
    b = src.candidates(law, 10, st)
    assert len(a) == len(b) == 10 and st["ctl_enum_offset"] == 21          # 20 returned + 1 skipped cut
    keys = [C.eq_key(e) for e in a + b]
    assert len(set(keys)) == 20 and "x*x = x" not in keys
    fresh = [e for _, e in islice(C.enum_stream(max_ops=4), 21)]
    assert a + b == [e for e in fresh if show_law(e) != "x*x = x"]
    st2 = {"cuts": ["x*x = x"], "ctl_enum_offset": 11}                      # cuts as texts, resumed cursor
    assert src.candidates(law, 10, st2) == b
    assert src.candidates(law, 0, {}) == [] and len(src.candidates(law, 3, None)) == 3
    tiny = C.EnumSource(max_ops=1)
    st3 = {}
    assert len(tiny.candidates(law, 99, st3)) == 5 and tiny.candidates(law, 99, st3) == []
    assert all(show_law(e) != "(x*y)*y = x" for e in C.EnumSource(max_ops=2).candidates("x = (x*y)*y", 999, {}))


def test_orient_and_key():
    assert show_law(C.orient(parse_law("x = (y*x)*x"))) == "(x*y)*y = y"
    assert C.eq_key(parse_law("y*x = x*y")) == C.eq_key(parse_law("x*y = y*x"))
    assert C.eq_key(parse_law("a*b = a")) == C.eq_key(parse_law("x = x*y")) == "x*y = x"
    assert not C.admissible(parse_law("x = y")) and not C.admissible(parse_law("x*y = x*y"))


def test_collapses_and_skip_collapse():
    for txt, want in (("x*(y*z) = w", True), ("x*x = y", True), ("x = y*z", True), ("x*y = x", False),
                      ("x*y = x*z", False), ("x = (y*x)*z", False), ("x*x = y*y", False)):
        assert C.collapses(parse_law(txt)) is want, txt
    law = "x = (y*x)*x"
    plain = C.EnumSource(max_ops=3).candidates(law, 9999, {})
    lean = C.EnumSource(max_ops=3, skip_collapse=True).candidates(law, 9999, {})
    assert lean == [e for e in plain if not C.collapses(e)] and 0 < len(lean) < len(plain)


def test_features_invariant_and_jaccard():
    a, b = parse_law("x = (y*x)*(z*z)"), parse_law("a = (b*a)*(c*c)")
    assert C.features(a) == C.features(b) and C.jaccard(C.features(a), C.features(b)) == 1.0
    q = C.features(parse_law("x = (y*x)*z"))
    assert abs(C.jaccard(q, C.features(a)) - 0.25) < 1e-12
    assert C.jaccard(q, C.features(parse_law("x = x*(x*x)"))) == 0.0
    assert C.jaccard(q, C.features(a)) == C.jaccard(C.features(a), q)


def _index(tmp_path, rows, **kw):
    p = tmp_path / "rows.json"
    p.write_text(json.dumps(rows))
    kw.setdefault("split", "all")                    # the synthetic rows are not split by p8.steps8.is_dev
    kw.setdefault("with_laws", False)
    return C.RetrievalSource(rows_path=p, **kw)


ROWS = [
    {"law": "x = y*(x*z)", "lemmas": ["x*y = y*x", "x = y"]},                       # the dual of the query: same class
    {"law": "x = (z*x)*w", "lemmas": ["x*(y*z) = (x*y)*z"]},                        # the query renamed: same class
    {"law": "x = (y*x)*(z*z)", "lemmas": ["x*x = x", "(x*y)*y = y", "x = y", "x*y = x*y"]},
    {"law": "x = (x*y)*(y*(z*w))", "lemmas": ["x*y = x", "y = (x*y)*y"]},
]


def test_retrieval_order_and_class_exclusion(tmp_path):
    idx = _index(tmp_path, ROWS, use_dual=False)
    q = "x = (y*x)*z"
    assert K.key(parse_law(q)) == K.key(parse_law(ROWS[0]["law"])) == K.key(parse_law(ROWS[1]["law"]))
    nb = idx.neighbours_of(q)
    assert [idx.items[i][2] for _, i in nb] == [2, 3] and nb[0][0] > nb[1][0] > 0
    got = [show_law(e) for e in idx.candidates(q, 10, {})]
    assert got == ["(x*y)*y = y", "x*x = x", "x*y = x"]             # in both proofs first, then the nearer law's
    assert "x*y = y*x" not in got and "(x*y)*z = x*(y*z)" not in got   # same-class proofs are never used
    r = idx.ranked(q)
    assert r[0][2] == 2 and r[1][2] == 1 and r[0][1] > r[1][1] > r[2][1]
    both = _index(tmp_path, ROWS, use_dual=True)
    assert all(both.items[i][0] != K.key(parse_law(q)) for _, i in both.neighbours_of(q))
    got2 = [show_law(e) for e in both.candidates(q, 50, {})]
    assert "x*y = y*x" not in got2 and "(x*y)*z = x*(y*z)" not in got2 and "x = y" not in got2


def test_retrieval_uses_the_mirrored_law(tmp_path):
    idx = _index(tmp_path, ROWS[3:], use_dual=True)
    q = "x = ((y*z)*w)*(w*w)"                                       # close to the dual of the training law
    assert show_law(dual(parse_law(ROWS[3]["law"]))) == "x = ((y*z)*w)*(w*x)"
    nb = idx.neighbours_of(q)
    assert idx.items[nb[0][1]][3] is True and abs(nb[0][0] - 1 / 3) < 1e-9
    got = [show_law(e) for e in idx.candidates(q, 10, {})]
    assert got[0] == "x*y = y" and "x*(x*y) = x" in got            # the mirrored lemmas come first
    assert "x*y = x" in got and got.index("x*y = y") < got.index("x*y = x")


def test_retrieval_cursor(tmp_path):
    idx = _index(tmp_path, ROWS, use_dual=True)
    q = "x = (y*x)*z"
    full = idx.candidates(q, 100, {})
    st = {"cuts": [full[1]]}
    a = idx.candidates(q, 2, st)
    b = idx.candidates(q, 100, st)
    assert a + b == [e for e in full if e != full[1]]
    assert idx.candidates(q, 5, st) == []


@pytest.fixture(scope="module")
def real():
    return C.RetrievalSource()


def test_real_index_leave_one_out(real):
    assert len(real.rows) == 3141
    for r in real.rows[:3] + real.rows[1500:1502]:
        kq = K.key(parse_law(r["law"]))
        nb = real.neighbours_of(r["law"])
        assert nb and all(real.items[i][0] != kq for _, i in nb)
        assert all(nb[j][0] >= nb[j + 1][0] for j in range(len(nb) - 1))


def test_real_index_candidates(real):
    law = "x = ((((y*(y*z))*z)*x)*x)*z"                               # development law L0000 (non-target)
    st = {}
    a = real.candidates(law, 32, st)
    b = real.candidates(law, 32, st)
    assert len(a) == 32 and len(b) == 32
    keys = [C.eq_key(e) for e in a + b]
    assert len(set(keys)) == 64
    for e in a + b:
        assert C.admissible(e) and e == C.orient(e) and size(e[0]) + size(e[1]) <= 45
        assert parse_law(show_law(e)) == e
    assert C.candidates(law, 5, {}, arm="retrieval") == a[:5]
    assert C.candidates(law, 5, {}, arm="enum") == [e for _, e in islice(C.enum_stream(), 5)]
    assert C.candidates(law, 5, {}, arm="none") == []


def test_retrieval_train_split_and_instance_laws(tmp_path, monkeypatch):
    import p8.steps8 as S
    rows = [{"law": "x = ((y*y)*x)*x", "lemmas": ["x*x = x", "x = y"]},          # an instance of the query (y -> y*y)
            {"law": "x = (y*x)*(z*z)", "lemmas": ["x*(y*y) = x", "x = y"]},      # not an instance
            {"law": "x = (z*x)*x", "lemmas": ["x*y = x", "x = y"]}]              # the query's class: never used
    monkeypatch.setattr(S, "is_dev", lambda t: t == "x = (y*x)*(z*z)")
    q = "x = (y*x)*x"
    tr = _index(tmp_path, rows, split="train", with_laws=True)
    assert tr.indexed == [0, 2] and tr.spec()["n_indexed"] == 2                   # the held-out row is not indexed
    inst = [show_law(e) for e in tr.instance_laws(q)]
    assert inst == [show_law(C.orient(parse_law(rows[0]["law"])))]
    got = [show_law(e) for e in tr.candidates(q, 10, {})]
    assert got[0] == inst[0] and "x*(y*y) = x" not in got and "x*y = x" not in got
    al = _index(tmp_path, rows, split="all", with_laws=False)
    assert al.indexed == [0, 1, 2] and inst[0] not in [show_law(e) for e in al.candidates(q, 10, {})]
    assert "x*(y*y) = x" in [show_law(e) for e in al.candidates(q, 10, {})]


def test_control_texts_round_trip_through_chain_states(tmp_path):
    from p8 import chain as CH
    states = {"A": CH.new_state("x = (y*x)*x"), "B": CH.new_state("x = x*(y*x)")}
    t1 = C.control_texts("enum", states, ["A", "B"], 4)
    assert t1["A"] == t1["B"] and len(t1["A"]) == 4 and all(isinstance(x, str) for x in t1["A"])
    CH.dump_states(states, tmp_path / "s.json")
    back = CH.load_states(tmp_path / "s.json")
    assert back["A"]["ctl_enum_offset"] == states["A"]["ctl_enum_offset"]
    t2 = C.control_texts("enum", back, ["A"], 4)
    assert set(t2["A"]).isdisjoint(t1["A"])                                      # resumed cursor: the next slice
    assert C.control_texts("none", states, ["A"], 4) == {"A": []}
    lib = tmp_path / "lib.json"
    from p8 import cutlib8 as L
    lib.write_text(json.dumps({"lemmas": [{"eq": t, "key": L.key(parse_law(t))} for t in
                                          ("x*x = x", "x*y = x", "x*y = y", "x*y = z*w")]}))
    st = {"cuts": [parse_law("x*y = x")]}
    a = L.next_candidates("x = (y*x)*x", 2, st, path=lib)
    b = L.next_candidates("x = (y*x)*x", 2, st, path=lib)
    assert [show_law(e) for e in a + b] == ["x*x = x", "x*y = y", "x*y = z*w"] and st["ctl_lib_offset"] == 4


def test_pilot_laws_stay_below_L0300():
    laws = C.pilot_laws(30)
    assert len(laws) == 30 and max(int(i[1:]) for i in laws) < 300
    assert len(C.pilot_laws(40)) == 40 and max(int(i[1:]) for i in C.pilot_laws(40)) < 300
