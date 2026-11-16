"""Tests of p8.skeleton8: dominators against brute force, skeletons of small refutations, the row format."""
import random

from p8 import skeleton8 as SK
from p8 import steps8 as S8


def test_small_shapes():
    chain = {"a": [], "b": ["a"], "c": ["b"]}
    assert SK.dominators(chain, ["a"], "c") == ["a", "b", "c"]
    diamond = {"a": [], "b": ["a"], "c": ["a"], "d": ["b", "c"]}
    assert SK.dominators(diamond, ["a"], "d") == ["a", "d"]
    two_roots = {"a": [], "b": [], "c": ["a", "b"]}
    assert SK.dominators(two_roots, ["a", "b"], "c") == ["c"]
    assert SK.dominators(two_roots, ["a"], "c") == ["a", "c"]          # paths from b are not counted
    assert SK.dominators({"a": [], "b": []}, ["a"], "b") == []          # unreachable sink
    waist = {"a": [], "b": ["a"], "c": ["a"], "d": ["b", "c"], "e": ["d"], "f": ["d"], "g": ["e", "f", "d"]}
    assert SK.dominators(waist, ["a"], "g") == ["a", "d", "g"]
    assert SK.dominators({"a": [], "b": ["a", "a"]}, ["a"], "b") == ["a", "b"]   # a doubled parent


def test_against_brute_force():
    rng = random.Random(0)
    checked = 0
    for trial in range(600):
        n = rng.randint(2, 10)
        names = [f"n{i}" for i in range(n)]
        order = names[:]
        rng.shuffle(order)                                           # the dict order is not topological
        parents = {}
        for i, x in enumerate(names):
            k = rng.randint(0, min(i, 3))
            parents[x] = rng.sample(names[:i], k)
        parents = {x: parents[x] for x in order}
        inputs = [x for x in names if not parents[x]]
        roots = rng.sample(inputs, rng.randint(1, len(inputs)))
        sink = names[-1]
        fast = SK.dominators(parents, roots, sink)
        slow = SK.dominators_brute(parents, roots, sink)
        assert set(fast) == slow, (parents, roots, sink, fast, slow)
        assert len(fast) == len(set(fast))
        for a, b in zip(fast, fast[1:]):                             # the chain is ordered: a dominates b
            assert a in SK.dominators_brute(parents, roots, b)
        checked += bool(fast)
    assert checked > 200


PROOF = """% SZS output start Proof for p
fof(f1,axiom,(
  ! [X0,X1] : m(X0,X1) = X0),
  file('p.p','law')).
fof(f2,conjecture,(
  ! [X0,X1] : X0 = X1),
  file('p.p','goal')).
fof(f3,negated_conjecture,(
  ~ ! [X0,X1] : X0 = X1),
  inference(negated_conjecture,[status(cth)],[f2])).
fof(f5,plain,(
  sK0 != sK1),
  inference(skolemize,[status(esa)],[f3])).
fof(f6,plain,(
  ( ! [X0,X1] : (m(X0,X1) = X0) )),
  inference(cnf_transformation,[],[f1])).
fof(f8,plain,(
  ( ! [X0] : (m(X0,X0) = X0) )),
  inference(superposition,[],[f6,f6])).
fof(f9,plain,(
  ( ! [X0,X1] : (m(X1,X0) = m(X1,X1)) )),
  inference(superposition,[],[@P@])).
fof(f10,plain,(
  ( ! [X0,X1] : (X0 = X1) )),
  inference(superposition,[],[f8,f9])).
fof(f11,plain,(
  $false),
  inference(superposition,[],[f5,f10])).
% SZS output end Proof for p
"""


def test_skeleton_of_a_refutation():
    # f9 from f8 alone: every path from the law passes through f8 (x*x = x)
    an = SK.analyse(PROOF.replace("@P@", "f8,f8"), "x*y = x")
    assert an["dominators"] == ["x*x = x"]
    assert an["collapse_dom"] is True
    assert an["n_dom_allinputs"] == 0                                 # the negated conjecture bypasses every equation
    by = {w["eq"]: w for w in an["lemmas"]}
    assert by["x*x = x"]["dom"] and not by["x*y = x*x"]["dom"]
    assert by["x*x = x"]["depth"] == 2 and by["x*y = x*x"]["depth"] == 3
    assert by["x*x = x"]["desc"] == 3                                 # f9, f10, f11
    assert by["x = y"]["collapse"]
    # f9 from the law directly: f8 and f9 are parallel branches, only x = y dominates
    an = SK.analyse(PROOF.replace("@P@", "f6,f6"), "x*y = x")
    assert an["dominators"] == [] and an["collapse_dom"] is True
    assert SK.analyse("no proof here", "x*y = x") is None


def test_rows_format():
    rows = SK.skeleton_rows("x = (y*x)*(x*z)", ["x*x = x", "x*y = x"])
    assert [r["target"] for r in rows] == ["x*x = x", "x*y = x"]
    assert rows[0]["prompt"] == S8.prompt("x = (y*x)*(x*z)", [])
    assert rows[1]["prompt"] == S8.prompt("x = (y*x)*(x*z)", ["x*x = x"])
    assert rows[1]["prompt"].startswith(S8.HEAD) and rows[1]["prompt"].endswith("Derived:")
    big = "((x*y)*(z*w))*((x*y)*(z*w)) = ((x*y)*(z*w))*(((x*y)*(z*w))*((x*y)*(z*w)))"
    assert SK.skeleton_rows("x = x*x", [big]) == []                    # the size filter of steps8.build


def test_rows_drop_collapse_equivalent_dominators():
    """reviewer's test (2026-11-16): x = T with x not in T is equivalent to x = y, so it is no cut target."""
    law, doms = "x = (y*x)*(x*z)", ["x*x = x", "(x*x)*y = z", "x*y = x"]
    assert SK.collapse_equivalent("(x*x)*y = z") and SK.collapse_equivalent("x = y*z")
    assert not SK.collapse_equivalent("x*x = x") and not SK.collapse_equivalent("(x*y)*x = y")
    rows = SK.skeleton_rows(law, doms)
    assert [r["target"] for r in rows] == ["x*x = x", "x*y = x"]
    assert rows[1]["prompt"] == S8.prompt(law, ["x*x = x"]) and not any(r["ceq"] for r in rows)
    kept = SK.skeleton_rows(law, doms, drop_ceq=False)
    assert [r["target"] for r in kept] == doms and kept[1]["ceq"]
