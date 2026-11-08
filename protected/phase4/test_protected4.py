"""PROTECTED (phase 4) tests: engine soundness (semantic, on random magmas, and per class against the exact checker),
no derivations without rules beyond magma tautologies, determinism, diagonal completions, the exact Clopper-Pearson
bound (vs scipy), the (v4) off-switch, target pools (valid, filtered, eligible half, right pool, no sealed), data
guards, the reserved-half filter of certify4, gate4 budget and confirm4 single-use refusals, decide4 on synthetic
results, the sealed exporter's refusal, src/tools hygiene and the MANIFEST4 freeze.

    python -m pytest -q protected/phase4/test_protected4.py
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
from pathlib import Path

import numpy as np
import pytest

from protected.phase3 import laws3 as L
from protected.phase3 import pipeline3 as P3
from protected.phase3.run3 import checker as _checker
from protected.phase3.tasks3 import pool_keys
from protected.phase4 import engine4 as E
from protected.phase4 import pipeline4 as P4
from protected.phase4 import targets4 as T4
from protected.phase4 import utility4 as U4

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]


@pytest.fixture(scope="module")
def checker():
    return _checker()


def _rand_law(rng, lo, hi):
    while True:
        kind = rng.choice(["EQ", "IMP"])
        law = L.random_law(rng, kind, rng.randint(lo, hi))
        if law is not None:
            return law


# ------------------------------------------------------------------ engine
def test_engine_examples():
    P = L.parse_canonical
    assert E.derives([P("x = x*y -> y*z = z")], P("x = x*y -> (y*z)*w = z*w"))
    assert not E.derives([], P("x = x*y -> (y*z)*w = z*w"))
    assert E.derives([P("x*y = y*x")], P("(x*y)*z = z*(y*x)"))
    assert not E.derives([P("x*y = y*x")], P("x*(y*z) = (x*y)*z"))


def test_diag_order():
    for n, k in ((4, 1), (4, 2), (3, 3)):
        tups = list(E._diag(n, k))
        assert len(tups) == n ** k and len(set(tups)) == n ** k
        assert all(max(a) <= max(b) for a, b in zip(tups, tups[1:]))


def test_engine_sound_on_random_magmas():
    """for any magma M and rules R holding in M: E(R, t) => t holds in M (soundness is model-independent)."""
    rng = random.Random(7)
    nprng = np.random.default_rng(7)
    tables = [np.array(t).reshape(2, 2) for t in itertools.product(range(2), repeat=4)]
    tables += [nprng.integers(0, 3, size=(3, 3)) for _ in range(6)]
    n_der = 0
    for T in tables:
        TT = T[None]
        rules, tries = [], 0
        while len(rules) < 8 and tries < 4000:
            tries += 1
            law = _rand_law(rng, 1, 4)
            if bool(L.evaluate(law, TT)[0][0]):
                rules.append(law)
        for _ in range(20):
            t = _rand_law(rng, 2, 5)
            if E.derives(rules, t):
                assert bool(L.evaluate(t, TT)[0][0]), (T.tolist(), [L.show(r) for r in rules], L.show(t))
                n_der += not E.derives([], t)
    assert n_der > 0                                                    # the engine is actually exercised


def _rand_term(rng, depth):
    if depth == 0 or rng.random() < 0.5:
        return ("v", rng.randrange(4))
    return ("*", _rand_term(rng, depth - 1), _rand_term(rng, depth - 1))


def _sub(t, s):
    return s[t[1]] if t[0] == "v" else ("*", _sub(t[1], s), _sub(t[2], s))


def _swap_one(t, rng):
    """swap the arguments of one random product node (near-miss perturbation)."""
    nodes = []

    def walk(u, path):
        if u[0] == "*":
            nodes.append(path)
            walk(u[1], path + (1,))
            walk(u[2], path + (2,))
    walk(t, ())
    if not nodes:
        return t
    target = rng.choice(nodes)

    def rebuild(u, path):
        if path == target:
            return ("*", u[2], u[1])
        if u[0] != "*":
            return u
        return ("*", rebuild(u[1], path + (1,)), rebuild(u[2], path + (2,)))
    return rebuild(t, ())


def _instances_of(kb, rng, n):
    """substitution instances of KB rules (valid, derivable) and one-swap perturbations (mostly invalid)."""
    out = []
    while len(out) < n:
        r = rng.choice(kb)
        s = {i: _rand_term(rng, 1) for i in range(4)}
        sides = [tuple(_sub(x, s) for x in e) for e in r[1:]]
        if rng.random() < 0.5:
            i = rng.randrange(len(sides))
            sides[i] = (_swap_one(sides[i][0], rng), sides[i][1])
        law = L.canonical((r[0],) + tuple(sides))
        if law is not None:
            out.append(law)
    return out


def test_engine_sound_in_classes(checker):
    """E(KB_K, t) => t valid in K (exact checker), for random laws, KB-rule instances and near-miss perturbations;
    the KB laws are valid in K."""
    rng = random.Random(8)
    for c in T4.CLASSES4:
        kb = list(checker.kb(c)[0])
        assert kb and all(checker.valid(r, c)["valid"] for r in kb)
        n_der, n_inv = 0, 0
        for t in [_rand_law(rng, 2, 5) for _ in range(100)] + _instances_of(kb, rng, 150):
            ok = checker.valid(t, c)["valid"]
            n_inv += not ok
            if E.derives(kb, t):
                assert ok, (c, L.show(t))
                n_der += 1
        assert n_der > 0 and n_inv > 0, (c, n_der, n_inv)


def test_no_rules_only_tautologies(checker):
    rng = random.Random(9)
    for _ in range(300):
        t = _rand_law(rng, 1, 6)
        if E.derives([], t):
            assert not checker.nontrivial(t)["nontrivial"], L.show(t)


def test_engine_deterministic(checker):
    rng = random.Random(10)
    kb = list(checker.kb("LOOP")[0])
    laws = [_rand_law(rng, 3, 5) for _ in range(30)]
    assert [E.derives(kb, t) for t in laws] == [E.derives(kb, t) for t in laws]


# ------------------------------------------------------------------ (v4)
def test_cp_lower_vs_scipy():
    from scipy.stats import beta
    for x, n, a in ((1, 10, 0.05), (5, 48, 0.0025), (12, 300, 0.001), (40, 600, 0.0005), (300, 300, 0.05)):
        assert abs(U4.cp_lower(x, n, a) - beta.ppf(a, x, n - x + 1)) < 1e-6, (x, n, a)
    assert U4.cp_lower(0, 100, 0.05) == 0.0


def test_v4_offswitch_and_self(checker):
    kb = list(checker.kb("LOOP")[0])
    targets = T4.load_targets("LOOP", "T-search")[:40]
    base = U4.baseline(kb, targets, "test|LOOP")
    u = U4.lemma_utility(kb[0], kb, targets, base, 0.05, 10.0)          # a KB law explains nothing new
    assert u["explained"] == 0 and not u["useful"] and u["lcb"] == 0
    eq = [t for t, b in zip(targets, base) if not b and t.count("->") == 0]
    if eq:                                                               # an EQ target explains itself
        u = U4.lemma_utility(L.parse_canonical(eq[0]), kb, [eq[0]], [False], 0.05, 1.0)
        assert u["explained"] == 1


# ------------------------------------------------------------------ targets and guards
def _target_ok(checker, c, key):
    law = L.parse_canonical(key)
    v = checker.valid(law, c)
    return bool(v["valid"] and v["nonvacuous"] and not v["reduces_to"] and checker.nontrivial(law)["nontrivial"])


def test_targets_pools(checker):
    """booleans only in assertions: a failure must not print the content of a gated pool."""
    allt = T4._all_targets()
    pk = pool_keys()
    assert set(allt) == set(T4.CLASSES4)
    for c, pools in allt.items():
        assert set(pools) == set(T4.QUOTA[c]) and "T-sealed" not in pools
        seen = set()
        for p, keys in pools.items():
            sizes_ok = len(keys) <= T4.QUOTA[c][p] and len(set(keys)) == len(keys) and seen.isdisjoint(keys)
            assert sizes_ok, (c, p)
            seen |= set(keys)
            keys_ok = all(key not in pk and T4.half_of(key) == 0 and T4.pool_of4(key) == p
                          and L.show(L.parse_canonical(key)) == key for key in keys)
            assert keys_ok, (c, p)
            valid_ok = all(_target_ok(checker, c, key) for key in keys[:40])
            assert valid_ok, (c, p)


def test_guards4():
    for c in T4.CLASSES4:
        for p in ("T-select", "T1", "T2", "T-sealed"):
            with pytest.raises(PermissionError):
                T4.load_targets(c, p)
            with pytest.raises(PermissionError):
                T4._gated4(c, p, object())
        with pytest.raises(PermissionError):
            T4._gated4(c, "T-sealed", T4._TOKEN4)
    assert T4.FREE4.isdisjoint(T4.GATED4) and "T-sealed" not in T4.FREE4 | T4.GATED4
    sizes = {n: hi - lo for n, lo, hi in T4.POOLS4}
    assert sum(sizes.values()) == 200 and sizes["T-sealed"] == 30 and sizes["T-search"] == 80


def test_certify4_reserved_only(checker):
    rng = random.Random(11)
    work = [{"id": f"t{i}", "class": "LOOP", "cluster": f"LOOP|c{i % 3}"} for i in range(4)]
    texts = [L.show(_rand_law(rng, 2, 5)) for _ in range(40)] + ["x*y = x -> (z*y)*w = z*w", "garbage"]
    props = [{"task_id": f"t{i % 4}", "slot": i // 4, "kind": "obs", "text": s, "generator": "g"}
             for i, s in enumerate(texts)]
    hv = P3.harvest(props, work, k=16)
    cert = P4.certify4(hv, checker)
    assert all(T4.reserved(key) for (_, key) in cert)
    parsed = {p["key"] for p in hv if p["key"] and p["key"] not in pool_keys()}
    assert {key for (_, key) in cert} >= {k for k in parsed if T4.reserved(k)}
    assert all(r["unrequested_reserved_half"] for r in cert.values())


# ------------------------------------------------------------------ ladder and decisions
def test_gate4_budget_and_confirm4_single_use(tmp_path, monkeypatch):
    from protected.phase4 import confirm4, gate4
    monkeypatch.setattr(gate4, "LEDGER4", tmp_path)
    monkeypatch.setattr(confirm4, "LEDGER4", tmp_path)
    (tmp_path / "select_queries.jsonl").write_text("{}\n" * gate4.BUDGET)
    spec = tmp_path / "c.json"
    spec.write_text(json.dumps({"id": "c", "type": "none"}))
    assert gate4.main(["--candidate", str(spec), "--reason", "t"]) == 2
    (tmp_path / "incumbent_D4.json").write_text(json.dumps({"id": "inc", "type": "none"}))
    (tmp_path / "fresh_uses.jsonl").write_text(json.dumps({"set": 1}) + "\n")
    assert confirm4.main(["--set", "1", "--candidate", str(spec), "--purpose", "t"]) == 2
    assert confirm4.main(["--set", "2", "--candidate", str(spec), "--purpose", "t"]) == 2   # no pending PASS
    assert confirm4.main(["--set", "2", "--candidate", str(spec), "--purpose", "t", "--replicate"]) == 2  # not inc
    assert len((tmp_path / "fresh_uses.jsonl").read_text().splitlines()) == 1


def _synthetic(tmp_path, s, mode, full, yields, lcb, ucb):
    d = tmp_path / f"fresh_{s}"
    d.mkdir()
    ref = "candidate" if mode == "confirm" else "incumbent"
    systems = {ref: {"system": full, "yield": yields, "discoveries": [["LOOP", "x"]] * yields}}
    vs = {}
    for x in ("base", "stat", "rand", "brute"):
        systems[f"control:{x}"] = {"system": x, "yield": 0, "discoveries": []}
        vs[f"control:{x}"] = {"mean": 1.0, "q": {"0.0125": lcb, "0.9875": ucb}}
    (d / "result.json").write_text(json.dumps({"mode": mode, "systems": systems, "vs": vs}))


def test_decide4_rules(tmp_path, monkeypatch):
    import shutil

    from protected.phase4 import decide4
    monkeypatch.setattr(decide4, "LEDGER4", tmp_path)
    assert decide4.decide_d4()["verdict"] == "INCONCLUSIVE"
    _synthetic(tmp_path, 1, "confirm", "F", 2, 0.5, 3.0)
    assert decide4.decide_d4()["verdict"] == "INCONCLUSIVE"              # no replication yet
    assert decide4.decide_y4()["verdict"] == "INCONCLUSIVE"
    _synthetic(tmp_path, 2, "replicate", "G", 1, 0.5, 3.0)               # replication of a different system
    assert decide4.decide_d4()["verdict"] == "INCONCLUSIVE"
    shutil.rmtree(tmp_path / "fresh_2")
    _synthetic(tmp_path, 2, "replicate", "F", 1, 0.2, 2.0)
    assert decide4.decide_d4()["verdict"] == "SUPPORT"
    assert decide4.decide_y4()["verdict"] == "SUPPORT"
    shutil.rmtree(tmp_path / "fresh_2")
    _synthetic(tmp_path, 2, "replicate", "F", 0, -1.0, 2.0)
    assert decide4.decide_d4()["verdict"] == "INCONCLUSIVE"
    assert decide4.decide_y4()["verdict"] == "INCONCLUSIVE"
    for s in (1, 2):
        shutil.rmtree(tmp_path / f"fresh_{s}")
    _synthetic(tmp_path, 1, "confirm", "F", 0, -1.0, 0.0)
    assert decide4.decide_d4()["verdict"] == "FALSIFY"
    assert decide4.decide_y4()["verdict"] == "FALSIFY"


def test_make_sealed4_refuses(tmp_path):
    from protected.phase4 import make_sealed4
    assert make_sealed4.main(["--out", str(tmp_path / "s")]) == 2
    assert not (tmp_path / "s").exists()


def test_src_hygiene4():
    bad = ["_gated4", "_TOKEN4", "_all_targets", "make_sealed4", "targets4-", "_sealed("]
    for f in list((LAB / "src").glob("*.py")) + list((LAB / "tools").glob("*.py")):
        txt = f.read_text(encoding="utf-8", errors="replace")
        for b in bad:
            if f.name == "freeze4.py" and b == "targets4-":
                continue                                                 # the freeze hashes the built cache
            assert b not in txt, (f.name, b)


# ------------------------------------------------------------------ freeze
def test_manifest4():
    man = HERE / "MANIFEST4.sha256"
    assert man.exists(), "phase-4 layer not frozen"
    for line in man.read_text().splitlines():
        h, rel = line.split("  ", 1)
        data = (LAB / rel).read_bytes()
        if rel.endswith("PHASE4_PLAN.md"):
            data = data.split(b"## Progress")[0]
        assert hashlib.sha256(data).hexdigest() == h, rel
