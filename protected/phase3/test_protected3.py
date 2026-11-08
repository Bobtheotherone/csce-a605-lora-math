"""PROTECTED (phase 3) tests: enumerations vs OEIS, evaluator/checkers vs an independent brute force, canonical
forms, rule-engine soundness (never refutes a certified repair; derivation => semantic implication), utility
off-switch and batch=single, data guards (sealed never materialised; gated/fresh pools), ladder/budgets, decision
rules on synthetic ledgers, sealed exporter refusal, and the MANIFEST3 freeze.

    python -m pytest -q protected/phase3/test_protected3.py
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
from pathlib import Path

import numpy as np
import pytest

from protected.phase3 import algebra3 as A
from protected.phase3 import check3 as C3
from protected.phase3 import laws3 as L
from protected.phase3 import pipeline3 as P3
from protected.phase3 import rules3 as R3
from protected.phase3 import tasks3 as T3

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
OEIS = {"SG": [1, 5, 24, 188, 1915], "CSG": [1, 3, 12, 58, 325], "MON": [1, 2, 7, 35, 228],
        "BAND": [1, 3, 10, 46, 251], "QG": [1, 1, 5, 35, 1411], "LOOP": [1, 1, 1, 2, 6, 109],
        "QND": [1, 1, 3, 7, 22, 73]}


@pytest.fixture(scope="module")
def classes():
    return A.build_all()


@pytest.fixture(scope="module")
def checker(classes):
    return C3.Checker(classes, T3.corpus())


# ------------------------------------------------------------------ independent brute force (pure Python)
def _term(t, T, env):
    if t[0] == "v":
        return env[t[1]]
    return int(T[_term(t[1], T, env)][_term(t[2], T, env)])


def _holds_bf(law, T):
    n = len(T)
    k = max(L.nvars(law), 1)
    ok, sat = True, law[0] == "EQ"
    for env in itertools.product(range(n), repeat=k):
        if law[0] == "EQ":
            if _term(law[1][0], T, env) != _term(law[1][1], T, env):
                ok = False
        else:
            a = _term(law[1][0], T, env) == _term(law[1][1], T, env)
            sat |= a
            if a and _term(law[2][0], T, env) != _term(law[2][1], T, env):
                ok = False
    return ok, sat


def _rand_laws(n_laws, seed=0):
    rng = random.Random(seed)
    out = []
    while len(out) < n_laws:
        kind = rng.choice(["EQ", "IMP"])
        law = L.random_law(rng, kind, rng.randint(1, 6 if kind == "EQ" else 5))
        if law is not None:
            out.append(law)
    return out


# ------------------------------------------------------------------ enumerations
def test_counts_oeis(classes):
    for c, seq in OEIS.items():
        assert [len(classes[c][n]) for n in A.SIZES[c]] == seq, c
    for n in A.SIZES["AFF"]:
        assert len(classes["AFF"][n]) == n * n


def test_class_membership_and_canonicity(classes):
    for c, mem in C3.MEMBERSHIP.items():
        for n in A.SIZES[c]:
            T = classes[c][n]
            assert mem(T).all(), (c, n)
            if n <= 5 and len(T) <= 2000:
                assert len(A.iso_reps(T)) == len(T), (c, n)          # pairwise non-isomorphic
    for n in A.SIZES["AFF"]:
        xs = np.arange(n)
        for (nn, a, b), T in zip(classes["_aff_meta"][n], classes["AFF"][n]):
            assert nn == n and (T == (a * xs[:, None] + b * xs[None, :]) % n).all()


def test_pool_and_grammar_sizes():
    assert len(T3.pool()) == 987 and len(L.enumerate_eq(3)) == 401
    rc = L.raw_counts()
    assert rc["raw_eq"] == 2_039_168 and rc["raw_imp"] == 20_338_831_360


# ------------------------------------------------------------------ evaluator and checkers vs brute force
def test_evaluate_vs_bruteforce(classes):
    rng = np.random.default_rng(1)
    laws = _rand_laws(40, seed=1)
    for law in laws:
        for n in (2, 3, 4):
            T = rng.integers(0, n, size=(6, n, n))
            h, s = L.evaluate(law, T)
            for i in range(len(T)):
                assert (bool(h[i]), bool(s[i])) == _holds_bf(law, T[i].tolist()), (L.show(law), n)
        for c in ("LOOP", "QND"):
            for n in (3, 4, 5):
                T = classes[c][n][:8]
                h, s = L.evaluate(law, T)
                for i in range(len(T)):
                    assert (bool(h[i]), bool(s[i])) == _holds_bf(law, T[i].tolist())


def test_valid_vs_bruteforce(classes, checker):
    for law in _rand_laws(25, seed=2):
        for c in ("LOOP", "QND"):
            bf = all(_holds_bf(law, T.tolist())[0] for n in A.SIZES[c] if n <= 5 for T in classes[c][n])
            v = checker.valid(law, c)
            if v["valid"]:
                assert bf
            elif v["counterexample"]["n"] <= 5:
                assert not bf
                ce = v["counterexample"]
                env = ce["assignment"]
                assert not _holds_bf(law, ce["table"])[0]


def test_certificates_rechecked(checker):
    laws = [L.parse_canonical(s) for s in ["x*(y*z) = (x*y)*z", "(x*y)*(z*w) = (x*z)*(y*w)", "x*y = x -> y*z = z",
                                           "x*(x*y) = y", "(x*y)*x = x*(y*x)"]] + _rand_laws(15, seed=3)
    for law in laws:
        nt = checker.nontrivial(law)
        if nt["nontrivial"]:
            assert not _holds_bf(law, nt["countermodel"]["table"])[0]
        for c in ("LOOP", "AFF", "QND"):
            nv = checker.novel(law, c)
            if nv["novel"]:
                M = nv["countermodel"]["table"]
                assert not _holds_bf(law, M)[0]
                kb, _, _ = checker.kb(c)
                assert all(_holds_bf(k, M)[0] for k in kb)


def test_checker_examples(checker):
    s = lambda t: checker.certify(L.parse_canonical(t), c)["status"]      # noqa: E731
    c = "SG"
    assert s("x*(y*z) = (x*y)*z") == "not_novel"
    c = "LOOP"
    assert s("x*y = x -> (z*y)*w = z*w") == "certified"
    c = "QG"
    assert s("x*y = x -> (z*y)*w = z*w") == "invalid"
    c = "AFF"
    assert s("(x*y)*(z*w) = (x*z)*(y*w)") == "not_novel"


# ------------------------------------------------------------------ canonical forms
def test_canonical_invariance():
    rng = random.Random(4)
    for law in _rand_laws(200, seed=4):
        assert L.parse_canonical(L.show(law)) == law
        perm = list(range(4))
        rng.shuffle(perm)

        def ren(t):
            return ("v", perm[t[1]]) if t[0] == "v" else ("*", ren(t[1]), ren(t[2]))
        if law[0] == "EQ":
            alt = ("EQ", (ren(law[1][1]), ren(law[1][0])))
        else:
            alt = ("IMP", (ren(law[1][1]), ren(law[1][0])), (ren(law[2][1]), ren(law[2][0])))
        assert L.canonical(alt) == law
    assert L.parse_canonical("x*y = x*y") is None
    assert L.parse_canonical("x*y = y*x -> y*x = x*y") is None


# ------------------------------------------------------------------ rule engine
@pytest.fixture(scope="module")
def u_search():
    return T3.load_held3("U-search")


def _valid_laws(checker, c, tasks=()):
    """laws valid in c: frozen facts, corpus laws, the first 1500 3-operation implications, and pointwise
    implications H -> Q built from the tasks' menus (kept only if certified valid)."""
    cand = [f for _, f in checker.facts if f is not None] + [l for ls in T3.corpus().values() for l in ls]
    cand += L.enumerate_imp(3, 3)[:1500]
    for t in tasks:
        _, Q, menu, imp = R3._prep(t)
        for j, H in enumerate(menu):
            if imp[j] and H[0] == "EQ" and Q[0] == "EQ":
                r = L.canonical(("IMP", H[1], Q[1]))
                if r is not None:
                    cand.append(r)
    out = {}
    for law in cand:
        if L.show(law) not in out and checker.valid(law, c)["valid"]:
            out[L.show(law)] = law
    return list(out.values())


def test_rules_sound_and_never_hurt(checker, u_search):
    n_ref = 0
    for c in ("AFF", "LOOP", "QND"):
        tasks = [t for t in u_search if t["class"] == c][:120]
        rules = _valid_laws(checker, c, tasks[:60])
        assert rules and tasks
        for t in tasks:
            _, Q, menu, imp = R3._prep(t)
            for j, H in enumerate(menu):
                for r in rules:
                    if R3.derives(r, H, Q):
                        assert imp[j], (c, L.show(r), t["menu"][j], t["Q"])   # derivation => K |= H -> Q
                        n_ref += 1
            rb, rr, ref = R3.task_ranks(t, rules)                       # raises on an unsound refutation
            assert rr <= rb and not ref[list(t["valid"])].any()
    assert n_ref > 0                                                    # the engine is actually exercised


def test_utility_offswitch_and_batch(checker, u_search):
    tasks = [t for t in u_search if t["class"] == "AFF"][:80]
    u0 = R3.utility(tasks, {}, cost=5.0)
    assert u0["gain"] == 0 and u0["mlr_base"] == u0["mlr_rules"] and u0["net_value"] == -5.0 and u0["lcb"] == 0
    base = [R3.M.first_valid_rank(R3.p0_scores(t), t["valid"]) for t in tasks]
    assert np.isclose(u0["mlr_base"], np.mean(np.log(base)))
    rules = _valid_laws(checker, "AFF", tasks[:40])
    ua = R3.utility(tasks, {"AFF": rules})
    R3._DER.clear()
    R3._PREP.clear()
    ub = R3.utility(tasks, {"AFF": rules})
    assert ua == ub                                                     # caches never change a result
    halves = [R3.task_ranks(t, rules)[1] for t in tasks]
    assert np.isclose(ua["mlr_rules"], np.mean(np.log(halves)))
    assert ua["gain"] >= 0 and ua["lcb"] >= 0


def test_certify_batch_equals_single(classes, checker):
    laws = _rand_laws(20, seed=5) + [L.parse_canonical("x*y = x -> (z*y)*w = z*w")]
    fresh = C3.Checker(classes, T3.corpus())
    for law in laws:
        for c in ("LOOP", "AFF"):
            a, b = checker.certify(law, c), fresh.certify(law, c)
            assert json.dumps(a, sort_keys=True, default=str) == json.dumps(b, sort_keys=True, default=str)


def test_pipeline_unrequested_and_budget(checker):
    work = [{"id": "t1", "class": "LOOP", "cluster": "LOOP|a"}, {"id": "t2", "class": "LOOP", "cluster": "LOOP|b"}]
    props = [{"task_id": "t1", "slot": 0, "kind": "obs", "text": "x*y = y*x", "generator": "g"},           # pool law
             {"task_id": "t1", "slot": 1, "kind": "obs", "text": "x*y = x -> (z*y)*w = z*w", "generator": "g"},
             {"task_id": "t1", "slot": 2, "kind": "obs", "text": "garbage", "generator": "g"},
             {"task_id": "t2", "slot": 5, "kind": "obs", "text": "x*y = x -> (z*y)*w = z*w", "generator": "g"},
             {"task_id": "t2", "slot": 99, "kind": "obs", "text": "x*(y*z) = (x*y)*z", "generator": "g"}]
    hv = P3.harvest(props, work, k=16)
    assert len(hv) == 4 and hv[2]["key"] is None
    cert = P3.certify_all(hv, checker)
    assert ("LOOP", "x*y = y*x") not in cert
    rec = cert[("LOOP", L.show(L.parse_canonical("x*y = x -> (z*y)*w = z*w")))]
    assert rec["status"] == "certified" and rec["finders"] == ["t1", "t2"]
    boots = P3.yield_bootstrap({"s": {k: {**v, "useful": {"useful": v["status"] == "certified"}}
                                      for k, v in cert.items()}}, work, n_boot=200, fixed={"b": 3})
    assert boots["b"].min() == 3 and boots["s"].max() <= sum(1 for v in cert.values() if v["status"] == "certified")


# ------------------------------------------------------------------ data guards
def test_guards3():
    for p in ("W-select", "U-select", "W1", "U1", "W2", "U2", "sealed"):
        with pytest.raises(PermissionError):
            T3.load_held3(p)
        with pytest.raises(PermissionError):
            T3._gated3(p, object())
    with pytest.raises(PermissionError):
        T3._gated3("sealed", T3._TOKEN3)
    held = T3._all_tasks()["held"]
    assert not any(t["pool"] == "sealed" for t in held)
    for t in held:
        assert T3.pool_of3(t["cluster"]) == t["pool"] and t["cluster"].startswith(t["class"] + "|")
    assert set(T3.PUBLIC).isdisjoint({"valid", "n_certified_in_pool", "pool"})
    sizes = {n: hi - lo for n, lo, hi in T3.POOL_BUCKETS}
    assert sum(sizes.values()) == 200 and sizes["sealed"] == 30


def test_train_tasks_never_held_classes():
    assert {t["class"] for t in T3.load_train3()} <= set(A.TRAIN3)
    assert set(A.TRAIN3).isdisjoint(A.HOLD3)


def test_make_sealed3_refuses(tmp_path):
    from protected.phase3 import make_sealed3
    assert make_sealed3.main(["--out", str(tmp_path / "s")]) == 2
    assert not (tmp_path / "s").exists()


def test_src_hygiene3():
    bad = ["_gated3", "_TOKEN3", "_all_tasks", "make_sealed3", "include_sealed", "sealed3.json"]
    for f in list((LAB / "src").glob("*.py")) + list((LAB / "tools").glob("*.py")):
        txt = f.read_text(encoding="utf-8", errors="replace")
        for b in bad:
            assert b not in txt, (f.name, b)


# ------------------------------------------------------------------ ladder, budgets, decisions
def test_gate3_budget_and_confirm3_single_use(tmp_path, monkeypatch):
    from protected.phase3 import confirm3, gate3
    monkeypatch.setattr(gate3, "LEDGER3", tmp_path)
    monkeypatch.setattr(confirm3, "LEDGER3", tmp_path)
    (tmp_path / "select_queries.jsonl").write_text("{}\n" * gate3.BUDGET)
    spec = tmp_path / "c.json"
    spec.write_text(json.dumps({"id": "c", "type": "none"}))
    assert gate3.main(["--candidate", str(spec), "--reason", "t"]) == 2
    (tmp_path / "incumbent_D3.json").write_text(json.dumps({"id": "inc", "type": "none"}))
    (tmp_path / "fresh_uses.jsonl").write_text(json.dumps({"set": 1}) + "\n")
    assert confirm3.main(["--set", "1", "--candidate", str(spec), "--purpose", "t"]) == 2
    assert confirm3.main(["--set", "2", "--candidate", str(spec), "--purpose", "t"]) == 2   # no pending PASS
    assert confirm3.main(["--set", "2", "--candidate", str(spec), "--purpose", "t", "--replicate"]) == 2  # not inc
    assert len((tmp_path / "fresh_uses.jsonl").read_text().splitlines()) == 1


def _synthetic(tmp_path, s, mode, full, yields, lcb, ucb, model="M", gain=(0.1, 0.02, 0.2)):
    d = tmp_path / f"fresh_{s}"
    d.mkdir()
    ref = "candidate" if mode == "confirm" else "incumbent"
    systems = {ref: {"system": full, "yield": yields, "model": model,
                     "ruleset_utility": {"gain": gain[0], "lcb": gain[1], "ucb": gain[2]}}}
    vs = {}
    for x in ("rand", "base", "stat", "shuf", "tot", "act", "brute"):
        systems[f"control:{x}"] = {"system": x, "yield": 0, "model": model if x in ("base", "shuf", "tot", "act") else None}
        vs[f"control:{x}"] = {"mean": 1.0, "q": {"0.0071": lcb, "0.9929": ucb}}
    (d / "result.json").write_text(json.dumps({"mode": mode, "systems": systems, "vs": vs}))
    (d / f"certified_{full}.json").write_text(json.dumps({}))


def test_decide3_rules(tmp_path, monkeypatch):
    from protected.phase3 import decide3
    monkeypatch.setattr(decide3, "LEDGER3", tmp_path)
    assert decide3.decide_p1()["verdict"] == "INCONCLUSIVE"
    _synthetic(tmp_path, 1, "confirm", "F", 5, 0.5, 3.0)
    assert decide3.decide_p1()["verdict"] == "INCONCLUSIVE"              # no replication yet
    assert decide3.decide_p3()["verdict"] == "INCONCLUSIVE"
    _synthetic(tmp_path, 2, "replicate", "F", 4, 0.2, 2.0)
    assert decide3.decide_p1()["verdict"] == "SUPPORT"
    assert decide3.decide_p3()["verdict"] == "SUPPORT"
    assert decide3.decide_p2(budget_spent=True)["verdict"] == "FALSIFY"    # zero discoveries
    assert decide3.decide_p2(budget_spent=False)["verdict"] == "INCONCLUSIVE"
    import shutil
    for s in (1, 2):
        shutil.rmtree(tmp_path / f"fresh_{s}")
    _synthetic(tmp_path, 1, "confirm", "F", 0, -1.0, 0.0, gain=(0.0, 0.0, 0.01))
    assert decide3.decide_p1()["verdict"] == "FALSIFY"
    assert decide3.decide_p3()["verdict"] == "FALSIFY"


def test_lean_statements():
    from protected.phase3 import lean3
    law = L.parse_canonical("x*y = x -> (z*y)*w = z*w")
    for c in ("SG", "CSG", "MON", "BAND", "QG", "LOOP", "QND", "AFF"):
        s = lean3.statement("t", law, c)
        assert s.count("theorem t ") == 1 and ":= by" in s and "sorry" not in s


# ------------------------------------------------------------------ freeze
def test_manifest3():
    man = HERE / "MANIFEST3.sha256"
    assert man.exists(), "phase-3 layer not frozen"
    for line in man.read_text().splitlines():
        h, rel = line.split("  ", 1)
        data = (LAB / rel).read_bytes()
        if rel.endswith("PHASE3_PLAN.md"):
            data = data.split(b"## Progress")[0]
        assert hashlib.sha256(data).hexdigest() == h, rel
