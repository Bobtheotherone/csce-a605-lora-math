"""PROTECTED tests: freeze manifest, independent re-verification of labels, split discipline, FDE theorems
(paper T5.2), metric properties (paper T12.3, T12.4), access guards, src hygiene."""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import random
import re
from pathlib import Path

import numpy as np
import pytest

from protected import data, fde, metric
from protected.families import TRANSFER_FAMILIES, build_families

HERE = Path(__file__).parent
LAB = HERE.parent


# ------------------------------------------------------------------ freeze manifest
def test_manifest():
    man = HERE / "MANIFEST.sha256"
    if not man.exists():
        pytest.skip("not frozen yet")
    for line in man.read_text().splitlines():
        h, name = line.split("  ", 1)
        assert hashlib.sha256((LAB / name).read_bytes()).hexdigest() == h, f"protected file changed: {name}"


# ------------------------------------------------------------------ labels: independent brute-force re-verification
@pytest.fixture(scope="module")
def all_tasks():
    return data._repair_all()


def _brute_valid(fam, task, H):
    props = {p.key: p.fn for p in fam.props}
    ax = fam.axioms[task["axiom"]][1] if task["axiom"] else (lambda s: True)

    def lit(s, l):
        return bool(props[l[0]](s)) == bool(l[1])
    th = [s for s in fam.structures if ax(s)]
    PH = [s for s in th if all(lit(s, l) for l in task["P"]) and lit(s, H)]
    r1 = all(lit(s, task["Q"]) for s in PH)
    r2 = len(PH) > 0
    r3 = any(lit(s, H) and not lit(s, task["Q"]) for s in th)
    return r1 and r2 and r3


def test_labels_bruteforce(all_tasks):
    fams = build_families()
    rng = random.Random(123)
    for t in rng.sample(all_tasks, 120):
        fam = fams[t["family"]]
        got = [j for j, H in enumerate(t["candidates"]) if _brute_valid(fam, t, H)]
        assert got == t["valid"], t["id"]
        # a countermodel exists and is rendered from a structure that violates Q
        assert 1 <= len(t["valid"]) <= 4


def test_countermodel_pruning_T64(all_tasks):
    """paper T6.4: every certified repair is FALSE at the countermodel."""
    for t in all_tasks[::7]:
        for j in t["valid"]:
            k, s = t["candidates"][j]
            assert t["cm_profile"][k] != s


def test_splits(all_tasks):
    pools = {}
    for t in all_tasks:
        pools.setdefault(t["cluster"], set()).add(t["pool"])
        assert (t["family"] in TRANSFER_FAMILIES) == t["pool"].startswith("t-")
    assert all(len(v) == 1 for v in pools.values()), "a cluster straddles two pools"
    s = data.load_repair("search")
    assert {t["fold"] for t in s} == {"A", "B"}
    assert len(data.load_repair("search", "A")) + len(data.load_repair("search", "B")) == len(s)
    for t in all_tasks:
        for b in t.get("cf_disjoint", []):
            assert b in t.get("cf_partners", [])


def test_guards():
    for p in ["select", "sealed", "fresh", "t-select", "t-sealed", "t-fresh"]:
        with pytest.raises(PermissionError):
            data.load_repair(p)
    for p in ["select", "sealed", "fresh"]:
        with pytest.raises(PermissionError):
            data.load_fde(p)
    with pytest.raises(PermissionError):
        data._gated_load("repair", "select", object())
    with pytest.raises(PermissionError):
        data.fresh_use("repair", "fresh", 0, "x", "x", object())


def test_public_view_strips_labels(all_tasks):
    pv = data.public_view(all_tasks[0])
    for k in ["valid", "cf_partners", "cf_disjoint", "pool", "fold"]:
        assert k not in pv
    r = fde.label(dict(fde.stream()[0]))
    pv = data.public_view(r)
    for k in ["label", "classical_label", "explosion_probe", "ast", "pool"]:
        assert k not in pv


# ------------------------------------------------------------------ FDE semantics (paper T5.2)
def test_fde_T52():
    rng = random.Random(5)
    for _ in range(200):
        atoms = fde.ATOMS[:rng.randint(1, 4)]
        f = fde.rand_formula(rng, rng.randint(0, 3), atoms)
        used = sorted(fde.atoms_of(f))
        assert not fde.entails([], f, used)                                    # (ii) no theorems
        p = ["atom", "p"]
        q = ["atom", "z"]
        assert not fde.entails([p, ["not", p]], q, ["p", "z"])                  # (i) no explosion
        # (iv) classical restriction: on {T,F} valuations the semantics is Boolean
        for combo in itertools.product([0, 1], repeat=len(used)):
            v = {a: (b, 1 - b) for a, b in zip(used, combo)}
            val = fde.ev(f, v)
            assert val in [(1, 0), (0, 1)]

            def boolev(g):
                if g[0] == "atom":
                    return bool(v[g[1]][0])
                if g[0] == "not":
                    return not boolev(g[1])
                return (boolev(g[1]) and boolev(g[2])) if g[0] == "and" else (boolev(g[1]) or boolev(g[2]))
            assert bool(val[0]) == boolev(f)
        # (iii) monotone in the information order: v <= w componentwise  =>  ev(v) <= ev(w)
        v = {a: rng.choice(list(fde.VAL.values())) for a in used}
        w = {a: (v[a][0] | rng.randint(0, 1), v[a][1] | rng.randint(0, 1)) for a in used}
        x, y = fde.ev(f, v), fde.ev(f, w)
        assert x[0] <= y[0] and x[1] <= y[1]


def test_fde_vectorised_matches_scalar():
    rng = random.Random(9)
    for _ in range(150):
        r = fde.gen_entail(rng, rng.randint(1, 3), rng.randint(2, 4), explosion=rng.random() < 0.3)
        used = sorted(set().union(*(fde.atoms_of(p) for p in r["prem_ast"]), fde.atoms_of(r["concl_ast"])))
        for four in (True, False):
            assert fde.entails(r["prem_ast"], r["concl_ast"], used, four) == \
                fde.entails_scalar(r["prem_ast"], r["concl_ast"], used, four)
        lab = fde.label(dict(r))
        if r["explosion_probe"]:
            assert lab["label"] == "no"


# ------------------------------------------------------------------ metric (paper T12.3, T12.4)
def test_rank_pessimistic_ties():
    assert metric.first_valid_rank([0, 0, 0], [1]) == 3
    assert metric.first_valid_rank([1, 0, 0], [0]) == 1
    assert metric.first_valid_rank([1, 2, 0], [0, 2]) == 2
    assert metric.first_valid_rank([float("nan"), 0, 0], [0]) == 3


def test_T123_bound_random():
    rng = np.random.default_rng(0)
    for _ in range(2000):
        K = rng.integers(2, 25)
        s = rng.normal(size=K) * rng.uniform(0.1, 5)
        V = rng.choice(K, size=rng.integers(1, min(K, 5) + 1), replace=False)
        lq = metric.softmax_logq(s)
        r = metric.first_valid_rank(s, V)
        assert math.log(r) <= -lq[V].max() + 1e-9
        assert r <= 1 + (1 - np.exp(lq[V]).sum()) / np.exp(lq[V]).max() + 1e-9   # sharpened form (S-track)


def test_bootstrap():
    rng = np.random.default_rng(1)
    a = rng.normal(size=400)
    cl = [str(i // 4) for i in range(400)]
    bs = metric.cluster_paired_bootstrap(a, a, cl)
    assert bs["gain"] == 0 and bs["frac_pos"] == 0
    bs = metric.cluster_paired_bootstrap(a + 1, a, cl)
    assert abs(bs["gain"] - 1) < 1e-12 and bs["frac_pos"] == 1


def test_counterfactual_bound():
    rng = random.Random(2)
    top1, vs, pairs = {}, {}, []
    for i in range(300):
        a, b = f"a{i}", f"b{i}"
        vs[a], vs[b] = {(0, True)}, {(1, True)}
        top1[a] = rng.choice([(0, True), (1, True), (2, True)])
        top1[b] = rng.choice([(0, True), (1, True), (2, True)])
        pairs.append((a, b))
    assert metric.counterfactual(top1, vs, pairs)["T12.4_holds"]


# ------------------------------------------------------------------ src hygiene: src never touches gated data
def test_src_hygiene():
    bad = re.compile(r"_GATE_TOKEN|_gated_load|fresh_use|_repair_all|_fde_stream|make_sealed|"
                     r"[\"'](t-)?(select|sealed|fresh)[\"']")
    for p in (LAB / "src").rglob("*.py"):
        txt = p.read_text(encoding="utf-8")
        m = bad.search(txt)
        assert m is None, f"{p.name} references gated data: {m.group(0)}"
