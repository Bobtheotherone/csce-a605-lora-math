"""PROTECTED (phase 2) tests: freeze manifest 2, independent label re-verification, T6.4, split discipline, access
guards, property sanity, acceptance-ladder fix (pending -> confirm -> promote), src hygiene."""
from __future__ import annotations

import hashlib
import json
import random
import re
from pathlib import Path

import numpy as np
import pytest

from protected import data2, ladder2
from protected.families2 import TRANSFER2, build_families2

HERE = Path(__file__).parent
LAB = HERE.parent


def test_manifest2():
    man = HERE / "MANIFEST2.sha256"
    if not man.exists():
        pytest.skip("phase 2 not frozen yet")
    for line in man.read_text().splitlines():
        h, name = line.split("  ", 1)
        assert hashlib.sha256((LAB / name).read_bytes()).hexdigest() == h, f"protected phase-2 file changed: {name}"


@pytest.fixture(scope="module")
def tasks2():
    return data2._all2()


def _brute_valid(fam, task, H):
    props = {p.key: p.fn for p in fam.props}
    ax = fam.axioms[task["axiom"]][1] if task["axiom"] else (lambda s: True)

    def lit(s, l):
        return bool(props[l[0]](s)) == bool(l[1])
    th = [s for s in fam.structures if ax(s)]
    PH = [s for s in th if all(lit(s, l) for l in task["P"]) and lit(s, H)]
    return all(lit(s, task["Q"]) for s in PH) and len(PH) > 0 and any(lit(s, H) and not lit(s, task["Q"]) for s in th)


def test_labels_bruteforce2(tasks2):
    fams = build_families2()
    rng = random.Random(2026)
    for t in rng.sample(tasks2, 90):
        fam = fams[t["family"]]
        assert [j for j, H in enumerate(t["candidates"]) if _brute_valid(fam, t, H)] == t["valid"], t["id"]


def test_T64_phase2(tasks2):
    for t in tasks2[::5]:
        for j in t["valid"]:
            k, s = t["candidates"][j]
            assert t["cm_profile"][k] != s


def test_splits2(tasks2):
    pools = {}
    for t in tasks2:
        pools.setdefault(t["cluster"], set()).add(t["pool"])
        assert (t["family"] in TRANSFER2) == t["pool"].startswith("t-")
    assert all(len(v) == 1 for v in pools.values())
    s = data2.load_repair2("search")
    assert {t["fold"] for t in s} == {"A", "B"}
    assert len(data2.load_repair2("search", "A")) + len(data2.load_repair2("search", "B")) == len(s)
    assert not any(t["family"] in TRANSFER2 for t in s)


def test_guards2():
    for p in ["select", "sealed", "fresh", "t-select", "t-sealed", "t-fresh"]:
        with pytest.raises(PermissionError):
            data2.load_repair2(p)
    with pytest.raises(PermissionError):
        data2._gated_load2("select", object())
    with pytest.raises(PermissionError):
        data2.fresh_use2("fresh", 0, "x", "x", object())


def test_property_sanity2():
    for name, f in build_families2().items():
        T = f.truth_table()
        for i in range(T.shape[1]):
            assert 0 < T[:, i].sum() < len(T), f"{name}.{f.props[i].key} is constant"
            for j in range(i + 1, T.shape[1]):
                assert not np.array_equal(T[:, i], T[:, j]), f"{name}: {f.props[i].key} == {f.props[j].key}"
                assert not np.array_equal(T[:, i], ~T[:, j]), f"{name}: {f.props[i].key} == NOT {f.props[j].key}"
        for ax in f.axioms:
            assert any(np.array_equal(T[:, i], f.axiom_mask(ax)) for i in range(T.shape[1])), f"{name}: axiom {ax}"


def test_ladder_fix(tmp_path):
    a, b = {"id": "A", "type": "t64_random"}, {"id": "B", "type": "count"}
    (tmp_path / "incumbent_R2.json").write_text(json.dumps(a))
    ladder2.set_pending(tmp_path, "R2", b, "now")
    assert ladder2.incumbent(tmp_path, "R2") == a                 # select PASS does not promote
    assert ladder2.pending_matches(tmp_path, "R2", b) and not ladder2.pending_matches(tmp_path, "R2", a)
    ladder2.promote(tmp_path, "R2", b)
    assert ladder2.incumbent(tmp_path, "R2") == b and not (tmp_path / "pending_R2.json").exists()


def test_src_hygiene2():
    bad = re.compile(r"_GATE2_TOKEN|_gated_load2|fresh_use2|_all2|make_sealed2|ladder2")
    for p in (LAB / "src").rglob("*.py"):
        m = bad.search(p.read_text(encoding="utf-8"))
        assert m is None, f"{p.name} references phase-2 gated machinery: {m.group(0)}"
