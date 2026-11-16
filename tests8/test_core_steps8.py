"""Tests of p8.steps8: the frozen prompt p8step-v1, the train/dev split and the builder of training rows.

Data: runs8/data/proof_rows.json, step_rows.json, step_rows_dev.json, step_rows_info.json (non-target laws only).
p8.steps8.cmd_rows is NOT run (it would rewrite the stored rows)."""
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

import pytest

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import common as K
from p8 import steps8 as S

LAB = Path(__file__).resolve().parents[1]
DATA = LAB / "runs8" / "data"
_c = {}


def rows():
    if "rows" not in _c:
        _c["rows"] = json.loads((DATA / "proof_rows.json").read_text())
    return _c["rows"]


def stored(name):
    if name not in _c:
        _c[name] = json.loads((DATA / name).read_text())
    return _c[name]


# ------------------------------------------------------------------ prompt
def test_prompt_id_and_exact_text():
    assert S.PROMPT_ID == "p8step-v1"
    assert S.prompt("x = (y*x)*x", []) == (
        "A magma law that forces x = y. Equations derived from the law, in the order of a proof that ends with "
        "x = y.\nLaw: x = (y*x)*x\nDerived:")
    assert S.prompt("x = (y*x)*x", ["x*y = y*x"]) == (
        "A magma law that forces x = y. Equations derived from the law, in the order of a proof that ends with "
        "x = y.\nLaw: x = (y*x)*x\nDerived: x*y = y*x\nDerived:")


def test_prompt_keeps_the_last_three_known_lines():
    known = ["x*x = x", "x*y = y*x", "x*(y*z) = (x*y)*z", "x*y = x", "x*y = z"]
    p = S.prompt("x = (y*x)*x", known)
    assert p.splitlines()[2:] == ["Derived: x*(y*z) = (x*y)*z", "Derived: x*y = x", "Derived: x*y = z", "Derived:"]
    assert p.endswith("\nDerived:") and not p.endswith(" ")
    assert S.prompt("x = (y*x)*x", known[:3]).count("Derived: ") == 3
    assert S.prompt("x = (y*x)*x", list(known)) == p and known == ["x*x = x", "x*y = y*x", "x*(y*z) = (x*y)*z", "x*y = x", "x*y = z"]


def test_prompt_sha_is_frozen_in_this_test():
    """the head of the frozen prompt: a change of a single character changes every adapter's prompts."""
    assert hashlib.sha256(S.HEAD.encode()).hexdigest() == hashlib.sha256(
        ("A magma law that forces x = y. Equations derived from the law, in the order of a proof that ends with "
         "x = y.\n").encode()).hexdigest()
    assert S.HEAD.endswith("\n") and S.HEAD.count("\n") == 1


def test_eq_size():
    assert S.eq_size("x = y") == 2
    assert S.eq_size("x*y = x") == 4
    assert S.eq_size("x = (y*x)*x") == 6


def test_alphabet_covers_every_stored_target():
    bad = [r["target"] for name in ("step_rows.json", "step_rows_dev.json") for r in stored(name)
           if not set(r["target"]) <= S.ALPHABET]
    assert bad == []
    assert set("xyzwuv*()= ") <= S.ALPHABET


# ------------------------------------------------------------------ is_dev
def test_is_dev_is_a_function_of_the_duality_class():
    for r in rows()[::97]:
        law = parse_law(r["law"])
        d = S.is_dev(r["law"])
        assert isinstance(d, bool)
        assert S.is_dev(r["law"]) == d
        assert S.is_dev(show_law(dual(law))) == d                     # dual law
        assert S.is_dev(show_law(law).replace("x", "q")) == d         # renamed variable
        assert S.is_dev("  " + r["law"].replace("*", " * ") + " ") == d


def test_is_dev_matches_its_definition_and_the_stored_split():
    for r in rows()[::53]:
        want = int(hashlib.sha256(("p8dev|" + K.key(parse_law(r["law"]))).encode()).hexdigest(), 16) % 10 == 0
        assert S.is_dev(r["law"]) == want
    train_laws = {r["law"] for r in stored("step_rows.json")}
    dev_laws = {r["law"] for r in stored("step_rows_dev.json")}
    assert train_laws and dev_laws and not (train_laws & dev_laws)
    assert not any(S.is_dev(t) for t in train_laws)
    assert all(S.is_dev(t) for t in dev_laws)
    # no duality class on both sides
    assert not ({K.key(parse_law(t)) for t in train_laws} & {K.key(parse_law(t)) for t in dev_laws})


def test_is_dev_rate_is_about_one_in_ten():
    n = sum(S.is_dev(r["law"]) for r in rows())
    assert 0.07 * len(rows()) <= n <= 0.13 * len(rows()), (n, len(rows()))


def test_is_dev_does_not_depend_on_the_hash_seed():
    laws = [r["law"] for r in rows()[::400]]
    here = [S.is_dev(t) for t in laws]
    code = ("import json,sys\nfrom p8 import steps8 as S\n"
            "print(json.dumps([S.is_dev(t) for t in json.loads(sys.stdin.read())]))\n")
    for seed in ("1", "12345"):
        env = dict(os.environ, PYTHONHASHSEED=seed, PYTHONPATH=f"{LAB / 'compat'}{os.pathsep}{LAB}")
        r = subprocess.run([sys.executable, "-c", code], input=json.dumps(laws), capture_output=True, text=True,
                           env=env, cwd=str(LAB), timeout=100)
        assert r.returncode == 0, r.stderr[-400:]
        assert json.loads(r.stdout.strip().splitlines()[-1]) == here


# ------------------------------------------------------------------ build
def test_build_is_deterministic():
    part = rows()[:150]
    a, b = S.build(part, 0), S.build(part, 0)
    assert a == b and len(a) > 0
    assert S.build(part, 1) != a                                      # the seed matters
    assert json.dumps(S.build(list(part), 0)) == json.dumps(a)


def test_build_reproduces_the_stored_rows():
    info = json.loads((DATA / "step_rows_info.json").read_text())
    if K.sha_file(DATA / "proof_rows.json") != info["proof_rows_sha256"]:
        pytest.skip("proof_rows.json changed after step_rows.json was built")
    assert info["prompt"] == S.PROMPT_ID
    tr = [r for r in rows() if not S.is_dev(r["law"])]
    dv = [r for r in rows() if S.is_dev(r["law"])]
    assert (len(tr), len(dv)) == (info["train_laws"], info["dev_laws"])
    # integration 2026-11-16: the stored rows are build() followed by clean() (firewall classes and the development
    # pool removed at the level of every equation of a row); clean() only drops rows
    bad, pool = K.firewall_keys(), S.pool_keys()
    raw_tr, raw_dv = S.build(tr, 0), S.build(dv, 1)
    assert S.clean(raw_tr, bad, pool) == stored("step_rows.json")
    assert S.clean(raw_dv, bad, pool) == stored("step_rows_dev.json")
    assert len(raw_tr) - len(stored("step_rows.json")) == info["dropped_train_rows"]
    assert len(raw_dv) - len(stored("step_rows_dev.json")) == info["dropped_dev_rows"]
    assert (len(stored("step_rows.json")), len(stored("step_rows_dev.json"))) == (info["train_rows"], info["dev_rows"])
    assert K.sha_file(DATA / "step_rows.json") == info["step_rows_sha256"]


def test_build_rows_are_well_formed():
    part = rows()[:300]
    by_law = {r["law"]: r for r in part}
    out = S.build(part, 0)
    per = Counter(e["law"] for e in out)
    assert max(per.values()) <= 8
    assert len({(e["prompt"], e["target"]) for e in out}) == len(out)
    for e in out:
        assert set(e) == {"prompt", "target", "law"}
        r = by_law[e["law"]]
        lem = r["lemmas"]
        assert e["target"] in lem and e["target"] != "x = y"
        assert S.eq_size(e["target"]) <= 2.0 * S.eq_size(e["law"])
        lines = e["prompt"].splitlines()
        assert e["prompt"].startswith(S.HEAD) and lines[1] == "Law: " + e["law"] and lines[-1] == "Derived:"
        known = [ln[len("Derived: "):] for ln in lines[2:-1]]
        assert len(known) <= 3 and all(ln.startswith("Derived: ") for ln in lines[2:-1])
        # the known lines are earlier lemmas of the same proof, in proof order, all before the target
        pos = [lem.index(w) for w in known] + [lem.index(e["target"])]
        assert pos == sorted(pos) and len(set(pos)) == len(pos), e
        assert e["prompt"] == S.prompt(e["law"], known)


def test_build_parameters():
    part = rows()[:120]
    assert max(Counter(e["law"] for e in S.build(part, 0, per_law=2)).values()) <= 2
    small = S.build(part, 0, max_factor=1.0)
    assert all(S.eq_size(e["target"]) <= S.eq_size(e["law"]) for e in small)
    assert S.build([], 0) == []
    assert S.build([{"law": "x = (y*x)*x", "lemmas": ["x = y"]}], 0) == []     # nothing but the collapse: no row
    one = S.build([{"law": "x = (y*x)*x", "lemmas": ["x*x = x", "x = y"]}], 0)
    assert one == [{"prompt": S.prompt("x = (y*x)*x", []), "target": "x*x = x", "law": "x = (y*x)*x"}]


def test_build_does_not_modify_its_input():
    part = json.loads(json.dumps(rows()[:50]))
    snap = json.dumps(part)
    S.build(part, 0)
    assert json.dumps(part) == snap


# ------------------------------------------------------------------ firewall on the stored training material
def test_stored_training_material_has_no_firewall_key():
    bad = K.firewall_keys()
    laws = {r["law"] for r in rows()} | {r["law"] for r in stored("step_rows.json")} | {r["law"] for r in stored("step_rows_dev.json")}
    leaks = sum(1 for t in laws if K.key(parse_law(t)) in bad)
    assert leaks == 0                                                 # the count only: keys are never printed
    assert {r["law"] for r in stored("step_rows.json")} <= {r["law"] for r in rows()}
