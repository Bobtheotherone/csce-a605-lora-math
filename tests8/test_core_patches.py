"""tests agent (takeover 2026-11-16): the proposed patches of committed core files, demonstrated on patched COPIES in
runs8/agents/tests/patches/ (tptp_patched.py, lean_cert_patched.py, chain_patched.py; diffs *.diff next to them).
The committed p8/tptp.py, p8/lean_cert.py and p8/chain.py are not changed (read-only).  With all three copies in
place of the originals, runs8/agents/tests/patches/run_core_with_patches.py runs the committed-file tests: every
strict xfail below turns into XPASS and one expectation changes (see run_core_with_patches.txt).  Each defect has a strict xfail test against the committed file in test_core_tptp.py,
test_core_chain.py or test_core_lean_cert.py; here the same scenario passes on the patched copy, and the patched copy
gives the same results as the committed file on real stored proofs (no regression).
  B1  proved_goal returns None when two offered goals are the same equation (orientation or duplicate)
  B3  multi_problem(law, cuts, [], with_collapse=False) writes the conjecture '()' (not TPTP)
  B4  lean_cert.certificate(law, []) raises IndexError instead of CertError
  B5  lean_cert.problem_header raises IndexError for a law with more than six variables
"""
import importlib.util
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law
from p8 import lean_cert as LC0
from p8 import tptp as T0

LAB = Path(__file__).resolve().parents[1]
PATCHES = LAB / "runs8" / "agents" / "tests" / "patches"
FIX = LAB / "runs8" / "agents" / "tests" / "fixtures" / "chain3.json"


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, PATCHES / file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


T1 = _load("tptp_patched", "tptp_patched.py")
LC1 = _load("lean_cert_patched", "lean_cert_patched.py")


def _fake(neg):
    return ("% SZS output start Proof for p\n"
            "fof(f1,axiom,(\n  ! [X0,X1] : X0 = X1),\n  file('p.p','law')).\n"
            "fof(f6,plain,(\n  ( ! [X0,X1] : (X0 = X1) )),\n  inference(cnf_transformation,[],[f1])).\n"
            f"fof(f7,plain,(\n  {neg}),\n  inference(cnf_transformation,[],[f5])).\n"
            "fof(f9,plain,(\n  $false),\n  inference(subsumption_resolution,[],[f7,f6])).\n"
            "% SZS output end Proof for p\n")


def test_b1_patched_proved_goal():
    a, b = parse_law("x*y = x"), parse_law("x = x*y")
    neg = _fake("m(sK0,sK1) != sK0")
    # the committed file had the defect (None) until the patch was applied on 2026-11-16; now it agrees with the copy
    assert T0.proved_goal(neg, [a, b]) == 0 and T0.proved_goal(neg, [a, a]) == 0
    assert T1.proved_goal(neg, [a, b]) == 0 and T1.proved_goal(neg, [b, a]) == 0
    assert T1.proved_goal(neg, [a, a]) == 0
    c = parse_law("x*y = y*x")
    assert T1.proved_goal(neg, [c, b]) == 1                                  # a different equation does not fit
    assert T1.proved_goal(neg, [c]) is None                                  # nothing fits: still None
    assert T1.proved_goal(_fake("sK0 != sK1"), [a, c]) == -1


def test_b1_patched_proved_goal_is_sound_on_random_goal_lists():
    """soundness of the B1 patch: whatever index the patched proved_goal returns names an equation that IS the refuted
    one (up to renaming and side swap); it returns None only when no goal fits; when exactly one goal fits, it agrees
    with the committed function.  Random equations, random renamings and orientations, duplicates mixed in."""
    import random
    from protected.phase5.terms5 import canon, show_law

    def rterm(rng, ops, nv):
        if ops == 0:
            return rng.randrange(nv)
        k = rng.randrange(ops)
        return (rterm(rng, k, nv), rterm(rng, ops - 1 - k, nv))

    def key(e):
        return min(show_law(canon(e[0], e[1])), show_law(canon(e[1], e[0])))

    def renamed(rng, e):
        vs = sorted({v for v in _vars(e[0]) | _vars(e[1])})
        perm = dict(zip(vs, rng.sample(range(10), len(vs))))
        ren = lambda t: perm[t] if isinstance(t, int) else (ren(t[0]), ren(t[1]))
        a, b = ren(e[0]), ren(e[1])
        return canon(*((a, b) if rng.random() < 0.5 else (b, a)))

    rng = random.Random(7)
    n_fit = n_none = 0
    for _ in range(400):
        nv = rng.randint(1, 3)
        e = canon(rterm(rng, rng.randint(0, 3), nv), rterm(rng, rng.randint(0, 3), nv))
        if e[0] == e[1]:
            continue
        names = {v: f"sK{v}" for v in range(10)}
        neg = _fake(f"{T0.t2tptp(e[0], names)} != {T0.t2tptp(e[1], names)}")
        others = [canon(rterm(rng, rng.randint(0, 3), 3), rterm(rng, rng.randint(0, 3), 3)) for _ in range(rng.randint(0, 4))]
        others = [o for o in others if o[0] != o[1] and key(o) != key(e)]
        goals = others + [renamed(rng, e) for _ in range(rng.randint(0, 3))]
        rng.shuffle(goals)
        g = T1.proved_goal(neg, goals)
        fitting = [i for i, x in enumerate(goals) if key(x) == key(e)]
        collapse = isinstance(e[0], int) and isinstance(e[1], int)
        if collapse:
            assert g == -1
        elif fitting:
            assert g in fitting
            n_fit += 1
            if len(fitting) == 1:
                assert T0.proved_goal(neg, goals) == g
        else:
            assert g is None
            n_none += 1
    assert n_fit > 100 and n_none > 20


def _vars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def test_b1_patched_agrees_with_the_committed_file_on_real_proofs():
    if not FIX.exists():
        pytest.skip("fixture missing")
    n = 0
    for ch in json.loads(FIX.read_text())["chains"]:
        per_link = [[parse_law(ch["w1"])], [parse_law(ch["w2"])], []]          # link k proves w1, w2, then x = y
        for k, link in enumerate(ch["links"]):
            if link.get("status") != "Theorem":
                continue
            r0, r1 = T0.proved_goal(link["proof"], per_link[k]), T1.proved_goal(link["proof"], per_link[k])
            assert r1 == r0 == (0 if k < 2 else -1)
            n += 1
    assert n > 0


def test_b1_patched_chain_legs_keeps_the_lemma(monkeypatch, tmp_path):
    """chain_patched.py (dedup modulo side swap inside legs) keeps a lemma proposed in both orientations even with the
    COMMITTED proved_goal; the committed chain.legs loses it."""
    from p8 import chain as CH0
    CH1 = _load("chain_patched", "chain_patched.py")
    d, d_swapped = parse_law("x*y = x"), parse_law("x = x*y")
    calls = []

    def fake_prove_many(problems, out_path, timeout, strategies=("D10", "LRS"), workers=6, log=print):
        calls.append(len(problems))
        return {i: {"status": "Theorem", "secs": 0.25, "strategy": "D10", "proof": _fake("m(sK0,sK1) != sK0")}
                for i in problems}
    monkeypatch.setattr(T0, "prove_many", fake_prove_many)
    law = "x = (y*x)*x"
    s0 = {"L": CH0.new_state(law)}
    CH0.legs(s0, {"L": [d, d_swapped]}, 1.0, tmp_path / "a", "t", workers=1)
    s1 = {"L": CH1.new_state(law)}
    CH1.legs(s1, {"L": [d, d_swapped]}, 1.0, tmp_path / "b", "t", workers=1)
    # the committed chain.legs threw the proof away (0 cuts) until the patch was applied on 2026-11-16
    assert len(s0["L"]["cuts"]) == 1 and s0["L"]["proofs"][0][0] == d
    assert len(s1["L"]["cuts"]) == 1 and s1["L"]["proofs"][0][0] == d


def test_b3_patched_multi_problem():
    law = parse_law("x = (y*x)*x")
    with pytest.raises(ValueError):                                       # the committed file, patched 2026-11-16
        T0.multi_problem(law, [], [], with_collapse=False)
    with pytest.raises(ValueError):
        T1.multi_problem(law, [], [], with_collapse=False)
    g = [parse_law("x*y = y*x")]
    assert T1.multi_problem(law, g, g) == T0.multi_problem(law, g, g)
    assert T1.multi_problem(law, [], g, with_collapse=False) == T0.multi_problem(law, [], g, with_collapse=False)


def test_b4_b5_patched_lean_cert():
    law = parse_law("x = y*(((y*x)*(y*x))*(z*z))")
    with pytest.raises(LC0.CertError):
        LC0.certificate(law, [])                                              # IndexError before the 2026-11-16 patch
    with pytest.raises(LC1.CertError):
        LC1.certificate(law, [])
    big = parse_law("x = y*(z*(w*(u*(v*a))))")                                 # seven variables
    with pytest.raises(LC0.CertError):
        LC0.problem_header(big)                                               # IndexError before the 2026-11-16 patch
    with pytest.raises(LC1.CertError):
        LC1.problem_header(big)
    six = parse_law("x = y*(z*(w*(u*v)))")
    assert LC1.problem_header(six) == LC0.problem_header(six)


def test_patched_lean_cert_text_is_unchanged_on_real_chains():
    if not FIX.exists():
        pytest.skip("fixture missing")
    n = 0
    for ch in json.loads(FIX.read_text())["chains"]:
        if not all(l["status"] == "Theorem" for l in ch["links"]):
            continue
        chain = [(parse_law(ch["w1"]), ch["links"][0]["proof"]), (parse_law(ch["w2"]), ch["links"][1]["proof"]),
                 (None, ch["links"][2]["proof"])]
        law = parse_law(ch["law"])
        assert LC1.full_file(law, chain) == LC0.full_file(law, chain)
        n += 1
    assert n > 0
