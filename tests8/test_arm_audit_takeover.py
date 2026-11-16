"""arm-audit, takeover review (2026-11-16): checks added to the stopped builder's tests8/test_arm_audit*.py.

  B1 at the arm level: the original p8/arm8.py deduplicates proposals by their canonical text, which keeps both
     orientations of one equation; p8.tptp.proved_goal then calls a refutation of that equation ambiguous and
     p8.chain.legs throws the proof away.  p8/arm8b.py deduplicates modulo the side swap (FIX 7).
  FIX 10 / 11: --root and --id-below.
  A short real run (fake model, real prover legs, real Lean): one development law, proposals = the lemmas of its stored
     clean proof (runs8/agents/arm-audit/oracle/clean_230316.jsonl, written by the builder), plus the same lemma in
     both orientations.  About 10-20 s; set P8_NO_WSL=1 to skip it.
  The builder's stored certificate of L0148 recompiles with core Lean and the recorded sha256.
Outputs: runs8/agents/arm-audit/takeover_runs/<HHMMSS>/ and runs8/agents/arm-audit/takeover_results.json.
"""
import argparse
import json
import os
import subprocess
import time
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K
from p8 import tptp as T

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "arm-audit"
RUNS = OUT / "takeover_runs" / time.strftime("%H%M%S")
RESULTS = OUT / "takeover_results.json"


def record(key, value):
    d = json.loads(RESULTS.read_text()) if RESULTS.exists() else {}
    d[key] = value
    d["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(d, indent=1))


def _fake_proof(neg):
    """a minimal proof text in Vampire's TPTP format whose refutation core has one negated-conjecture unit `neg`"""
    return ("% SZS output start Proof for p\n"
            "fof(f1,axiom,(\n  ! [X0,X1] : X0 = X1),\n  file('p.p','law')).\n"
            "fof(f6,plain,(\n  ( ! [X0,X1] : (X0 = X1) )),\n  inference(cnf_transformation,[],[f1])).\n"
            f"fof(f7,plain,(\n  {neg}),\n  inference(cnf_transformation,[],[f5])).\n"
            "fof(f9,plain,(\n  $false),\n  inference(subsumption_resolution,[],[f7,f6])).\n"
            "% SZS output end Proof for p\n")


def _arm8_original_dedup(state, texts, max_size=45):
    """the deduplication loop of p8/arm8.py lines 93-105, verbatim in logic"""
    from protected.phase5.terms5 import size
    seen, cs = set(), []
    known = {show_law(c) for c in state["cuts"]} | {state["law"]}
    for tx in texts:
        e = CH.norm_eq(tx)
        if e is None:
            continue
        k = show_law(e)
        if k in seen or k in known or size(e[0]) + size(e[1]) > max_size:
            continue
        seen.add(k)
        cs.append(e)
    return cs


def test_b1_both_orientations_original_vs_audited():
    st = CH.new_state("x = ((y*x)*x)*z")
    texts = ["x = y*x", "y*x = x", "x*y = y", "x = y*x"]
    orig = _arm8_original_dedup(st, texts)
    audited = A.candidates(st, texts, 45)
    assert [show_law(e) for e in orig] == ["x = y*x", "x*y = y"]           # one equation, kept twice
    assert [show_law(e) for e in audited] == ["x = y*x"]
    proof = _fake_proof("sK0 != m(sK1,sK0)")                                # the prover refuted the negation of x = y*x
    # B1 was fixed in p8/tptp.py on 2026-11-16: proved_goal no longer returns None when both orientations fit (it did,
    # and the proved lemma was thrown away); both dedup rules now keep the proved lemma
    assert T.proved_goal(proof, orig) == 0
    assert T.proved_goal(proof, audited) == 0
    record("b1_dedup", {"original_candidates": [show_law(e) for e in orig], "audited_candidates": [show_law(e) for e in audited],
                        "proved_goal_original_after_fix": 0, "proved_goal_audited": 0})


def test_root_and_id_filter(monkeypatch, tmp_path_factory):
    calls = []

    def stub_legs(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
        assert Path(out_dir).resolve().is_relative_to((RUNS / "root").resolve())
        calls.append(sorted(cands))
    monkeypatch.setattr(A, "legs_multi_c", stub_legs)                        # the arms' leg engine since 2026-11-16
    root = RUNS / "root"
    argv = ["run", "--set", "dev", "--name", "S", "--symbolic", "rand", "--k", "4", "--rounds", "1",
            "--id-below", "300", "--limit", "3", "--root", str(root), "--workers", "1"]
    monkeypatch.setattr(K, "on_ac", lambda: False)
    assert A.main(argv) == 2                                                 # on battery: stops after the round
    rd = root / "S_dev_s0"
    assert A.rounds_done(CH.load_states(rd / "states.json")) == 1 and "finished" not in json.loads((rd / "prov.json").read_text())
    monkeypatch.setattr(K, "on_ac", lambda: True)
    code = A.main(argv)                                                      # resumed: nothing left to sample
    assert code == 0 and len(calls) == 1
    prov = json.loads((rd / "prov.json").read_text())
    assert prov["id_below"] == 300 and prov["n_laws"] == 3 and prov["finished"]
    assert calls and all(int(i[1:]) < 300 for i in calls[0])
    assert not (A.ARMS / "S_dev_s0").exists() or (A.ARMS / "S_dev_s0").resolve() == rd.resolve()
    sel = A.select_laws({"L0001": "a", "L0299": "b", "L0300": "c", "L0545": "d"}, 300, 0)
    assert list(sel) == ["L0001", "L0299"]
    assert list(A.select_laws({"L0001": "a", "L0299": "b", "L0300": "c"}, 0, 2)) == ["L0001", "L0299"]
    record("root_and_id_filter", {"run_dir": str(rd.relative_to(LAB)), "laws": calls[0]})


def test_drop_in_for_callers_that_build_their_own_arguments(monkeypatch):
    """p8/iterate8.py and p8/hunt8.py (other agents' modules, not imported here) call arm8.run(a, laws, run_dir) with
    their own argument objects; iterate8's arm_args() has exactly the keys below (read from its source on 2026-11-16).
    arm8b.run must accept them (no id_below, no root) for the symbolic and for the model arm."""
    from types import SimpleNamespace
    keys = dict(name="I-r0", model="FAKE", adapter=None, symbolic="rand", seed=5, k=4, T=1.0, max_new=72, max_size=45,
                rounds=1, sub_legs=2, patience=2, b=1, budget=120, chunk=24, tok_budget=40000, workers=1)
    monkeypatch.setattr(A, "legs_multi_c", lambda *a, **k: None)             # the arms' leg engine since 2026-11-16
    monkeypatch.setattr(K, "on_ac", lambda: True)
    laws = {"L0000": "x = y*(x*y)", "L0001": "x = (y*x)*y"}
    assert A.run(SimpleNamespace(**keys), laws, RUNS / "dropin_sym") == 0
    import src.qwen5 as q
    fq = _FakeQwen({t: ["x*y = y*x"] for t in laws.values()})
    monkeypatch.setattr(q, "load", fq.load)
    monkeypatch.setattr(q, "generate", fq.generate)
    assert A.run(SimpleNamespace(**dict(keys, symbolic=None, name="I-r1")), laws, RUNS / "dropin_model") == 0
    prov = json.loads((RUNS / "dropin_model" / "prov.json").read_text())
    assert prov["id_below"] == 0 and prov["n_laws"] == 2 and len(fq.calls) == 1


class _FakeQwen:
    def __init__(self, canned):
        self.canned, self.calls = canned, []

    def load(self, name="Qwen3-4B", adapter=None):
        return "FAKE"

    def generate(self, m, prompts, n, T=0.9, top_p=0.95, max_new=48, seed=0, alphabet=None, budget=40000, max_prompts=None):
        self.calls.append(seed)
        out = []
        for p in prompts:
            law = [l for l in p.splitlines() if l.startswith("Law: ")][0][5:]
            base = self.canned[law]
            out.append([" " + base[j % len(base)] + "\n" for j in range(n)])
        return out


@pytest.mark.skipif(os.environ.get("P8_NO_WSL") == "1", reason="P8_NO_WSL=1")
def test_short_real_run_from_stored_oracle(monkeypatch):
    dev = json.loads((LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    oid = "L0148"
    assert int(oid[1:]) < 300
    rows = [json.loads(l) for l in (OUT / "oracle" / "clean_230316.jsonl").read_text().splitlines() if l.strip()]
    proof = next(r["proof"] for r in rows if r["id"] == f"{oid}|D10" and r["status"] == "Theorem")
    lemmas = [show_law(e) for e, _, _ in T.proof_lemmas(proof)]
    assert len(lemmas) >= 2
    l0 = parse_law(lemmas[0])
    swapped = show_law((l0[1], l0[0]))                                       # the first lemma, other orientation
    canned = {dev[oid]: [swapped] + lemmas}
    import src.qwen5 as q
    fq = _FakeQwen(canned)
    monkeypatch.setattr(q, "load", fq.load)
    monkeypatch.setattr(q, "generate", fq.generate)
    monkeypatch.setattr(K, "on_ac", lambda: True)
    a = argparse.Namespace(name="O", model="FAKE", adapter=None, symbolic=None, seed=0, k=len(lemmas) + 1, T=1.0, max_new=72,
                           max_size=45, rounds=1, sub_legs=len(lemmas) + 2, patience=2, b=1, budget=120, chunk=24,
                           tok_budget=40000, workers=2, id_below=300)
    rd = RUNS / "oracle_run"
    t0 = time.time()
    assert A.run(a, {oid: dev[oid]}, rd) == 0
    st = CH.load_states(rd / "states.json")[oid]
    tx = json.loads((rd / "texts_r0.json").read_text())
    cands = A.candidates(CH.new_state(dev[oid]), tx["texts"][oid], 45)
    expect = {A.eq_key(e) for e in map(CH.norm_eq, lemmas) if e is not None}     # 'x = y' itself is not a candidate
    assert len(cands) == len(expect) == len(lemmas) - 1                      # the swapped duplicate was dropped
    rep = A.certify(rd)
    wall = round(time.time() - t0, 1)
    record("short_real_run", {"law": oid, "lemmas_offered": len(lemmas), "candidates_after_dedup": len(cands),
                              "solved": st["solved"], "cuts": len(st["cuts"]), "legs": st["legs"], "prover_secs": st["secs"],
                              "lean_ok": rep.get(oid, {}).get("lean_ok"), "axioms": rep.get(oid, {}).get("axioms"),
                              "sha256": rep.get(oid, {}).get("sha256"), "wall_secs": wall, "run_dir": str(rd.relative_to(LAB))})
    assert st["solved"], st.get("history")
    assert rep[oid]["lean_ok"], rep[oid]


def test_builder_certificate_recompiles():
    f = OUT / "test_runs" / "230316" / "e2e" / "lean" / "L0148.lean"
    if not f.exists():
        pytest.skip("the builder's certificate is not on disk")
    assert K.sha_file(f) == "a192176785e472b8f6d2612af0f67fbbd3996c06898207824345d4ae6ba0facc"
    p = subprocess.run(A.LEAN + [str(f)], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=120)
    ok, axioms = A.lean_verdict(p.returncode, (p.stdout or "") + (p.stderr or ""))
    src = f.read_text(encoding="utf-8")
    assert not any(w in src for w in ("sorry", "admit", "native_decide"))
    assert "theorem solution : Problem.TrivialGoal" in src and "#print axioms solution" in src
    record("builder_certificate_recompiled", {"file": str(f.relative_to(LAB)), "returncode": p.returncode, "lean_ok": ok,
                                              "axioms": axioms})
    assert ok and axioms == ["propext", "Classical.choice", "Quot.sound"]
