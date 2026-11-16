"""arm-audit: p8.arm8b.run / certify end to end on CPU with a FAKE model (src.qwen5.load / generate monkeypatched).
No GPU, no model load.  The prover legs are real only in test_end_to_end (6 development laws below L0300, b = 1 s,
2 workers); the other tests replace the prover by a stub.  Results are written to
runs8/agents/arm-audit/test_results.json.

  pytest tests8/test_arm_audit.py -q            (from lab/, PYTHONPATH = lab/compat;lab)
"""
import argparse
import hashlib
import json
import sys
import time
import types
from pathlib import Path

import pytest

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "arm-audit"
STAMP = time.strftime("%H%M%S")
RUNS = OUT / "test_runs" / STAMP
RESULTS = OUT / "test_results.json"

from protected.phase5.terms5 import parse_law, show_law, size   # noqa: E402
from p8 import arm8b as A                                        # noqa: E402
from p8 import chain as CH                                       # noqa: E402
from p8 import common as K                                       # noqa: E402
from p8 import tptp as T                                         # noqa: E402

BIG = "x"
for _ in range(29):
    BIG = f"({BIG}*x)"
BIG = "x = " + BIG                                               # size 60 > max_size 45
JUNK = ["((x*", "x = x", "x = y", "x*y = y*x", "y*x = x*y", "z*w = w*z", BIG, "hello"]


def record(key, value):
    d = json.loads(RESULTS.read_text()) if RESULTS.exists() else {}
    d[key] = value
    d["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(d, indent=1))


def args(**kw):
    d = dict(name="T", model="FAKE", adapter=None, symbolic=None, seed=3, k=12, T=1.0, max_new=72, max_size=45,
             rounds=2, sub_legs=3, patience=2, b=1, budget=120, chunk=4, tok_budget=40000, workers=2)
    d.update(kw)
    return argparse.Namespace(**d)


class Interrupted(Exception):
    pass


class Fake:
    """stands for src.qwen5: load returns a token, generate returns canned lines chosen by the law in the prompt."""

    def __init__(self, canned=None):
        self.canned, self.calls, self.loads = canned or {}, [], []

    def load(self, name="Qwen3-4B", adapter=None):
        self.loads.append((name, adapter))
        return "FAKE-MODEL"

    def generate(self, m, prompts, n, T=0.9, top_p=0.95, max_new=48, seed=0, alphabet=None, budget=40000,
                 max_prompts=None):
        assert m == "FAKE-MODEL"
        self.calls.append({"seed": seed, "prompts": list(prompts), "n": n, "T": T, "top_p": top_p, "max_new": max_new,
                           "budget": budget, "alphabet": "".join(sorted(alphabet or ""))})
        outs = []
        for p in prompts:
            law = [l for l in p.splitlines() if l.startswith("Law: ")][0][5:]
            lhs, rhs = law.split(" = ", 1)
            base = list(self.canned.get(law, [])) + JUNK + [law, f"{rhs} = {lhs}"]
            outs.append([" " + base[j % len(base)] + "\n" for j in range(n)])
        return outs


@pytest.fixture()
def fake(monkeypatch):
    try:
        import src.qwen5 as q                    # a CPU import of the module; nothing is loaded
    except Exception:                             # the module cannot be imported here: use a stand-in module
        import src
        q = types.ModuleType("src.qwen5")
        monkeypatch.setitem(sys.modules, "src.qwen5", q)
        monkeypatch.setattr(src, "qwen5", q, raising=False)
    f = Fake()
    monkeypatch.setattr(q, "load", f.load, raising=False)
    monkeypatch.setattr(q, "generate", f.generate, raising=False)
    monkeypatch.setattr(K, "on_ac", lambda: True)
    return f


class LegSpy:
    """replaces p8.chain.legs: checks that provenance is complete on disk BEFORE the prover is called (A5), records
    the candidates, then calls the real prover legs, a stub, or raises (an interruption during the prover call)."""

    def __init__(self, real, fail_round=None, stub=False, charge=None, strict=True):
        self.real, self.fail_round, self.stub, self.charge, self.strict = real, fail_round, stub, charge or {}, strict
        self.calls = []

    def __call__(self, states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
        rd = Path(out_dir).parent
        rnd = int(tag[1:].split("v")[0])
        prov = json.loads((rd / "prov.json").read_text())
        tf = rd / f"texts_r{rnd}.json"
        assert tf.exists(), "raw proposals must be on disk before the prover call"
        tx = json.loads(tf.read_text())
        for key in ("model", "adapter", "adapter_sha256", "seed", "k", "T", "top_p", "max_new", "prompt",
                    "prompt_head_sha256"):
            assert key in prov, f"prov.json lacks {key}"
        for i, cs in cands.items():
            stored = {show_law(e) for e in map(CH.norm_eq, tx["texts"][i]) if e is not None}
            assert all(show_law(c) in stored for c in cs), "a candidate is not among the stored raw proposals"
            assert len(tx["texts"][i]) == prov["k"]
        if self.strict:
            assert tx["state_tag"] and tx["legs_tag"] == tag and set(tx["texts"]) == set(cands)
            if prov["symbolic"] is None:
                assert set(tx["prompts"]) == set(cands) and len(tx["seeds"]) == -(-len(cands) // prov["chunk"])
                for i in cands:
                    assert tx["prompts"][i].startswith(A.S.HEAD) and states[i]["law"] in tx["prompts"][i]
        self.calls.append({"round": rnd, "tag": tag, "cands": {i: [show_law(c) for c in cs] for i, cs in cands.items()},
                           "workers": workers, "b": b})
        if self.fail_round == rnd:
            self.fail_round = None
            raise Interrupted(f"interrupted during the prover call of round {rnd}")
        if self.stub:
            for i, sec in self.charge.items():
                if i in cands:
                    states[i]["secs"] += sec
            return None
        return self.real(states, cands, b, out_dir, tag, workers, max_rounds=max_rounds, budget=budget)


@pytest.fixture(scope="module")
def dev():
    laws = json.loads((LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    return {i: t for i, t in laws.items() if int(i[1:]) < 300}


@pytest.fixture(scope="module")
def tier1(dev):
    rows = [json.loads(l) for l in (LAB / "runs8" / "probe" / "triv_tier1.jsonl").read_text().splitlines() if l.strip()]
    return {r["id"]: r for r in rows if r["id"] in dev}


@pytest.fixture(scope="module")
def hard5(dev, tier1):
    """five development laws below L0300 that the portfolio prover did not settle (they stay unsolved here)."""
    return {i: dev[i] for i in [i for i in dev if tier1.get(i, {}).get("status") == "Timeout"][:5]}


def test_filters_seeds_stall_budget(fake, hard5, dev, monkeypatch):
    laws = dict(hard5)
    spy = LegSpy(A.legs_multi_c, stub=True)
    monkeypatch.setattr(A, "legs_multi_c", spy)
    rd = RUNS / "stall"
    assert A.run(args(rounds=5, patience=2), laws, rd) == 0
    # deduplication and the size filter: of the 10 canned lines only "x*y = y*x" and "z*w = w*z"-> same key survive
    for c in spy.calls:
        for i, cs in c["cands"].items():
            assert cs == ["x*y = y*x"], cs
            assert all(size(parse_law(x)[0]) + size(parse_law(x)[1]) <= 45 for x in cs)
    # stalled: no cut in 2 consecutive rounds -> the law leaves the live set; rounds 2..4 never run
    assert [c["round"] for c in spy.calls] == [0, 1]
    st = CH.load_states(rd / "states.json")
    assert all(s.get("stalled") and s["idle"] == 2 and not s["solved"] for s in st.values())
    assert [h["distinct_valid"] for h in st[next(iter(st))]["history"]] == [1, 1]
    # seeds: one per generate call, all different, across the chunks of a round and across rounds
    seeds = [c["seed"] for c in fake.calls]
    assert len(seeds) == 4 and len(set(seeds)) == 4, seeds                   # 2 rounds x 2 chunks (5 laws, chunk 4)
    assert all(c["n"] == 12 and c["T"] == 1.0 and c["top_p"] == 0.95 and c["max_new"] == 72 and c["budget"] == 40000
               for c in fake.calls)
    assert fake.loads == [("FAKE", None)]                                    # loaded once
    tx = [json.loads((rd / f"texts_r{r}.json").read_text()) for r in (0, 1)]
    assert tx[0]["seeds"] != tx[1]["seeds"] and tx[0]["seeds"] + tx[1]["seeds"] == seeds
    prov = json.loads((rd / "prov.json").read_text())
    assert prov["finished"] and prov["solved"] == 0 and prov["rounds_done"] == 2
    # a resume with other sampling settings is refused
    with pytest.raises(ValueError):
        A.run(args(rounds=5, patience=2, k=16), laws, rd)
    # budget: a law whose prover seconds reach the budget leaves the live set, the others stay
    first = next(iter(laws))
    spy2 = LegSpy(A.legs_multi_c, stub=True, charge={first: 500.0})
    monkeypatch.setattr(A, "legs_multi_c", spy2)
    rd2 = RUNS / "budget"
    assert A.run(args(rounds=3, patience=9, budget=120), laws, rd2) == 0
    assert [sorted(c["cands"]) for c in spy2.calls] == [sorted(laws)] + [sorted(set(laws) - {first})] * 2
    record("filters_seeds_stall_budget", {"seeds": seeds, "rounds_run_with_patience_2": [c["round"] for c in spy.calls],
                                         "candidates_per_law_after_filter": 1, "canned_lines": len(JUNK) + 2,
                                         "budget_live_sets": [len(c["cands"]) for c in spy2.calls]})


def test_symbolic_control_is_resume_stable(fake, hard5, monkeypatch):
    laws = dict(hard5)
    spy = LegSpy(A.legs_multi_c, stub=True)
    monkeypatch.setattr(A, "legs_multi_c", spy)
    A.run(args(name="S", symbolic="rand", rounds=2, patience=9), laws, RUNS / "symA")
    spy_b = LegSpy(A.legs_multi_c, stub=True)
    monkeypatch.setattr(A, "legs_multi_c", spy_b)
    A.run(args(name="S", symbolic="rand", rounds=1, patience=9), laws, RUNS / "symB")
    A.run(args(name="S", symbolic="rand", rounds=2, patience=9), laws, RUNS / "symB")      # a resume
    ta = [json.loads((RUNS / "symA" / f"texts_r{r}.json").read_text())["texts"] for r in (0, 1)]
    tb = [json.loads((RUNS / "symB" / f"texts_r{r}.json").read_text())["texts"] for r in (0, 1)]
    assert ta == tb and ta[0] != ta[1]
    assert fake.calls == []                                                  # no model for the symbolic control
    record("symbolic_resume_stable", True)


def _interrupt_scenario(mod, fake, laws, rd, monkeypatch, strict):
    """rounds = 3; the process dies during the prover call of round 1 (texts_r1.json written, states.json older);
    then the run is started again.  Returns what the second start did."""
    # the leg function the module calls: arm8b's legs_multi_c since 2026-11-16, p8.chain.legs for the original arm8
    obj, name = (A, "legs_multi_c") if mod is A else (CH, "legs")
    real = getattr(obj, name)
    spy = LegSpy(real, fail_round=1, stub=True, strict=strict)
    monkeypatch.setattr(obj, name, spy)
    with pytest.raises(Interrupted):
        mod.run(args(rounds=3, patience=9), laws, rd)
    assert (rd / "texts_r0.json").exists() and (rd / "texts_r1.json").exists()
    assert A.rounds_done(CH.load_states(rd / "states.json")) == 1
    assert (rd / "states.json").stat().st_mtime_ns <= (rd / "texts_r1.json").stat().st_mtime_ns
    sha1 = hashlib.sha256((rd / "texts_r1.json").read_bytes()).hexdigest()
    n_calls = len(fake.calls)
    spy2 = LegSpy(real, stub=True, strict=strict)
    monkeypatch.setattr(obj, name, spy2)
    assert mod.run(args(rounds=3, patience=9), laws, rd) == 0
    st = CH.load_states(rd / "states.json")
    return {"prover_rounds_after_restart": [c["round"] for c in spy2.calls],
            "generate_calls_after_restart": len(fake.calls) - n_calls,
            "texts_r1_unchanged": hashlib.sha256((rd / "texts_r1.json").read_bytes()).hexdigest() == sha1,
            "history_rounds": sorted({h["round"] for s in st.values() for h in s.get("history", [])}),
            "round1_cands": [c["cands"] for c in spy2.calls if c["round"] == 1]}


def test_resume_after_interruption_between_texts_and_states(fake, hard5, monkeypatch):
    laws = dict(hard5)
    r = _interrupt_scenario(A, fake, laws, RUNS / "resume_b", monkeypatch, strict=True)
    assert r["prover_rounds_after_restart"] == [1, 2], r         # round 1 IS checked after the restart
    assert r["texts_r1_unchanged"]                                # with the proposals that were on disk
    assert r["generate_calls_after_restart"] == 2                 # only round 2 is sampled (2 chunks); round 1 is not
    assert r["history_rounds"] == [0, 1, 2]
    assert all(cs == ["x*y = y*x"] for cs in r["round1_cands"][0].values())
    # the original script in the same scenario (documented, not asserted: it is the defect this copy fixes)
    from p8 import arm8 as A0
    r0 = _interrupt_scenario(A0, fake, laws, RUNS / "resume_orig", monkeypatch, strict=False)
    r.pop("round1_cands"), r0.pop("round1_cands")
    record("resume_interrupted_round", {"arm8b": r, "arm8_original": r0,
                                        "original_skips_the_interrupted_round": 1 not in r0["prover_rounds_after_restart"]})


def test_stale_texts_are_set_aside(fake, hard5, monkeypatch):
    """texts_r<k>.json that do not belong to the stored state are not reused and their leg files are not resumed."""
    laws = dict(hard5)
    rd = RUNS / "stale"
    spy = LegSpy(A.legs_multi_c, fail_round=1, stub=True)
    monkeypatch.setattr(A, "legs_multi_c", spy)
    with pytest.raises(Interrupted):
        A.run(args(rounds=2, patience=9), laws, rd)
    tf = rd / "texts_r1.json"
    d = json.loads(tf.read_text())
    d["state_tag"] = "0" * 64
    tf.write_text(json.dumps(d))
    spy2 = LegSpy(A.legs_multi_c, stub=True)
    monkeypatch.setattr(A, "legs_multi_c", spy2)
    assert A.run(args(rounds=2, patience=9), laws, rd) == 0
    assert [c["tag"] for c in spy2.calls] == ["r1v1"] and (rd / "orphan_texts_r1_0.json").exists()
    record("stale_texts_set_aside", {"legs_tag": spy2.calls[0]["tag"]})


def test_lean_verdict_and_keys():
    ok = "'solution' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    assert A.lean_verdict(0, ok) == (True, ["propext", "Classical.choice", "Quot.sound"])
    assert A.lean_verdict(0, "'solution' does not depend on any axioms\n") == (True, [])
    assert A.lean_verdict(0, "'solution' depends on axioms: [propext,\n Lean.ofReduceBool]\n")[0] is False
    assert A.lean_verdict(0, "'solution' depends on axioms: [sorryAx]\n")[0] is False
    assert A.lean_verdict(1, ok)[0] is False
    assert A.lean_verdict(0, "a note about axioms\n")[0] is False            # no explicit answer of #print axioms
    assert A.lean_verdict(0, "x.lean:3:2: error: unsolved goals\n" + ok)[0] is False
    assert A.eq_key(parse_law("x*y = y")) == A.eq_key(parse_law("y = x*y")) == A.eq_key(parse_law("z = w*z"))
    assert A.eq_key(parse_law("x*y = y")) != A.eq_key(parse_law("x*y = x"))
    assert len({A.gen_seed(s, r, c) for s in range(3) for r in range(8) for c in range(200)}) == 3 * 8 * 200


def test_end_to_end_prover_resume_certify(fake, hard5, dev, tier1, monkeypatch):
    """real prover legs (6 laws, b = 1 s, 2 workers), an interruption in round 1, a resume, then Lean certificates.
    Oracle: the canned proposals of one law are the lemmas of its own clean Vampire proof."""
    ids = [i for i, r in sorted(tier1.items(), key=lambda kv: kv[1]["secs"]) if r["status"] == "Theorem"][:3]
    res = T.prove_many({i: T.problem(parse_law(dev[i])) for i in ids}, OUT / "oracle" / f"clean_{STAMP}.jsonl", 5,
                       ("D10", "LRS"), 2, K.log)
    oracle = None
    for i in ids:
        if res.get(i, {}).get("status") == "Theorem":
            lem = [show_law(e) for e, _, _ in T.proof_lemmas(res[i]["proof"])]
            if len(lem) >= 2:
                oracle = (i, lem)
                break
    if oracle is None:
        pytest.skip("no clean proof with lemmas for a tier-1 law within 5 s")
    oid, lemmas = oracle
    fake.canned = {dev[oid]: lemmas}
    laws = {oid: dev[oid], **hard5}
    assert len(laws) == 6 and all(int(i[1:]) < 300 for i in laws)
    rd = RUNS / "e2e"
    spy = LegSpy(A.legs_multi_c, fail_round=1)
    monkeypatch.setattr(A, "legs_multi_c", spy)
    t0 = time.time()
    # sub_legs: every sub-leg of a round proves at most ONE lemma, and x = y is only tried together with the
    # remaining lemmas, so a law with n offered lemmas may need n + 1 sub-legs (measured: with sub_legs = 3 the
    # oracle law got 3 cuts per round and was not solved in 2 rounds)
    e2e = dict(rounds=2, patience=9, k=24, sub_legs=len(lemmas) + 3)
    try:
        code = A.run(args(**e2e), laws, rd)
        interrupted = False
    except Interrupted:
        interrupted = True                                   # the oracle law may be solved in round 0; others stay live
        spy2 = LegSpy(A.legs_multi_c)
        monkeypatch.setattr(A, "legs_multi_c", spy2)
        code = A.run(args(**e2e), laws, rd)
        assert [c["round"] for c in spy2.calls] == [1]
    assert code == 0
    st = CH.load_states(rd / "states.json")
    assert st[oid]["solved"], f"the oracle law {oid} was not solved: {st[oid]['history']}"
    assert st[oid]["proofs"][-1][0] is None and len(st[oid]["proofs"]) == len(st[oid]["cuts"]) + 1
    rep = A.certify(rd)
    assert set(rep) == {i for i, s in st.items() if s["solved"]}
    assert rep[oid]["lean_ok"], rep[oid]
    assert (rd / "lean" / f"{oid}.lean").exists() and len(rep[oid]["sha256"]) == 64
    record("end_to_end", {"laws": list(laws), "oracle": oid, "oracle_lemmas_offered": len(lemmas), "interrupted_in_round_1": interrupted,
                          "solved": sorted(i for i, s in st.items() if s["solved"]),
                          "cuts": {i: len(s["cuts"]) for i, s in st.items()},
                          "prover_secs": {i: s["secs"] for i, s in st.items()}, "legs": {i: s["legs"] for i, s in st.items()},
                          "lean": {i: {"lean_ok": r["lean_ok"], "axioms": r.get("axioms"), "cuts": r["cuts"],
                                       "sha256": r.get("sha256")} for i, r in rep.items()},
                          "wall_secs": round(time.time() - t0, 1), "run_dir": str(rd.relative_to(LAB))})
