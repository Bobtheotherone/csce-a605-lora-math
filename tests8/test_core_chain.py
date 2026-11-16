"""Tests of p8.chain with a FAKE prover: p8.tptp.prove_many is replaced, no Vampire and no WSL call is made.

The fake prover reads the problem text that p8.chain.legs wrote (cuts and candidate disjuncts), asks a scripted
oracle which disjunct is "provable" from the current cuts, and answers with a minimal proof text in Vampire's TPTP
format, so the real p8.tptp.proved_goal does the reading.  The law is a non-target law of runs8/data/proof_rows.json;
it is never sent to a real prover here."""
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import chain as CH
from p8 import tptp as T

LAB = Path(__file__).resolve().parents[1]
LAW = json.loads((LAB / "runs8" / "data" / "proof_rows.json").read_text())[0]["law"]
A, B, C, D = "x*y = y*x", "x*x = x", "x*(y*z) = (x*y)*z", "x*y = x"
XY = "x = y"


def eqs(*texts):
    return [parse_law(t) for t in texts]


def read_problem(text):
    """(cut texts, [candidate text or 'x = y']) of a problem written by p8.tptp.multi_problem."""
    cuts, goals = [], []
    for line in text.splitlines():
        if line.startswith("fof(lem"):
            u = T.parse_unit(line[line.index("axiom,") + 6:-2])
            cuts.append(show_law(canon(u[0], u[1])))
        elif line.startswith("fof(goal,conjecture,("):
            for d in line[len("fof(goal,conjecture,("):-3].split(" | "):
                u = T.parse_unit(d)
                goals.append(XY if u is None else show_law((u[0], u[1])))
    return cuts, goals


def fake_proof(goal_text):
    """a refutation text whose only negated-conjecture clause is the Skolemised negation of the goal."""
    if goal_text == XY:
        neg = "sK0 != sK1"
    else:
        l, r = parse_law(goal_text)
        names = {v: f"sK{v + 2}" for v in range(12)}
        neg = f"{T.t2tptp(l, names)} != {T.t2tptp(r, names)}"
    return ("% SZS status Theorem for p\n% SZS output start Proof for p\n"
            "fof(f1,axiom,(\n  ! [X0,X1] : X0 = X1),\n  file('p.p','law')).\n"
            "fof(f6,plain,(\n  ( ! [X0,X1] : (X0 = X1) )),\n  inference(cnf_transformation,[],[f1])).\n"
            f"fof(f7,plain,(\n  {neg}),\n  inference(cnf_transformation,[],[f5])).\n"
            "fof(f9,plain,(\n  $false),\n  inference(subsumption_resolution,[],[f7,f6])).\n"
            "% SZS output end Proof for p\n")


class FakeProver:
    """needs: {goal text: set of cut texts that must already be proved}; a goal that is not listed is unprovable.
    The collapse 'x = y' is preferred when it is provable; otherwise the first provable candidate in order."""

    def __init__(self, needs, secs=0.25, drop=()):
        self.needs, self.secs, self.drop, self.calls = needs, secs, set(drop), []

    def __call__(self, problems, out_path, timeout, strategies=("D10", "LRS"), workers=6, log=print):
        call = {"out": Path(out_path).name, "timeout": timeout, "strategies": tuple(strategies), "workers": workers,
                "problems": {}}
        res = {}
        for i, text in problems.items():
            cuts, goals = read_problem(text)
            call["problems"][i] = (cuts, goals)
            if i in self.drop:                                      # the driver returned no record for this id
                continue
            ok = [g for g in goals if g in self.needs and set(self.needs[g]) <= set(cuts)]
            if XY in ok:
                ok = [XY]
            if ok:
                res[i] = {"status": "Theorem", "secs": self.secs, "strategy": strategies[0], "proof": fake_proof(ok[0]),
                          "first_secs": self.secs}
            else:
                res[i] = {"status": "Timeout", "secs": round(timeout * len(strategies), 2)}
        self.calls.append(call)
        return res


@pytest.fixture
def prover(monkeypatch):
    def install(needs, **kw):
        fp = FakeProver(needs, **kw)
        monkeypatch.setattr(T, "prove_many", fp)
        return fp
    return install


# ------------------------------------------------------------------ small pieces
def test_new_state():
    s = CH.new_state(LAW)
    assert s == {"law": LAW, "cuts": [], "proofs": [], "secs": 0.0, "legs": 0, "solved": False, "tried": 0}
    assert CH.new_state(LAW)["cuts"] is not s["cuts"]


@pytest.mark.parametrize("text,want", [
    ("x*y = y*x", ((0, 1), (1, 0))),
    ("y*x = x*y", ((0, 1), (1, 0))),               # canonical renaming
    ("a = (b*a)*a", (0, ((1, 0), 0))),
    ("x * y = x", ((0, 1), 0)),
    ("x = x*y", (0, (0, 1))),
])
def test_norm_eq_accepts(text, want):
    assert CH.norm_eq(text) == want


@pytest.mark.parametrize("text", ["x = y", "y = x", "x = x", "x*y = x*y", "", "x*y", "x = y = z", "x*(y = x", "x + y = x",
                                  "x*y = ", "Derived:", "= x"])
def test_norm_eq_rejects(text):
    assert CH.norm_eq(text) is None


def test_fake_prover_reads_back_what_multi_problem_wrote():
    cuts, goals = read_problem(T.multi_problem(parse_law(LAW), eqs(B), eqs(A, C, D)))
    assert cuts == [B] and goals == [A, C, D, XY]


# ------------------------------------------------------------------ legs
def test_chain_of_three_legs_then_solved(prover, tmp_path):
    fp = prover({A: [], B: [A], XY: [A, B]})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A, B, C)}, 2.0, tmp_path / "legs", "t", workers=2)
    s = st["L"]
    assert s["solved"] is True
    assert [show_law(c) for c in s["cuts"]] == [A, B]
    assert [None if g is None else show_law(g) for g, _ in s["proofs"]] == [A, B, None]
    assert all(isinstance(p, str) and "$false" in p for _, p in s["proofs"])
    assert s["legs"] == 3 and s["tried"] == 3 + 2 + 1
    assert s["secs"] == 0.75
    # what the prover saw: the cuts grow, a proved candidate leaves the candidate list, x = y is always offered
    seen = [c["problems"]["L"] for c in fp.calls]
    assert seen == [([], [A, B, C, XY]), ([A], [B, C, XY]), ([A, B], [C, XY])]
    assert [c["out"] for c in fp.calls] == ["t_r0.jsonl", "t_r1.jsonl", "t_r2.jsonl"]
    assert all(c["timeout"] == 2.0 and c["workers"] == 2 and c["strategies"] == ("D10", "LRS") for c in fp.calls)
    assert (tmp_path / "legs").is_dir()


def test_collapse_at_once(prover, tmp_path):
    fp = prover({XY: [], A: []})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A)}, 1.0, tmp_path, "t")
    s = st["L"]
    assert s["solved"] and s["cuts"] == [] and len(s["proofs"]) == 1 and s["proofs"][0][0] is None
    assert s["legs"] == 1 and s["tried"] == 1 and len(fp.calls) == 1


def test_nothing_provable_one_leg_and_full_charge(prover, tmp_path):
    fp = prover({})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A, B)}, 1.5, tmp_path, "t", strategies=("D10", "LRS"))
    s = st["L"]
    assert not s["solved"] and s["cuts"] == [] and s["proofs"] == []
    assert s["legs"] == 1 and s["tried"] == 2 and s["secs"] == 3.0   # both strategies ran to the limit b
    assert len(fp.calls) == 1                                        # a leg that proves nothing ends the law


def test_missing_record_is_charged_b_per_strategy(prover, tmp_path):
    fp = prover({A: []}, drop=["L"])
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A)}, 2.0, tmp_path, "t", strategies=("D10", "LRS", "OTT"))
    assert st["L"]["secs"] == 6.0 and st["L"]["legs"] == 1 and st["L"]["cuts"] == [] and len(fp.calls) == 1


def test_budget_stops_further_legs(prover, tmp_path):
    fp = prover({A: [], B: [A], C: [A, B], XY: [A, B, C]}, secs=0.5)
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A, B, C)}, 1.0, tmp_path, "t", budget=0.9)
    s = st["L"]
    assert s["legs"] == 2 and s["secs"] == 1.0                       # 0.5 < 0.9: second leg runs; 1.0 >= 0.9: stop
    assert [show_law(c) for c in s["cuts"]] == [A, B] and not s["solved"]
    assert len(fp.calls) == 2
    # a law whose budget is already spent gets no prover call at all
    fp2 = prover({A: []})
    st2 = {"L": dict(CH.new_state(LAW), secs=5.0)}
    CH.legs(st2, {"L": eqs(A)}, 1.0, tmp_path, "u", budget=5.0)
    assert fp2.calls == [] and st2["L"]["legs"] == 0 and st2["L"]["secs"] == 5.0


def test_max_rounds(prover, tmp_path):
    fp = prover({A: [], B: [A], XY: [A, B]})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A, B)}, 1.0, tmp_path, "t", max_rounds=1)
    assert st["L"]["legs"] == 1 and [show_law(c) for c in st["L"]["cuts"]] == [A] and len(fp.calls) == 1
    # a second call continues from the stored state with fresh candidates
    CH.legs(st, {"L": eqs(B)}, 1.0, tmp_path, "t2", max_rounds=8)
    assert st["L"]["solved"] and [show_law(c) for c in st["L"]["cuts"]] == [A, B] and st["L"]["legs"] == 3


def test_solved_law_is_not_sent_again(prover, tmp_path):
    fp = prover({XY: []})
    st = {"L": dict(CH.new_state(LAW), solved=True, legs=4)}
    CH.legs(st, {"L": eqs(A)}, 1.0, tmp_path, "t")
    assert fp.calls == [] and st["L"]["legs"] == 4


def test_candidate_that_is_already_a_cut_is_dropped(prover, tmp_path):
    fp = prover({B: []})
    st = {"L": CH.new_state(LAW)}
    st["L"]["cuts"] = eqs(A)
    CH.legs(st, {"L": eqs(A, B)}, 1.0, tmp_path, "t")
    assert fp.calls[0]["problems"]["L"] == ([A], [B, XY])
    assert [show_law(c) for c in st["L"]["cuts"]] == [A, B]
    assert st["L"]["tried"] == 1 + 0                                # leg 1 had one candidate, leg 2 none


def test_several_laws_in_one_batch(prover, tmp_path):
    rows = json.loads((LAB / "runs8" / "data" / "proof_rows.json").read_text())
    l1, l2, l3 = rows[0]["law"], rows[1]["law"], rows[2]["law"]
    fp = prover({A: [], XY: [A, B], B: [C]})
    st = {"p": CH.new_state(l1), "q": CH.new_state(l2), "r": CH.new_state(l3)}
    CH.legs(st, {"p": eqs(A, B), "q": eqs(C), "r": eqs(A)}, 1.0, tmp_path, "t")
    assert sorted(fp.calls[0]["problems"]) == ["p", "q", "r"]
    assert sorted(fp.calls[1]["problems"]) == ["p", "r"]              # q proved nothing in round 0: it is finished
    assert len(fp.calls) == 2                                         # round 1 proves nothing: all laws finished
    assert [show_law(c) for c in st["p"]["cuts"]] == [A] and st["p"]["legs"] == 2
    assert st["q"]["cuts"] == [] and st["q"]["legs"] == 1
    assert [show_law(c) for c in st["r"]["cuts"]] == [A] and st["r"]["legs"] == 2 and st["r"]["tried"] == 1
    assert not any(s["solved"] for s in st.values())
    # each law's problem carries its own law
    for i, law in (("p", l1), ("q", l2), ("r", l3)):
        assert T.eq2tptp(parse_law(law)) in T.multi_problem(parse_law(law), [], [])


def test_law_without_candidates_in_cands_is_left_alone(prover, tmp_path):
    fp = prover({XY: []})
    st = {"p": CH.new_state(LAW), "q": CH.new_state(LAW)}
    CH.legs(st, {"p": []}, 1.0, tmp_path, "t")
    assert list(fp.calls[0]["problems"]) == ["p"] and st["p"]["solved"] and st["q"]["legs"] == 0


def test_unreadable_proof_adds_no_cut(prover, tmp_path, monkeypatch):
    def garbage(problems, out_path, timeout, strategies=("D10", "LRS"), workers=6, log=print):
        return {i: {"status": "Theorem", "secs": 0.5, "strategy": "D10", "proof": "no proof here"} for i in problems}
    monkeypatch.setattr(T, "prove_many", garbage)
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A)}, 1.0, tmp_path, "t")
    assert st["L"]["cuts"] == [] and st["L"]["proofs"] == [] and not st["L"]["solved"]
    assert st["L"]["legs"] == 1 and st["L"]["secs"] == 0.5


def test_lemma_proposed_in_both_orientations_is_kept(prover, tmp_path):     # BUGS.md B1, fixed 2026-11-16
    fp = prover({D: [], "x = x*y": []})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(D, "x = x*y")}, 1.0, tmp_path, "t")
    assert len(fp.calls) >= 1
    assert len(st["L"]["cuts"]) == 1                                  # today: 0 cuts, 0.25 s charged, proof lost


# ------------------------------------------------------------------ dump / load
def test_dump_load_round_trip(prover, tmp_path):
    prover({A: [], B: [A], XY: [A, B]})
    st = {"L": CH.new_state(LAW), "M": CH.new_state(LAW), "N": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A, B, C), "M": eqs(A)}, 2.0, tmp_path / "legs", "t")
    st["M"]["history"] = [{"round": 0, "proposed": 3}]               # extra keys (p8.arm8 adds them) survive
    before = json.loads(json.dumps({i: {k: v for k, v in s.items() if k not in ("cuts", "proofs")} for i, s in st.items()}))
    path = tmp_path / "states.json"
    CH.dump_states(st, path)
    # dumping does not change the states in memory
    assert isinstance(st["L"]["cuts"][0], tuple) and st["L"]["proofs"][0][0] == parse_law(A)
    back = CH.load_states(path)
    assert list(back) == ["L", "M", "N"]
    for i in st:
        assert back[i]["cuts"] == st[i]["cuts"]
        assert back[i]["proofs"] == [(g, p) for g, p in st[i]["proofs"]]
        assert {k: v for k, v in back[i].items() if k not in ("cuts", "proofs")} == before[i]
    assert back["L"]["solved"] is True and back["L"]["proofs"][-1][0] is None
    # the file is plain JSON with equations as text
    raw = json.loads(path.read_text())
    assert raw["L"]["cuts"] == [A, B] and [g for g, _ in raw["L"]["proofs"]] == [A, B, None]
    # a second round trip is the identity on the file
    CH.dump_states(back, tmp_path / "again.json")
    assert json.loads((tmp_path / "again.json").read_text()) == raw


def test_loaded_state_continues(prover, tmp_path):
    fp = prover({A: [], B: [A], XY: [A, B]})
    st = {"L": CH.new_state(LAW)}
    CH.legs(st, {"L": eqs(A)}, 1.0, tmp_path, "t")
    CH.dump_states(st, tmp_path / "s.json")
    st2 = CH.load_states(tmp_path / "s.json")
    CH.legs(st2, {"L": eqs(B)}, 1.0, tmp_path, "u")
    assert st2["L"]["solved"] and [show_law(c) for c in st2["L"]["cuts"]] == [A, B]
    assert fp.calls[-1]["problems"]["L"] == ([A, B], [XY])


def test_dump_load_many_variable_equation(tmp_path):
    """equations with more variables than a law has (and beyond the 26 one-letter names) survive the text form."""
    wide = canon((((0, 1), (2, 3)), ((4, 5), (6, 7))), (((8, 9), (10, 11)), ((12, 13), (14, 15))))
    t = 0
    for v in range(1, 30):
        t = (t, v)
    huge = canon(t, 0)
    st = {"L": dict(CH.new_state(LAW), cuts=[wide, huge], proofs=[(wide, "p1"), (huge, "p2")])}
    CH.dump_states(st, tmp_path / "w.json")
    back = CH.load_states(tmp_path / "w.json")
    assert back["L"]["cuts"] == [wide, huge] and back["L"]["proofs"] == [(wide, "p1"), (huge, "p2")]
