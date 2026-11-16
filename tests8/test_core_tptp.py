"""Tests of p8.tptp: the TPTP encoding and the parser of Vampire's proofs.

Data used: runs8/data/proof_rows.json and runs8/data/prove_clean_t5.jsonl (non-target laws only) and the fixture
runs8/agents/tests/fixtures/chain3.json (made by runs8/agents/tests/make_fixtures.py from the same rows).
No prover and no model is started by this file."""
import hashlib
import json
from pathlib import Path

import pytest

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import tptp as T

LAB = Path(__file__).resolve().parents[1]
DATA = LAB / "runs8" / "data"
FIX = LAB / "runs8" / "agents" / "tests" / "fixtures" / "chain3.json"

_cache = {}


def proof_rows():
    if "rows" not in _cache:
        _cache["rows"] = json.loads((DATA / "proof_rows.json").read_text())
    return _cache["rows"]


def stored_proofs(wanted):
    """{id: proof text} for the wanted ids of prove_clean_t5.jsonl ('P' + sha1(law)[:12] + '|' + strategy)."""
    out = {}
    with open(DATA / "prove_clean_t5.jsonl", encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            if rec["id"] in wanted and rec.get("status") == "Theorem":
                out[rec["id"]] = rec["proof"]
    return out


def row_id(r):
    return "P" + hashlib.sha1(r["law"].encode()).hexdigest()[:12] + "|" + r["strategy"]


def sample_rows(n=40):
    rows = sorted(proof_rows(), key=lambda r: hashlib.sha1(r["law"].encode()).hexdigest())
    step = max(1, len(rows) // n)
    return rows[::step][:n]


def sample_with_proofs(n=40):
    if "sample" not in _cache:
        rows = sample_rows(n)
        proofs = stored_proofs({row_id(r) for r in rows})
        _cache["sample"] = [(r, proofs[row_id(r)]) for r in rows if row_id(r) in proofs]
    return _cache["sample"]


# A real refutation (prove_clean_t5.jsonl, id P96fabd1972ff|D10, non-target law of proof_rows.json), trimmed to the
# proof block, plus one inference (f8) that the refutation does not use.
REAL = """% Refutation found. Thanks to Tanya!
% SZS status Theorem for p
% SZS output start Proof for p
fof(f1,axiom,(
  ! [X0,X1,X2] : X0 = m(X1,m(m(m(X1,X0),m(X1,X0)),m(X2,X2)))),
  file('/tmp/tmp6_r80ejq/p.p','law')).
fof(f2,conjecture,(
  ! [X0,X1] : X0 = X1),
  file('/tmp/tmp6_r80ejq/p.p','goal')).
fof(f3,negated_conjecture,(
  ~ ! [X0,X1] : X0 = X1),
  inference(negated_conjecture,[status(cth)],[f2])).
fof(f4,plain,(
  ? [X0,X1] : X0 != X1),
  inference(ennf_transformation,[],[f3])).
fof(f5,plain,(
  sK0 != sK1),
  inference(skolemize,[status(esa),new_symbols(skolem,[sK0,sK1]),skolemize(X0,sK0),skolemize(X1,sK1)],[f4])).
fof(f6,plain,(
  ( ! [X2,X0,X1] : (m(X1,m(m(m(X1,X0),m(X1,X0)),m(X2,X2))) = X0) )),
  inference(cnf_transformation,[],[f1])).
fof(f7,plain,(
  sK0 != sK1),
  inference(cnf_transformation,[],[f5])).
fof(f8,plain,(
  ( ! [X0,X1] : (m(X1,m(X0,X0)) = m(X1,X1)) )),
  inference(superposition,[],[f6,f6])).
fof(f9,plain,(
  ( ! [X2,X0,X1] : (m(X1,X0) = X2) )),
  inference(superposition,[],[f6,f6])).
fof(f10,plain,(
  ( ! [X3,X0] : (X0 = X3) )),
  inference(superposition,[],[f9,f6])).
fof(f30,plain,(
  ( ! [X0] : (sK0 != X0) )),
  inference(superposition,[],[f7,f10])).
fof(f37,plain,(
  $false),
  inference(forward_subsumption_resolution,[],[f30,f10])).
% SZS output end Proof for p
% ------------------------------
% Termination reason: Refutation
"""


# ------------------------------------------------------------------ encoding
def test_t2tptp_and_eq2tptp():
    assert T.t2tptp(3) == "X3"
    assert T.t2tptp(((0, 1), 0)) == "m(m(X0,X1),X0)"
    assert T.t2tptp((0, 1), {0: "sK4", 1: "sK7"}) == "m(sK4,sK7)"
    assert T.eq2tptp((0, ((1, 0), 0))) == "![X0,X1]: (X0 = m(m(X1,X0),X0))"
    # the quantifier lists every variable of both sides once, sorted
    assert T.eq2tptp(((2, 0), (1, 1))) == "![X0,X1,X2]: (m(X2,X0) = m(X1,X1))"


def test_eq2tptp_round_trips_through_parse_unit():
    for text in ("x = (y*x)*x", "x*y = y*x", "x*(y*z) = (x*y)*z", "(x*x)*x = y*(z*w)", "x*y = z"):
        eq = parse_law(text)
        u = T.parse_unit(T.eq2tptp(eq))
        assert u == (eq[0], eq[1], True), text


def test_problem_text():
    law = parse_law("x = (y*x)*x")
    p = T.problem(law)
    assert p == "fof(law,axiom,![X0,X1]: (X0 = m(m(X1,X0),X0))).\nfof(goal,conjecture,![X,Y]:(X=Y)).\n"
    w1, w2 = parse_law("x*y = y*x"), parse_law("x*x = x")
    p = T.problem(law, [w1, w2], goal=parse_law("x*y = x"))
    lines = p.splitlines()
    assert lines == ["fof(law,axiom,![X0,X1]: (X0 = m(m(X1,X0),X0))).",
                     "fof(lem0,axiom,![X0,X1]: (m(X0,X1) = m(X1,X0))).",
                     "fof(lem1,axiom,![X0]: (m(X0,X0) = X0)).",
                     "fof(goal,conjecture,![X0,X1]: (m(X0,X1) = X0))."]
    assert p.endswith("\n")


def test_multi_problem_text():
    law = parse_law("x = (y*x)*x")
    g1, g2 = parse_law("x*y = y*x"), parse_law("x*x = x")
    p = T.multi_problem(law, [g2], [g1, g2])
    lines = p.splitlines()
    assert lines[0] == "fof(law,axiom,![X0,X1]: (X0 = m(m(X1,X0),X0)))."
    assert lines[1] == "fof(lem0,axiom,![X0]: (m(X0,X0) = X0))."
    assert lines[2] == ("fof(goal,conjecture,((![X0,X1]: (m(X0,X1) = m(X1,X0))) | (![X0]: (m(X0,X0) = X0)) | "
                        "(![X,Y]:(X=Y)))).")
    assert len(lines) == 3
    # without candidates the conjecture is x = y alone
    assert T.multi_problem(law, [], []).splitlines()[-1] == "fof(goal,conjecture,((![X,Y]:(X=Y))))."
    # without the collapse disjunct
    assert T.multi_problem(law, [], [g1], with_collapse=False).splitlines()[-1] == \
        "fof(goal,conjecture,((![X0,X1]: (m(X0,X1) = m(X1,X0)))))."


def test_multi_problem_parentheses_balanced():
    law = parse_law("x = (y*x)*x")
    for goals in ([], [parse_law("x*y = y*x")], [parse_law("x*y = y*x"), parse_law("x = x*x"), parse_law("x*y = z*w")]):
        for line in T.multi_problem(law, goals[:1], goals).splitlines():
            assert line.count("(") == line.count(")"), line
            assert line.startswith("fof(") and line.endswith(").")


def test_multi_problem_empty_disjunction_is_rejected():          # BUGS.md B3, fixed 2026-11-16
    law = parse_law("x = (y*x)*x")
    try:
        p = T.multi_problem(law, [], [], with_collapse=False)
    except (ValueError, AssertionError):
        return
    assert "conjecture,())" not in p


# ------------------------------------------------------------------ parse_unit
@pytest.mark.parametrize("text,want", [
    ("m(X0,X1) = X0", ((0, 1), 0, True)),
    ("X0 = m(X1,m(m(m(X1,X0),m(X1,X0)),m(X2,X2)))", (0, (1, ((((1, 0), (1, 0))), (2, 2))), True)),
    ("( ! [X0,X1] : (m(X0,X1) = X0) )", ((0, 1), 0, True)),
    ("! [X0,X1] : X0 = X1", (0, 1, True)),
    ("![X0,X1]: (X0 = m(m(X1,X0),X0))", (0, ((1, 0), 0), True)),
    ("( ! [X2,X0,X1] : (m(X1,X0) = X2) )", ((1, 0), 2, True)),
    ("((m(X0,X1) = X0))", ((0, 1), 0, True)),
    ("X12 = m(X3,X12)", (12, (3, 12), True)),
    ("sK0 != sK1", ("sK0", "sK1", False)),
    ("( ! [X0] : (sK0 != X0) )", ("sK0", 0, False)),
    ("m(sK0,m(sK1,sK0)) != sK10", (("sK0", ("sK1", "sK0")), "sK10", False)),
    ("m(sK2,X0) = m(X0,sK2)", (("sK2", 0), (0, "sK2"), True)),
    ("  m( X0 , X1 )  =  X0  ", ((0, 1), 0, True)),
])
def test_parse_unit_accepts(text, want):
    assert T.parse_unit(text) == want


@pytest.mark.parametrize("text", [
    "$false",
    "~ ! [X0,X1] : X0 = X1",
    "? [X0,X1] : X0 != X1",
    "X0 = X1 | m(X0,X1) = X0",
    "sK0 != sK1 & m(sK2,sK3) != sK2",
    "(sK0 != sK1) | (X0 = X1)",
    "m(X0,X1)",
    "m(X0,X1) = ",
    "= X0",
    "p(X0)",
    "sK2(X0) = X0",
    "m(X0) = X0",
    "m(X0,X1,X2) = X0",
    "X0 = X1 = X2",
    "",
    "! [X0] :",
])
def test_parse_unit_rejects(text):
    assert T.parse_unit(text) is None


def test_has_skolem():
    assert T.has_skolem("sK0")
    assert T.has_skolem(((0, "sK3"), 1))
    assert not T.has_skolem(((0, 2), 1))
    assert not T.has_skolem(5)


# ------------------------------------------------------------------ proof_steps / refutation_core / proof_lemmas
def test_proof_steps_on_a_real_proof():
    steps = T.proof_steps(REAL)
    assert [s[0] for s in steps] == ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f30", "f37"]
    by = {s[0]: s for s in steps}
    assert by["f1"][2] == "file" and by["f1"][3] == []
    assert by["f3"][2] == "negated_conjecture" and by["f3"][3] == ["f2"]
    assert by["f5"][2] == "skolemize" and by["f5"][3] == ["f4"]          # the Skolem names in the rule text are no parents
    assert by["f5"][1] == "sK0 != sK1"
    assert by["f9"][2] == "superposition" and by["f9"][3] == ["f6", "f6"]
    assert by["f10"][3] == ["f9", "f6"]
    assert by["f37"][1] == "$false" and by["f37"][2] == "forward_subsumption_resolution" and by["f37"][3] == ["f30", "f10"]
    assert T.parse_unit(by["f6"][1]) == ((1, ((((1, 0), (1, 0))), (2, 2))), 0, True)
    assert T.parse_unit(by["f30"][1]) == ("sK0", 0, False)
    assert T.parse_unit(by["f3"][1]) is None and T.parse_unit(by["f4"][1]) is None


def test_proof_steps_takes_the_last_proof_and_ignores_noise():
    first = REAL.replace("f37", "f99")
    steps = T.proof_steps("% junk line\n" + first + "\n% another attempt\n" + REAL)
    assert steps[-1][0] == "f37" and len(steps) == 12
    assert T.proof_steps("") == []
    assert T.proof_steps("% SZS status Timeout for p\n") == []


def test_refutation_core_drops_unused_steps():
    steps = T.proof_steps(REAL)
    core = T.refutation_core(steps)
    names = [s[0] for s in core]
    assert names == ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f9", "f10", "f30", "f37"]      # f8 is not used
    assert core == [s for s in steps if s[0] != "f8"]                 # original order, records unchanged
    # without a $false step the list comes back unchanged
    no_false = [s for s in steps if s[1].strip() != "$false"]
    assert T.refutation_core(no_false) == no_false
    assert T.refutation_core([]) == []


def test_proof_lemmas_on_a_real_proof():
    lem = T.proof_lemmas(REAL)
    texts = [show_law(e) for e, _, _ in lem]
    # every derived Skolem-free positive unit, canonical, in proof order; inputs and negative clauses are left out
    assert texts == [show_law(canon((1, (0, 0)), (1, 1))), "x*y = z", "x = y"]
    assert [n for _, n, _ in lem] == ["f8", "f9", "f10"]
    assert all(r == "superposition" for _, _, r in lem)


def test_proof_lemmas_deduplicates_and_skips_skolem_units():
    extra = REAL.replace("fof(f30,plain,(", "fof(f20,plain,(\n  ( ! [X5,X6,X7] : (m(X6,X5) = X7) )),\n"
                         "  inference(superposition,[],[f9,f6])).\nfof(f21,plain,(\n  m(sK0,sK1) = sK0),\n"
                         "  inference(superposition,[],[f9,f6])).\nfof(f30,plain,(")
    assert [s[0] for s in T.proof_steps(extra)][-4:] == ["f20", "f21", "f30", "f37"]
    texts = [show_law(e) for e, _, _ in T.proof_lemmas(extra)]
    assert texts.count("x*y = z") == 1                                # f20 is a renaming of f9
    assert len(texts) == 3                                            # the Skolem unit f21 is not a lemma


def test_proof_lemmas_reproduce_the_stored_rows():
    """proof_rows.json was written by p8.provedata as [show_law(e) for e in proof_lemmas(proof)]: 40 rows spread
    over the file must be reproduced from the raw proofs."""
    sample = sample_with_proofs(40)
    assert len(sample) >= 30, "stored proofs not found for the sampled rows"
    bad = [r["law"] for r, proof in sample if [show_law(e) for e, _, _ in T.proof_lemmas(proof)] != r["lemmas"]]
    assert bad == []


def test_real_proofs_parse_completely():
    """on 40 stored proofs: every 'fof(' block becomes a step, parents always refer to earlier steps, the last step
    is $false, every derived step of the core is a unit clause, and the refutation core has exactly one
    negated-conjecture clause (the fact p8.tptp.proved_goal relies on)."""
    sample = sample_with_proofs(40)
    assert sample
    for r, proof in sample:
        steps = T.proof_steps(proof)
        k = proof.rfind("SZS output start Proof")
        assert len(steps) == proof[k:].count("\nfof("), r["law"]
        seen = set()
        for name, f, rule, parents in steps:
            assert all(p in seen for p in parents), (r["law"], name)
            seen.add(name)
        assert steps[-1][1].strip() == "$false"
        core = T.refutation_core(steps)
        negs = [s for s in core if s[2] == "cnf_transformation" and (T.parse_unit(s[1]) or (0, 0, True))[2] is False]
        assert len(negs) == 1, r["law"]
        pre = {"file", "negated_conjecture", "ennf_transformation", "skolemize", "rectify", "flattening"}
        for name, f, rule, parents in core:
            if rule not in pre and f.strip() != "$false":
                assert T.parse_unit(f) is not None, (r["law"], name, f)
        assert T.proved_goal(proof, []) == -1, r["law"]


# ------------------------------------------------------------------ proved_goal
def _fake(neg):
    """minimal proof text in Vampire's format whose core has the single negated-conjecture clause `neg`."""
    return ("% SZS output start Proof for p\n"
            "fof(f1,axiom,(\n  ! [X0,X1] : X0 = X1),\n  file('p.p','law')).\n"
            "fof(f6,plain,(\n  ( ! [X0,X1] : (X0 = X1) )),\n  inference(cnf_transformation,[],[f1])).\n"
            f"fof(f7,plain,(\n  {neg}),\n  inference(cnf_transformation,[],[f5])).\n"
            "fof(f9,plain,(\n  $false),\n  inference(subsumption_resolution,[],[f7,f6])).\n"
            "% SZS output end Proof for p\n")


def test_proved_goal_collapse_and_indices():
    g0, g1, g2 = parse_law("x*y = y*x"), parse_law("x*x = x"), parse_law("x*(y*z) = (x*y)*z")
    goals = [g0, g1, g2]
    assert T.proved_goal(REAL, goals) == -1
    assert T.proved_goal(_fake("sK0 != sK1"), goals) == -1
    assert T.proved_goal(_fake("m(sK2,sK3) != m(sK3,sK2)"), goals) == 0
    assert T.proved_goal(_fake("sK4 != m(sK4,sK4)"), goals) == 1           # the clause may be printed either way round
    assert T.proved_goal(_fake("m(sK4,sK4) != sK4"), goals) == 1
    assert T.proved_goal(_fake("m(sK5,m(sK6,sK7)) != m(m(sK5,sK6),sK7)"), goals) == 2
    assert T.proved_goal(_fake("m(m(sK5,sK6),sK7) != m(sK5,m(sK6,sK7))"), goals) == 2


def test_proved_goal_cannot_tell():
    g0, g1 = parse_law("x*y = y*x"), parse_law("x*x = x")
    # a negated clause that is no candidate
    assert T.proved_goal(_fake("m(sK2,sK3) != sK2"), [g0, g1]) is None
    # an instance with a repeated Skolem constant is not the negation of the universally closed candidate
    assert T.proved_goal(_fake("m(sK2,sK2) != m(sK2,sK2)"), [g0]) is None
    # no proof at all, and a text without a negated-conjecture clause
    assert T.proved_goal("", [g0]) is None
    assert T.proved_goal(_fake("m(X0,X1) = X0"), [g0]) is None


def test_proved_goal_ambiguous_with_x_eq_y_as_candidate():
    """x = y offered as a candidate lemma: its negation is also the negation of the collapse disjunct, so both fit and
    the collapse wins (B1 fix, 2026-11-16; it was None)."""
    assert T.proved_goal(_fake("sK0 != sK1"), [(0, 1)]) == -1
    assert T.proved_goal(_fake("sK0 != sK1"), [parse_law("x*y = y*x")]) == -1


def test_proved_goal_two_refutations_in_core_is_none():
    two = _fake("sK0 != sK1").replace("fof(f9,plain,(", "fof(f8,plain,(\n  m(sK2,sK3) != sK2),\n"
                                      "  inference(cnf_transformation,[],[f5])).\nfof(f9,plain,(") \
        .replace("[f7,f6]", "[f7,f8,f6]")
    assert T.proved_goal(two, [parse_law("x*y = x")]) is None


def test_proved_goal_same_equation_in_both_orientations():        # BUGS.md B1, fixed 2026-11-16
    a, b = parse_law("x*y = x"), parse_law("x = x*y")                # one equation, two canonical texts
    assert a != b
    assert T.proved_goal(_fake("m(sK0,sK1) != sK0"), [a, b]) in (0, 1)


def test_proved_goal_duplicate_candidate():                       # BUGS.md B1, fixed 2026-11-16
    a = parse_law("x*y = x")
    assert T.proved_goal(_fake("m(sK0,sK1) != sK0"), [a, a]) == 0


def test_proved_goal_on_real_multi_goal_refutations():
    """real Vampire refutations of 'W2 | W1 | x = y' (fixture): the answer is an index or -1, and it is the
    disjunct whose negation is the one negated-conjecture clause of the core."""
    if not FIX.exists():
        pytest.skip("fixture missing: run runs8/agents/tests/make_fixtures.py")
    n = 0
    for c in json.loads(FIX.read_text())["chains"]:
        m = c["multi"]
        if m["status"] != "Theorem":
            continue
        goals = [parse_law(g) for g in m["goals"]]
        g = T.proved_goal(m["proof"], goals)
        assert g in (-1, 0, 1), c["law"]
        core = T.refutation_core(T.proof_steps(m["proof"]))
        negs = [T.parse_unit(s[1]) for s in core if s[2] == "cnf_transformation" and T.parse_unit(s[1]) and not T.parse_unit(s[1])[2]]
        assert len(negs) == 1
        l, r, _ = negs[0]
        gl, gr = (0, 1) if g == -1 else goals[g]
        consts = sorted({t for t in _leaves(l) + _leaves(r)})
        assert all(isinstance(t, str) for t in consts)
        # replacing the Skolem constants by distinct variables gives the chosen disjunct up to renaming and symmetry
        back = {s: i for i, s in enumerate(consts)}
        ul, ur = _rename(l, back), _rename(r, back)
        assert show_law(canon(ul, ur)) in (show_law(canon(gl, gr)), show_law(canon(gr, gl))), c["law"]
        n += 1
    assert n >= 1


def _leaves(t):
    return [t] if not isinstance(t, tuple) else _leaves(t[0]) + _leaves(t[1])


def _rename(t, m):
    return m[t] if not isinstance(t, tuple) else (_rename(t[0], m), _rename(t[1], m))


# ------------------------------------------------------------------ strategies and prove_many (no prover started)
def test_clean_strategies_print_tptp_proofs():
    for name in ("D10", "LRS", "OTT", "DSC"):
        args = T.CLEAN[name]
        assert args[args.index("-p") + 1] == "tptp"
        assert args[args.index("-av") + 1] == "off"                   # no AVATAR: refutations stay unit chains
    assert set(("D10", "LRS")) <= set(T.CLEAN)


def test_prove_many_bookkeeping(monkeypatch, tmp_path):
    """prove_many with run_batch replaced: one job per (problem, strategy); the charged time is the sum over the
    strategies; the proof is that of the first strategy in the given order that succeeded."""
    seen = {}

    def fake_run_batch(jobs, out_path, workers=5, log=print):
        seen["jobs"], seen["workers"], seen["out"] = jobs, workers, out_path
        return {"a|D10": {"id": "a|D10", "status": "Timeout", "secs": 2.0},
                "a|LRS": {"id": "a|LRS", "status": "Theorem", "secs": 0.5, "proof": "LRS-proof"},
                "b|D10": {"id": "b|D10", "status": "Theorem", "secs": 0.25, "proof": "D10-proof"},
                "b|LRS": {"id": "b|LRS", "status": "Theorem", "secs": 0.75, "proof": "LRS-proof-b"},
                "c|D10": {"id": "c|D10", "status": "Timeout", "secs": 2.0}}                 # c|LRS is missing

    monkeypatch.setattr(T, "run_batch", fake_run_batch)
    out = T.prove_many({"a": "A", "b": "B", "c": "C"}, tmp_path / "x.jsonl", 2.0, ("D10", "LRS"), 2)
    assert [j["id"] for j in seen["jobs"]] == ["a|D10", "a|LRS", "b|D10", "b|LRS", "c|D10", "c|LRS"]
    assert all(j["timeout"] == 2.0 for j in seen["jobs"]) and seen["workers"] == 2
    assert seen["jobs"][0]["args"] == T.CLEAN["D10"] and seen["jobs"][1]["args"] == T.CLEAN["LRS"]
    assert out["a"] == {"status": "Theorem", "secs": 2.5, "strategy": "LRS", "proof": "LRS-proof", "first_secs": 0.5}
    assert out["b"] == {"status": "Theorem", "secs": 1.0, "strategy": "D10", "proof": "D10-proof", "first_secs": 0.25}
    assert out["c"] == {"status": "Timeout", "secs": 4.0}             # a missing record is charged the full timeout
