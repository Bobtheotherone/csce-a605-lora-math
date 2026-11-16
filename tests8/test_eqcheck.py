"""Tests of p8.eqcheck, the independent checker of collapse chains (written by the reviewer, 2026-11-16).
Pure Python, no prover, no Lean, a few seconds.  Non-target data only: stored clean proofs of runs8/data
(prove_clean_t5.jsonl, laws from proof_rows.json), the builder's three-link chains on training laws
(runs8/agents/eqcheck/chain_states.json, made with p8.chain.legs) and portfolio proofs of development laws with ids
below L0300 (runs8/probe/triv_tier1/2.jsonl)."""
import ast
import hashlib
import json
import random
from pathlib import Path

import pytest

from p8 import eqcheck as E
from p8.tptp import proof_steps

LAB = Path(__file__).resolve().parents[1]

# a hand-written refutation in Vampire's TPTP format: x = y*y |- x = y  (two superpositions, then resolution)
TOY = """% SZS output start Proof for p
fof(f1,axiom,(
  ! [X0,X1] : X0 = m(X1,X1)),
  file('p.p','law')).
fof(f2,conjecture,(
  ! [X0,X1] : X0 = X1),
  file('p.p','goal')).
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
  ( ! [X0,X1] : (m(X1,X1) = X0) )),
  inference(cnf_transformation,[],[f1])).
fof(f7,plain,(
  sK0 != sK1),
  inference(cnf_transformation,[],[f5])).
fof(f8,plain,(
  ( ! [X0,X1] : (X0 = X1) )),
  inference(superposition,[],[f6,f6])).
fof(f9,plain,(
  $false),
  inference(resolution,[],[f7,f8])).
% SZS output end Proof for p
"""


def _clean(n, seed=7):
    rows = json.loads((LAB / "runs8/data/proof_rows.json").read_text(encoding="utf-8"))
    law_of = {"P" + hashlib.sha1(r["law"].encode()).hexdigest()[:12]: r["law"] for r in rows}
    recs = []
    with open(LAB / "runs8/data/prove_clean_t5.jsonl", encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if r.get("status") == "Theorem" and r.get("proof") and r["id"].split("|")[0] in law_of:
                recs.append((law_of[r["id"].split("|")[0]], r["proof"], r["id"]))
    random.Random(seed).shuffle(recs)
    return recs[:n], sorted(set(law_of.values()))


@pytest.fixture(scope="module")
def clean():
    return _clean(60)


def test_independent_of_the_lean_generator_and_of_phase5():
    """INVARIANTS A2: no code shared with p8.lean_cert, protected.phase5 (terms / rewriting), Lean or Vampire."""
    tree = ast.parse((LAB / "p8/eqcheck.py").read_text(encoding="utf-8"))
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported |= {a.name for a in node.names}
        elif isinstance(node, ast.ImportFrom):
            imported.add(node.module + ":" + ",".join(a.name for a in node.names))
    assert imported <= {"__future__:annotations", "json", "re", "sys", "p8.tptp:proof_steps"}, imported


def test_parsers():
    assert E.parse_clause("( ! [X0,X1] : (m(X1,X1) = X0) )") == (True, ("X1", "X1"), "X0")
    assert E.parse_clause("sK0 != m(sK1,sK0)") == (False, "sK0", ("sK1", "sK0"))
    assert E.parse_clause("$false") == ("F",)
    for bad in ("X0 = X1", "sK0 = sK1 | sK1 = sK0", "~ ! [X0] : X0 = X0", "? [X0] : X0 != sK0",
                "! [X0] : sF2(X0) = X0", "! [X0] : (X0 = m(X0,X0) & X0 = X0)"):
        with pytest.raises(E.Reject):
            E.parse_clause(bad)
    assert E.parse_eq("x*y = (y*x)*x") == (("Vx", "Vy"), (("Vy", "Vx"), "Vx"))
    assert E.parse_eq("x = y ◇ (x ◇ z)") == ("Vx", ("Vy", ("Vx", "Vz")))
    assert E.parse_eq(None) == ("Vx", "Vy")
    assert E.parse_eq([0, [1, 1]]) == ("V0", ("V1", "V1"))


def test_congruence_closure():
    assert E.entails([("a", "b")], (("a", "c"), ("b", "c")))
    assert E.entails([("a", "b"), ("b", "c")], ("c", "a"))
    assert not E.entails([("a", "b")], ("a", "c"))
    assert not E.entails([(("a", "a"), "a")], ("a", "b"))
    # variables are read as constants: X0 = m(X1,X1) does not give X0 = X1 without instantiation
    assert not E.entails([("X0", ("X1", "X1"))], ("X0", "X1"))


def test_toy_proof_and_its_corruptions():
    assert E.check_chain("x = y*y", [(None, TOY)])["ok"]
    bad = {
        "wrong law": ("x = y*x", TOY),
        "merged skolem constants": ("x = y*y", TOY.replace("sK1", "sK0")),
        "conclusion that does not follow": ("x = y*y", TOY.replace("( ! [X0,X1] : (X0 = X1) )),\n  inference(super",
                                                                     "( ! [X0,X1] : (X0 = m(X1,X0)) )),\n  inference(super")),
        "goal is a lemma, not x = y": ("x = y*y", TOY),
        "inference without parents": ("x = y*y", TOY.replace("inference(superposition,[],[f6,f6])",
                                                             "inference(superposition,[],[])")),
        "forward reference": ("x = y*y", TOY.replace("[f6,f6]", "[f6,f9]")),
    }
    for what, (law, proof) in bad.items():
        chain = [("x*x = x", proof), (None, proof)] if what.startswith("goal") else [(None, proof)]
        assert not E.check_chain(law, chain)["ok"], what


def test_stored_clean_proofs_accepted(clean):
    recs, _ = clean
    res = [E.check_chain(law, [(None, proof)]) for law, proof, _ in recs]
    assert sum(r["ok"] for r in res) == len(recs), [(recs[k][2], r["fail"]) for k, r in enumerate(res) if not r["ok"]]


def test_invalid_mutants_rejected(clean):
    """mutants that are invalid by construction: another stated law; merged Skolem constants of the negated goal."""
    recs, laws = clean
    rng = random.Random(11)
    for law, proof, pid in recs[:40]:
        other = rng.choice([w for w in laws if w != law])
        assert not E.check_chain(other, [(None, proof)])["ok"], (pid, other)
        if "sK0 != sK1" in proof:
            assert not E.check_chain(law, [(None, proof.replace("sK1", "sK0"))])["ok"], pid


def test_step_list_form_and_wrong_conclusion(clean):
    """check_leg also takes the parsed step list; wrapping the right side of a derived equation is refused."""
    recs, _ = clean
    n = 0
    for law, proof, pid in recs[:30]:
        steps = [list(s) for s in proof_steps(proof)]
        assert E.check_leg([law], None, [tuple(s) for s in steps])["ok"], pid
        ks = [k for k, s in enumerate(steps) if s[2] not in E.PRE and s[1].strip() != "$false"
              and E.parse_clause(s[1])[0] is True]
        if not ks:
            continue
        k = ks[-1]
        c = E.parse_clause(steps[k][1])

        def pr(t):
            return t if isinstance(t, str) else f"m({pr(t[0])},{pr(t[1])})"
        vs = sorted(E.tvars(c[1]) | E.tvars(c[2]))
        q = f"! [{','.join(vs)}] : " if vs else ""
        steps[k][1] = f"{q}({pr(c[1])} = m({pr(c[2])},{pr(c[2])}))"
        v = E.check_leg([law], None, [tuple(s) for s in steps])
        assert not v["ok"], pid
        assert v["fail"]["step"] == steps[k][0] or v["fail"]["step"] is not None
        n += 1
    assert n >= 20


def test_chains_from_chain_legs():
    """the builder's 24 three-link chains (p8.chain.legs on training laws): accepted; three controls refused."""
    st = json.loads((LAB / "runs8/agents/eqcheck/chain_states.json").read_text(encoding="utf-8"))
    solved = [s for s in st.values() if s["solved"]]
    assert len(solved) >= 20
    for s in solved:
        chain = [(g, p) for g, p in s["proofs"]]
        assert len(chain) >= 2
        assert E.check_chain(s["law"], chain)["ok"]
        assert not E.check_chain(s["law"], chain[1:])["ok"]                 # a lemma used before it is proved
        assert not E.check_chain(s["law"], chain[:-1])["ok"]                # no x = y link
        goals = [g for g, _ in chain if g is not None]
        if len(goals) >= 2 and goals[0] != goals[1]:
            assert not E.check_chain(s["law"], [(goals[1], chain[0][1])] + chain[1:])["ok"]   # wrong stated goal


def test_portfolio_proofs_plain_accepted_avatar_refused():
    dev = json.loads((LAB / "runs8/sets/dev.json").read_text())["laws"]
    seen, ok, refused = set(), 0, []
    for tier in (1, 2):
        for line in (LAB / f"runs8/probe/triv_tier{tier}.jsonl").read_text().splitlines():
            r = json.loads(line)
            if r.get("status") != "Theorem" or int(r["id"][1:]) >= 300 or r["id"] in seen:
                continue
            seen.add(r["id"])
            v = E.check_chain(dev[r["id"]], [(None, r["proof"])])
            if v["ok"]:
                ok += 1
            else:
                refused.append(r["id"])
                assert "avatar" in r["proof"] or "definition" in r["proof"], r["id"]
    assert ok >= 30 and set(refused) <= {"L0248", "L0286"}
