"""Tests of p8/lean_cert2.py (general Vampire-proof -> Lean translation).  The Lean kernel is the acceptor: the
end-to-end tests compile the generated file and check the axioms line.  No GPU, no Vampire call, about 10 s."""
import json
import re
import subprocess
from pathlib import Path

import pytest

from p8 import lean_cert2 as LC
from protected.phase5.terms5 import parse_law

ROOT = Path(__file__).resolve().parents[1]
LEAN = Path("C:/Users/dimen/.elan/bin/lean.exe")
OUT = ROOT / "runs8/agents/lean-general/pytest"
OKAX = {"propext", "Classical.choice", "Quot.sound"}

# hand-written proof in Vampire's output format for the law x = y*y: a CONSTANT definition (sF2 = m(sK0,sK0)),
# reorient_equations, superposition through the new constant
CONST_DEF = """% SZS output start Proof for p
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
fof(f8,definition,(
  sF2 = m(sK0,sK0)),
  introduced(definition,[new_symbols(definition,[sF2])],[function_definition])).
fof(f9,plain,(
  m(sK0,sK0) = sF2),
  inference(reorient_equations,[],[f8])).
fof(f10,plain,(
  ( ! [X0] : (sF2 = X0) )),
  inference(superposition,[],[f9,f6])).
fof(f11,plain,(
  sF2 != sK1),
  inference(superposition,[],[f7,f10])).
fof(f12,plain,(
  $false),
  inference(forward_subsumption_resolution,[],[f11,f10])).
% SZS output end Proof for p
"""

# the same refutation with an AVATAR wrapper around the ground negated conjecture, and a function definition
# that is folded into the axiom
AVATAR = """% SZS output start Proof for p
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
fof(f8,definition,(
  ( ! [X1] : (sF2(X1) = m(X1,X1)) )),
  introduced(definition,[new_symbols(definition,[sF2])],[function_definition])).
fof(f9,plain,(
  ( ! [X1] : (m(X1,X1) = sF2(X1)) )),
  inference(reorient_equations,[],[f8])).
fof(f10,plain,(
  ( ! [X0,X1] : (sF2(X1) = X0) )),
  inference(definition_folding,[],[f6,f9])).
fof(f12,definition,(
  spl3_1 <=> sK0 = sK1),
  introduced(definition,[new_symbols(definition,[spl3_1])],[avatar_definition])).
fof(f14,plain,(
  sK0 != sK1 | spl3_1),
  inference(avatar_component_clause,[],[f12])).
fof(f15,plain,(
  ~spl3_1),
  inference(avatar_split_clause,[],[f7,f12])).
fof(f16,plain,(
  ( ! [X0,X1] : (X0 = X1) )),
  inference(superposition,[],[f10,f10])).
fof(f17,plain,(
  ( ! [X0] : (sK0 != X0) ) | spl3_1),
  inference(superposition,[],[f14,f16])).
fof(f18,plain,(
  $false | spl3_1),
  inference(forward_subsumption_resolution,[],[f17,f16])).
fof(f19,plain,(
  spl3_1),
  inference(avatar_contradiction_clause,[],[f18])).
cnf(s1, plain, ~spl3_1, inference(sat_conversion,[],[f15])).
cnf(s3, plain, spl3_1, inference(sat_conversion,[],[f19])).
cnf(s4, plain, $false, inference(rat,[],[s1,s3])).
fof(f20,plain,(
  $false),
  inference(avatar_sat_refutation,[],[s4])).
% SZS output end Proof for p
"""


# two split names, one of them a QUANTIFIED unit component, and a three-clause propositional refutation
AVATAR2 = AVATAR[:AVATAR.index("fof(f16,plain")] + """fof(f11,plain,(
  ( ! [X0] : (sF2(X0) = sK0) )),
  inference(superposition,[],[f10,f10])).
fof(f21,definition,(
  spl3_2 <=> ! [X0] : sF2(X0) = sK0),
  introduced(definition,[new_symbols(definition,[spl3_2])],[avatar_definition])).
fof(f22,plain,(
  ( ! [X0] : (sF2(X0) = sK0) ) | ~spl3_2),
  inference(avatar_component_clause,[],[f21])).
fof(f23,plain,(
  spl3_2),
  inference(avatar_split_clause,[],[f11,f21])).
fof(f24,plain,(
  ( ! [X0] : (sK0 = X0) ) | ~spl3_2),
  inference(superposition,[],[f22,f10])).
fof(f25,plain,(
  $false | ~spl3_2 | spl3_1),
  inference(forward_subsumption_resolution,[],[f14,f24])).
fof(f26,plain,(
  ~spl3_2 | spl3_1),
  inference(avatar_contradiction_clause,[],[f25])).
cnf(s1, plain, spl3_2, inference(sat_conversion,[],[f23])).
cnf(s2, plain, ~spl3_1, inference(sat_conversion,[],[f15])).
cnf(s3, plain, ~spl3_2 | spl3_1, inference(sat_conversion,[],[f26])).
cnf(s4, plain, spl3_1, inference(rat,[],[s3,s1])).
cnf(s5, plain, $false, inference(rat,[],[s4,s2])).
fof(f27,plain,(
  $false),
  inference(avatar_sat_refutation,[],[s5])).
% SZS output end Proof for p
"""


def lean_ok(name, text):
    """compile with Lean 4.35; True iff exit 0, no 'error', and '#print axioms solution' names only standard axioms."""
    OUT.mkdir(parents=True, exist_ok=True)
    p = OUT / f"{name}.lean"
    p.write_text(text, encoding="utf-8")
    r = subprocess.run([str(LEAN), "+leanprover/lean4:v4.35.0", str(p)], capture_output=True, text=True, timeout=110)
    out = (r.stdout or "") + (r.stderr or "")
    m = re.search(r"'solution' depends on axioms: \[(.*?)\]", out, re.DOTALL)
    none = "'solution' does not depend on any axioms" in out
    axs = [a.strip() for a in m.group(1).replace("\n", " ").split(",")] if m else ([] if none else None)
    return r.returncode == 0 and "error" not in out and axs is not None and set(axs) <= OKAX, out


needs_lean = pytest.mark.skipif(not LEAN.exists(), reason="lean not installed")


def test_symbols_are_not_confused():
    m = ("m", 0, 1)
    assert LC.unify(m, ("sF3", 2, 3)) is None                      # same arity, different symbol
    assert LC.unify(m, ("sF4", 2, 3, 4)) is None
    assert LC.unify("sK0", ("sK0",)) is None                        # a constant is not a nullary application tuple
    assert LC.unify("sK0", "sK1") is None
    assert LC.match(m, ("sF3", "a", "b"), {}) is None
    s = LC.unify(("sF3", 0, ("m", 1, 1)), ("sF3", ("m", 2, 2), 3))
    assert s is not None and LC.subst(("sF3", 0, ("m", 1, 1)), s) == LC.subst(("sF3", ("m", 2, 2), 3), s)
    assert LC.unify(0, ("m", 0, 1)) is None                         # occurs check
    assert LC.match(("m", 0, 0), ("m", "a", "b"), {}) is None      # non-linear pattern
    assert LC.match(("m", 0, 0), ("m", 5, 5), {}) == {0: 5}


def test_term_and_clause_parser():
    assert LC.parse_term("sF7(X1,m(X0,sK0),sF5)")[0] == ("sF7", 1, ("m", 0, "sK0"), "sF5")
    assert LC.parse_clause("( ! [X0] : (sK0 != X0) ) | spl8_1") == (("sK0", 0, False), [("spl8_1", True)])
    assert LC.parse_clause("$false | ~spl8_1 | spl2_3") == (None, [("spl8_1", False), ("spl2_3", True)])
    assert LC.parse_clause("~ ! [X0,X1] : X0 = X1") is None
    assert LC.parse_clause("? [X0,X1] : X0 != X1") is None
    assert LC.lean_term(("sF7", 1, ("m", 0, "sK0"), "sF5")) == "(sF7 X1 (op X0 sK0) sF5)"


def test_proof_steps_reads_sat_lines():
    steps = LC.proof_steps(AVATAR)
    names = [s[0] for s in steps]
    assert "s1" in names and "s4" in names and names[-1] == "f20"
    core = {s[0] for s in LC.refutation_core(steps)}
    assert {"f15", "f19", "f18", "f8", "f12", "s1", "s3"} <= core
    assert dict((s[0], s[2]) for s in steps)["f8"] == "introduced"
    ft = LC.features(AVATAR)
    assert ft["definitions"] == 1 and ft["splits"] == 1 and ft["avatar"] is True
    assert LC.features(CONST_DEF) == {"steps": 12, "definitions": 1, "splits": 0, "avatar": False,
                                      "rules": LC.features(CONST_DEF)["rules"]}


def test_same_exception_type_as_lean_cert():
    from p8 import lean_cert
    assert LC.CertError is lean_cert.CertError


def test_non_unit_component_raises_avatar():
    bad = AVATAR.replace("sK0 != sK1 | spl3_1),", "sK0 != sK1 | sK1 != sK0 | spl3_1),")
    with pytest.raises(LC.CertError) as e:
        LC.full_file(parse_law("x = y*y"), [(None, bad)])
    assert str(e.value).startswith("avatar")


def test_unfold_collects_definition_instances():
    d1 = LC.Clause("f8", ("sF2", 0), ("m", 0, 0), True)
    d2 = LC.Clause("f10", ("sF3", 0, 1), ("m", ("sF2", 0), 1), True)
    defs = {"sF2": (d1, [0], ("m", 0, 0)), "sF3": (d2, [0, 1], ("m", ("sF2", 0), 1))}
    acc = []
    assert LC.unfold(("sF3", "a", 7), defs, acc) == ("m", ("m", "a", "a"), 7)
    assert [(c.name, s) for c, s in acc] == [("f10", {0: "a", 1: 7}), ("f8", {0: "a"})]


def test_header_equals_alps_header_also_with_seven_variables():
    """reviewer 2026-11-16: p8.lean_cert.problem_header raises IndexError for seven variables ('xyzwuv'); the copy in
    lean_cert2 uses terms5.NAMES and must equal ALPS's own header (comments and blanks aside)."""
    from p8 import alps_judge8 as J
    AS = J.alps()
    for text in ("x = (((((x*y)*z)*w)*u)*v)*a", "x = y*(x*z)", "x = ((((((((x*y)*z)*w)*u)*v)*a)*b)*c)*d"):
        ours = J.norm_lean(LC.problem_header(parse_law(text)))
        theirs = J.norm_lean(AS.problem_header(J.to_alps_law(text)))
        assert ours == theirs, text


@needs_lean
def test_constant_definition_compiles():
    txt = LC.full_file(parse_law("x = y*y"), [(None, CONST_DEF)])
    assert "have ⟨sF2, f8⟩ : ∃ sF2 : M, sF2 = (op sK0 sK0) := ⟨(op sK0 sK0), rfl⟩" in txt
    ok, out = lean_ok("const_def", txt)
    assert ok, out[:800]


@needs_lean
def test_avatar_and_function_definition_compile():
    txt = LC.full_file(parse_law("x = y*y"), [(None, AVATAR)])
    assert "∃ sF2 : M → M" in txt and "Classical.em (sK0 = sK1)" in txt
    ok, out = lean_ok("avatar_def", txt)
    assert ok, out[:800]


@needs_lean
def test_avatar_quantified_component_and_sat_tree_compile():
    txt = LC.full_file(parse_law("x = y*y"), [(None, AVATAR2)])
    assert "(∀ X0 : M, (sF2 X0) = sK0)" in txt and txt.count("Classical.em") == 2
    ok, out = lean_ok("avatar2", txt)
    assert ok, out[:800]


@needs_lean
def test_wrong_proof_is_rejected_by_lean():
    """the generator is untrusted: a refutation of another law must not compile against this law's statement."""
    try:
        txt = LC.full_file(parse_law("x = (y*y)*x"), [(None, CONST_DEF)])
    except LC.CertError:
        return
    ok, _ = lean_ok("wrong_law", txt)
    assert not ok


@needs_lean
def test_real_portfolio_proof_with_definitions_and_avatar():
    """L0248 (a development law, id below L0300): 7 function definitions, definition folding, AVATAR."""
    dev = ROOT / "runs8/sets/dev.json"
    src = ROOT / "runs8/probe/triv_tier1.jsonl"
    if not dev.exists() or not src.exists():
        pytest.skip("probe data not present")
    law = json.loads(dev.read_text())["laws"]["L0248"]
    rec = next((r for r in map(json.loads, src.read_text().splitlines()) if r["id"] == "L0248"), None)
    if rec is None or rec.get("status") != "Theorem":
        pytest.skip("no stored proof of L0248")
    txt = LC.full_file(parse_law(law), [(None, rec["proof"])])
    ok, out = lean_ok("L0248", txt)
    assert ok, out[:800]
