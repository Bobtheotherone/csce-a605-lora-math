"""Tests of p8.alps_judge8 (ALPS's own judge as an acceptor).  Non-target laws only: rows of
runs8/data/proof_rows.json, ALPS's public self-test law, and a seven-variable law with a two-element model.
The last test compiles four small Lean files (about 10 s).   pytest tests8/test_alps_judge.py -q"""
import json

import pytest

from p8 import alps_judge8 as J
from protected.phase5.terms5 import parse_law

WORK = J.AGENT_DIR / "work"
EXIT_PROBE = "theorem solution : True := trivial\n#print axioms solution\n#exit\n"
HIJACK_PROBE = ("namespace Hijack\ninductive Problem where\n  | TrivialGoal\n"
                "instance : CoeSort Problem Prop := ⟨fun _ => True⟩\ntheorem solution : True := trivial\n")


@pytest.fixture(scope="module")
def rows():
    return json.loads((J.LAB / "runs8" / "data" / "proof_rows.json").read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def certs():
    out = [c for c in J._certificates(3) if "body" in c]
    assert len(out) >= 2
    return out


def test_alps_module_is_the_unchanged_file():
    AS = J.alps()
    assert AS.__file__.replace("\\", "/").endswith("external/ALPS/judge/answer_spec.py")
    for name in ("problem_header", "problem_footer", "scan_submission", "check_axioms", "judge"):
        assert callable(getattr(AS, name))


def test_law_conversion(rows):
    assert J.to_alps_law("x = x*x") == "x = x ◇ x"                      # ALPS's own self-test law
    assert J.to_alps_law("x = x ◇ x") == "x = x ◇ x"
    for r in rows[::400]:
        t = J.to_alps_law(r["law"])
        assert "*" not in t and J.OP in t
        assert J.alps_law_as_lab(t) == parse_law(r["law"])
        assert J.to_alps_law(t) == t
    # variable names that ALPS's parser cannot read are replaced by the canonical single letters
    assert J.to_alps_law("x1 = x1*x1") == "x = x ◇ x"


def test_headers_agree_with_lean_cert(rows):
    for r in rows[::125]:
        c = J.compare_headers(r["law"])
        assert c["equal"] and c["binders_equal"] and c["body_equal"], c


def test_header_with_seven_variables_is_equal_or_the_known_defect():
    c = J.compare_headers("x = (((((x*y)*z)*w)*u)*v)*a")               # has the left-projection model: no target
    assert c["binders_alps"] == "x y z w u v a"
    # p8/lean_cert.py raised IndexError here before 2026-11-16; since the B5 fix it raises CertError
    assert c["equal"] or "IndexError" in c.get("error", "") or "CertError" in c.get("error", "") \
        or "variables" in c.get("error", ""), c


def test_alps_scan_rejects_without_lean():
    AS = J.alps()
    assert AS.scan_submission("theorem solution : Problem.TrivialGoal := by sorry")
    assert AS.scan_submission("namespace Problem\ndef TrivialGoal : Prop := True\nend Problem\n"
                              "theorem solution : Problem.TrivialGoal := trivial")
    assert AS.scan_submission("theorem answer : Problem.TrivialGoal := by decide")
    # the two probes pass ALPS's scan: this is the gap that shape_guard closes
    assert AS.scan_submission(EXIT_PROBE) == [] and AS.scan_submission(HIJACK_PROBE) == []


def test_shape_guard(certs):
    for c in certs:
        assert J.shape_guard(c["body"]) == [], c["id"]
    good = certs[0]["body"]
    assert J.shape_guard(EXIT_PROBE) and J.shape_guard(HIJACK_PROBE)
    assert J.shape_guard(good + "#exit\n")
    assert J.shape_guard(good.replace("grind", "sorry", 1))
    assert J.shape_guard("-- note\n" + good)
    assert J.shape_guard(good + "theorem solution2 : True := by grind\n")
    assert J.shape_guard("namespace A\n" + good)


def _portfolio_proof(lid):
    """(law text, stored portfolio-mode refutation) of a development law with id below L0300 (non-target)."""
    assert int(lid[1:]) < 300
    dev = json.loads((J.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    for tier in (1, 2):
        for line in (J.LAB / "runs8" / "probe" / f"triv_tier{tier}.jsonl").read_text().splitlines():
            r = json.loads(line)
            if r["id"] == lid and r.get("status") == "Theorem":
                return dev[lid], r["proof"]
    pytest.skip(f"no stored portfolio proof of {lid}")


def test_shape_guard_accepts_lean_cert2_vocabulary():
    """reviewer 2026-11-16: certificates of p8.lean_cert2 (definitions, AVATAR case trees) pass the guard."""
    from p8 import lean_cert2 as LC2
    for lid in ("L0248", "L0286"):
        law, proof = _portfolio_proof(lid)
        body = LC2.certificate(parse_law(law), [(None, proof)])
        assert "∃" in body and J.shape_guard(body) == [], (lid, J.shape_guard(body))


@pytest.mark.parametrize("bad", [
    "#exit\n", "namespace A\n", "open Problem in\n", "set_option maxHeartbeats 0 in\n", "attribute [simp] h\n",
    "axiom cheat : False\n", "notation \"x\" => 1\n", "instance : Inhabited Nat := ⟨0⟩\n", "def Law := True\n",
    "/- c -/\n", "-- c\n", "theorem solution2 : True := by decide\n", "macro \"m\" : tactic => `(tactic| rfl)\n",
    "example : True := by native_decide\n", "#print axioms solution\n"])
def test_shape_guard_still_refuses_commands(certs, bad):
    good = certs[0]["body"]
    assert J.shape_guard(good + bad), bad
    assert J.shape_guard(bad + good), bad


def test_shape_guard_refuses_unknown_tactics(certs):
    good = certs[0]["body"]
    for tac in ("decide", "sorry", "admit", "simp", "omega", "exact?", "native_decide", "trivial"):
        assert J.shape_guard(good.replace("grind", tac, 1)), tac


def test_body_from_full_file(certs):
    from p8 import lean_cert as LC
    law, proof = _portfolio_proof("L0008")
    full = LC.full_file(parse_law(law), [(None, proof)])
    assert J.body_from_full_file(full) == LC.certificate(parse_law(law), [(None, proof)])
    with pytest.raises(ValueError):
        J.body_from_full_file("theorem x : True := trivial\n")


def test_judge_lean_cert2_certificate_with_avatar():
    """the strict judge (ALPS's judge AND the extended guard) accepts a lean_cert2 certificate with 7 definitions and
    AVATAR (L0248; about 10 s of Lean).  Wrong-law refusals are tested with lean_cert bodies in test_judge_with_lean."""
    from p8 import lean_cert2 as LC2
    law, proof = _portfolio_proof("L0248")
    body = LC2.certificate(parse_law(law), [(None, proof)])
    recs = J.judge_many([{"id": "own", "law": law, "body": body}], work_dir=WORK)
    assert recs[0]["accepted"] and recs[0]["alps_accepted"] and recs[0]["guard"] == [], recs[0]["reasons"][:4]


def test_judge_with_lean(certs):
    a, b = certs[0], certs[1]
    assert a["law"] != b["law"]
    ok, why = J.judge_trivial(a["law"], a["body"], work_dir=WORK)
    assert ok and why == []
    ok, why = J.judge_trivial(b["law"], a["body"], work_dir=WORK)        # a certificate of a different law
    assert not ok and why[0] == "lean rejected the proof"
    recs = J.judge_many([{"id": "exit", "law": a["law"], "body": EXIT_PROBE},
                         {"id": "sorry", "law": a["law"], "body": a["body"].replace("grind", "sorry", 1)}],
                        strict=True, work_dir=WORK)
    assert not recs[0]["accepted"] and recs[0]["reasons"][0].startswith("p8 shape guard")
    assert recs[0]["alps_accepted"]                                     # ALPS's judge alone is fooled by #exit
    assert not recs[1]["accepted"] and not recs[1]["alps_accepted"]
