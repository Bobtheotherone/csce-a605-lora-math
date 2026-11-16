"""Tests of p8.lean_cert: re-derivation of Vampire's unit inferences and the Lean certificate text, plus an
end-to-end compile with core Lean (no Mathlib).

Data: stored clean proofs of non-target laws (runs8/data/proof_rows.json, prove_clean_t5.jsonl) and the fixture
runs8/agents/tests/fixtures/chain3.json (real 3-link chains, made by runs8/agents/tests/make_fixtures.py).
Lean files and the compile results are written to runs8/agents/tests/lean/ (results.json).
Set P8_SKIP_LEAN=1 to skip the compile tests."""
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import time
from pathlib import Path

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import lean_cert as LC
from p8 import tptp as T

LAB = Path(__file__).resolve().parents[1]
DATA = LAB / "runs8" / "data"
OUT = LAB / "runs8" / "agents" / "tests"
FIX = OUT / "fixtures" / "chain3.json"
LEAN = Path("C:/Users/dimen/.elan/bin/lean.exe")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
_c = {}

# the stored refutation P96fabd1972ff|D10 of prove_clean_t5.jsonl (proof block only), a non-target law
REAL_LAW = "x = y*(((y*x)*(y*x))*(z*z))"
REAL = """% SZS output start Proof for p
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
"""


def C(name, l, r, pos=True):
    return LC.Clause(name, l, r, pos)


def rows_by_sha():
    if "rows" not in _c:
        rows = json.loads((DATA / "proof_rows.json").read_text())
        _c["rows"] = sorted(rows, key=lambda r: hashlib.sha1(r["law"].encode()).hexdigest())
    return _c["rows"]


def row_id(r):
    return "P" + hashlib.sha1(r["law"].encode()).hexdigest()[:12] + "|" + r["strategy"]


def stored_proofs():
    """{id: proof} for the rows the tests below use (one pass over prove_clean_t5.jsonl)."""
    if "proofs" not in _c:
        wanted = {row_id(r) for r in five_rows()} | {row_id(r) for r in forty_rows()}
        out = {}
        with open(DATA / "prove_clean_t5.jsonl", encoding="utf-8") as f:
            for line in f:
                rec = json.loads(line)
                if rec["id"] in wanted and rec.get("status") == "Theorem":
                    out[rec["id"]] = rec["proof"]
        _c["proofs"] = out
    return _c["proofs"]


def five_rows():
    """the first five rows in sha1 order whose proof has 2 to 10 lemmas (fixed before any compile)."""
    return [r for r in rows_by_sha() if 2 <= len(r["lemmas"]) <= 10][:5]


def forty_rows():
    rows = rows_by_sha()
    return rows[::max(1, len(rows) // 40)][:40]


def chains():
    if not FIX.exists():
        pytest.skip("fixture missing: run runs8/agents/tests/make_fixtures.py")
    out = [c for c in json.loads(FIX.read_text())["chains"] if all(l["status"] == "Theorem" for l in c["links"])]
    if not out:
        pytest.skip("no complete chain in the fixture")
    return out


def chain_of(c):
    return [(parse_law(c["w1"]), c["links"][0]["proof"]), (parse_law(c["w2"]), c["links"][1]["proof"]),
            (None, c["links"][2]["proof"])]


# ------------------------------------------------------------------ term helpers
def test_term_helpers():
    t = ((0, "sK0"), (1, 0))
    assert LC.tvars(t) == {0, 1} and LC.tvars("sK0") == set()
    assert LC.lean_term(t) == "(op (op X0 sK0) (op X1 X0))" and LC.lean_term(7) == "X7" and LC.lean_term("sK3") == "sK3"
    assert LC.shift(t, 10) == ((10, "sK0"), (11, 10))
    assert list(LC.positions(t)) == [(), (0,), (0, 1), (1,)]          # variables are no rewrite positions
    assert LC.at(t, (0, 1)) == "sK0" and LC.at(t, ()) == t
    assert LC.put(t, (1,), 5) == ((0, "sK0"), 5) and LC.put(t, (), 5) == 5 and LC.put(t, (0, 0), 9) == ((9, "sK0"), (1, 0))
    assert LC.replace_all(((0, 0), ((0, 0), 1)), (0, 0), 2) == (2, (2, 1))
    assert LC.replace_all((0, 1), (0, 1), "sK0") == "sK0" and LC.replace_all(3, (0, 1), 2) == 3


def test_clause_text():
    c = C("f9", (1, 0), 2)
    assert c.vars == [0, 1, 2]
    assert c.stmt() == "∀ X0 X1 X2 : M, (op X1 X0) = X2"
    assert c.inst({0: "sK0", 1: (3, "sK1")}, 7) == "(f9 sK0 (op X3 sK1) X7)"       # a missing variable -> the default
    n = C("f7", "sK0", "sK1", False)
    assert n.vars == [] and n.stmt() == "sK0 ≠ sK1" and n.inst({}, 0) == "f7"
    assert C("g", (0, 0), "sK2", False).stmt() == "∀ X0 : M, (op X0 X0) ≠ sK2"


# ------------------------------------------------------------------ explain: hand-built inferences
def test_explain_instance_of_one_parent():
    c = C("a", (0, 1), 0)
    assert LC.explain([c], ((2, 3), 2, True)) == [(c, {0: 2, 1: 3})]
    assert LC.explain([c], (5, (5, 7), True)) == [(c, {0: 5, 1: 7})]                 # printed the other way round
    assert LC.explain([c], ((("sK0", 4), "sK1"), ("sK0", 4), True)) == [(c, {0: ("sK0", 4), 1: "sK1"})]
    assert LC.explain([c], ((2, 3), 2, False)) is None                              # wrong sign
    assert LC.explain([c], ((2, 3), 3, True)) is None                               # not an instance
    n = C("n", ("sK0", 0), 0, False)
    assert LC.explain([n], (("sK0", 4), 4, False)) == [(n, {0: 4})]


def test_explain_superposition():
    """left projection x*y = x rewrites inside associativity: (x*y)*z = x*(y*z)  gives  x*z = x*(y*z)."""
    proj = C("f1", (0, 1), 0)
    assoc = C("f2", ((0, 1), 2), (0, (1, 2)))
    concl = ((5, 6), (5, (7, 6)), True)
    want = [(proj, {0: 5, 1: 7}), (assoc, {0: 5, 1: 7, 2: 6})]
    assert LC.explain([proj, assoc], concl) == want
    assert LC.explain([assoc, proj], concl) == want                                 # the parent order does not matter
    assert LC.explain([proj, assoc], ((5, 6), (6, 5), True)) is None                # no single step gives this


def test_explain_demodulation():
    """x*x = x simplifies (x*x)*y = y*x to x*y = y*x."""
    idem = C("f1", (0, 0), 0)
    big = C("f2", ((0, 0), 1), (1, 0))
    assert LC.explain([idem, big], ((0, 1), (1, 0), True)) == [(idem, {0: 0}), (big, {0: 0, 1: 1})]
    assert LC.explain([big, idem], ((3, 4), (4, 3), True)) == [(idem, {0: 3}), (big, {0: 3, 1: 4})]


def test_explain_all_occurrences():
    """Vampire rewrites every occurrence of the instantiated term: (a*a)*b = b*(a*a) becomes a*b = b*a in one step,
    which a single-position rewrite cannot produce."""
    idem = C("f1", (0, 0), 0)
    big = C("f2", (("sK0", "sK0"), "sK1"), ("sK1", ("sK0", "sK0")))
    assert LC.explain([idem, big], (("sK0", "sK1"), ("sK1", "sK0"), True)) == [(idem, {0: "sK0"}), (big, {})]
    # the single-position results are found too
    assert LC.explain([idem, big], (("sK0", "sK1"), ("sK1", ("sK0", "sK0")), True)) == [(idem, {0: "sK0"}), (big, {})]
    # and with variables: (x*x)*((x*x)*y) = y  ->  x*(x*y) = y
    v = C("f3", ((0, 0), ((0, 0), 1)), 1)
    assert LC.explain([idem, v], ((2, (2, 3)), 3, True)) == [(idem, {0: 2}), (v, {0: 2, 1: 3})]


def test_explain_negative_conclusion():
    """rewriting inside the negated goal keeps the sign: sK0*sK0 != sK1 with x*x = x gives sK0 != sK1."""
    idem = C("f1", (0, 0), 0)
    neg = C("f7", ("sK0", "sK0"), "sK1", False)
    assert LC.explain([neg, idem], ("sK0", "sK1", False)) == [(idem, {0: "sK0"}), (neg, {})]
    assert LC.explain([neg, idem], ("sK0", "sK1", True)) is None


def test_explain_false():
    neg = C("n", "sK0", "sK1", False)
    eq = C("e", 0, 1)
    assert LC.explain([neg, eq], None) == [(neg, {}), (eq, {0: "sK0", 1: "sK1"})]   # against an instance of x = y
    assert LC.explain([eq, neg], None) == [(neg, {}), (eq, {0: "sK0", 1: "sK1"})]
    res = C("r", (0, "sK0"), ("sK1", 1), False)
    assert LC.explain([res], None) == [(res, {0: "sK1", 1: "sK0"})]                 # s != t with s, t unifiable
    idem = C("i", (0, 0), 0)
    n2 = C("n2", (("sK0", "sK0"), "sK1"), ("sK0", "sK1"), False)
    assert LC.explain([n2, idem], None) == [(n2, {}), (idem, {0: "sK0"})]           # one rewrite, then trivial
    assert LC.explain([neg, idem], None) is None                                    # nothing refutes sK0 != sK1
    assert LC.explain([eq, idem], None) is None                                     # no negative clause at all


# ------------------------------------------------------------------ the free-variable fix
def test_fix_free_and_default():
    assert LC._fix_free({0: (5, "sK0"), 1: 2, 3: 9}, {2}, "sK1") == {0: ("sK1", "sK0"), 1: 2, 3: "sK1"}
    assert LC._fix_free({0: (5, 6)}, {5, 6}, 5) == {0: (5, 6)}
    assert LC._fix_free({}, set(), "sK0") == {}
    assert LC._default_of([3, 4], ["sK0"]) == 3
    assert LC._default_of([], ["sK0", "sK1"]) == "sK0"
    with pytest.raises(LC.CertError):
        LC._default_of([], [])


def test_free_variable_case_in_a_real_proof():
    """f10 (x = y) comes from f9 (x*y = z) and f6: the instance of f9 has variables that the conclusion does not
    mention.  explain returns them unconstrained; the certificate line must only use the conclusion's variables."""
    by = {s[0]: s for s in T.proof_steps(REAL)}
    f6, f9 = C("f6", *T.parse_unit(by["f6"][1])), C("f9", *T.parse_unit(by["f9"][1]))
    concl = T.parse_unit(by["f10"][1])
    ex = LC.explain([f9, f6], concl)
    assert ex is not None
    free = {v for _, s in ex for t in s.values() for v in LC.tvars(t)} - LC.tvars(concl[0]) - LC.tvars(concl[1])
    assert free, "expected an unconstrained variable in this inference"
    lines, skolems, goal = LC.link_to_lean([("ax0", parse_law(REAL_LAW))], None, REAL)
    line = next(l for l in lines if l.strip().startswith("have f10 "))
    assert set(re.findall(r"X\d+", line)) == {"X0", "X3"}


def _declared_and_used(line):
    head, _, body = line.partition(" := by ")
    m = re.search(r"∀ ((?:X\d+ )+): M,", head)
    return (set(m.group(1).split()) if m else set()), set(re.findall(r"X\d+", line))


def test_no_certificate_line_uses_an_undeclared_variable():
    """for 40 stored proofs: every 'have fN' line only mentions variables it binds, every proof translates, and
    the text has no sorry / import / native_decide.  Writes the counts to runs8/agents/tests/translate40.json."""
    proofs = stored_proofs()
    n = ok = lines_checked = 0
    errors = []
    for r in forty_rows():
        if row_id(r) not in proofs:
            continue
        n += 1
        law = parse_law(r["law"])
        try:
            cert = LC.certificate(law, [(None, proofs[row_id(r)])])
        except LC.CertError as e:
            errors.append([r["law"], str(e)])
            continue
        ok += 1
        assert "sorry" not in cert and "import" not in cert and "native_decide" not in cert and "admit" not in cert
        for line in cert.splitlines():
            if line.strip().startswith("have f"):
                declared, used = _declared_and_used(line)
                assert used <= declared, (r["law"], line)
                lines_checked += 1
    (OUT / "translate40.json").write_text(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "sampled": n,
                                                     "translated": ok, "have_lines_checked": lines_checked,
                                                     "errors": errors}, indent=1))
    assert n >= 30
    assert errors == []


# ------------------------------------------------------------------ certificate text
def test_one_link_certificate_text():
    law = parse_law(REAL_LAW)
    cert = LC.certificate(law, [(None, REAL)])
    lines = cert.splitlines()
    assert lines[0] == "theorem solution : Problem.TrivialGoal := by"
    assert lines[1] == "  intro M op h"
    assert lines[2] == ("  have ax0 : ∀ X0 X1 X2 : M, X0 = (op X1 (op (op (op X1 X0) (op X1 X0)) (op X2 X2))) := "
                        "fun X0 X1 X2 => h X0 X1 X2")
    assert lines[3] == "  intro sK0 sK1"
    assert lines[4] == "  refine Classical.byContradiction (fun nh => ?_)"
    assert lines[5] == ("  have f6 : ∀ X0 X1 X2 : M, (op X1 (op (op (op X1 X0) (op X1 X0)) (op X2 X2))) = X0 := by "
                        "intro X0 X1 X2; have h0 := (ax0 X0 X1 X2); grind")
    assert lines[6] == "  have f7 : sK0 ≠ sK1 := by intro heq; exact nh (by grind)"
    assert lines[7].startswith("  have f9 : ∀ X0 X1 X2 : M, (op X1 X0) = X2 := by intro X0 X1 X2; have h0 := (f6 ")
    assert lines[7].endswith("; grind") and lines[7].count("have h") == 2
    assert lines[8].startswith("  have f10 : ∀ X0 X3 : M, X0 = X3 := by intro X0 X3; have h0 := (f9 ")
    assert lines[9].startswith("  have f30 : ∀ X0 : M, sK0 ≠ X0 := by intro X0; intro heq; exact (f7) (by ") or \
        lines[9].startswith("  have f30 : ∀ X0 : M, sK0 ≠ X0 := by intro X0; intro heq; exact f7 (by ")
    assert lines[10] == "  exact (f30 sK0) (by grind)"
    assert len(lines) == 11 and cert.endswith("\n")
    # only the steps of the refutation appear: the unused inputs f1..f5 do not
    assert not any(re.match(r"\s*have f[1-5] ", l) for l in lines)


def test_three_link_certificate_text():
    c = chains()[0]
    law = parse_law(c["law"])
    w1, w2 = parse_law(c["w1"]), parse_law(c["w2"])
    cert = LC.certificate(law, chain_of(c))
    lines = cert.splitlines()
    assert lines[0] == "theorem solution : Problem.TrivialGoal := by" and lines[1] == "  intro M op h"
    assert lines[2].startswith("  have ax0 : ∀ ")
    i1 = lines.index(f"  have lem1 : {LC.Clause('lem1', w1[0], w1[1], True).stmt()} := by")
    i2 = lines.index(f"  have lem2 : {LC.Clause('lem2', w2[0], w2[1], True).stmt()} := by")
    assert 2 < i1 < i2
    # each lemma block: intro of its Skolem constants, then the refutation, indented by four spaces
    for i, w, nxt in ((i1, w1, i2), (i2, w2, None)):
        nv = len(LC.tvars(w[0]) | LC.tvars(w[1]))
        assert re.fullmatch(r"    intro( sK\w+){%d}" % nv, lines[i + 1]), lines[i + 1]
        assert lines[i + 2] == "    refine Classical.byContradiction (fun nh => ?_)"
        end = nxt if nxt is not None else next(k for k in range(i + 1, len(lines)) if not lines[k].startswith("    "))
        assert all(l.startswith("    ") for l in lines[i + 1:end])
        assert lines[end - 1].lstrip().startswith("exact ")
    # the last link proves x = y at the outer level
    k = next(k for k in range(i2 + 1, len(lines)) if not lines[k].startswith("    "))
    assert re.fullmatch(r"  intro sK\d+ sK\d+", lines[k]) and lines[k + 1] == "  refine Classical.byContradiction (fun nh => ?_)"
    assert lines[-1].startswith("  exact ")
    assert "lem3" not in cert
    # a lemma can only be used after it is proved
    assert "lem2" not in "\n".join(lines[:i2]) and "lem1" not in "\n".join(lines[:i1])
    full = LC.full_file(law, chain_of(c))
    assert full == LC.problem_header(law) + cert + LC.FOOTER
    assert full.rstrip().endswith("#print axioms solution")


def test_certificate_errors():
    law = parse_law(REAL_LAW)
    with pytest.raises(LC.CertError, match="no proof steps"):
        LC.link_to_lean([("ax0", law)], None, "")
    with pytest.raises(LC.CertError, match="negated conjecture"):
        LC.link_to_lean([("ax0", law)], parse_law("x*y = y*x"), REAL)             # the proof is of another goal
    with pytest.raises(LC.CertError, match="not an axiom instance"):
        LC.link_to_lean([("ax0", parse_law("x = (y*x)*x"))], None, REAL)          # the proof is of another law
    no_false = REAL[:REAL.index("fof(f37")] + "% SZS output end Proof for p\n"
    with pytest.raises(LC.CertError, match="no final"):
        LC.link_to_lean([("ax0", law)], None, no_false)
    broken = REAL.replace("inference(superposition,[],[f9,f6])", "inference(superposition,[],[f7,f7])")
    with pytest.raises(LC.CertError, match="cannot re-derive f10"):
        LC.link_to_lean([("ax0", law)], None, broken)


def test_last_link_must_prove_x_eq_y():
    c = chains()[0]
    with pytest.raises(LC.CertError, match="last link"):
        LC.certificate(parse_law(c["law"]), chain_of(c)[:2])


def test_empty_chain_is_a_cert_error():                           # BUGS.md B4, fixed 2026-11-16
    with pytest.raises(LC.CertError):
        LC.certificate(parse_law(REAL_LAW), [])


def test_problem_header_text():
    h = LC.problem_header(parse_law(REAL_LAW))
    assert h.startswith("namespace Problem\n")
    assert "def Law {M : Type} (op : M → M → M) : Prop :=\n  ∀ x y z : M, x = (op y (op (op (op y x) (op y x)) (op z z)))\n" in h
    assert "def AustinGoal : Prop :=\n  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op\n" in h
    assert "def TrivialGoal : Prop :=\n  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b\n" in h
    assert h.rstrip().endswith("end Problem")


def _alps_spec():
    p = LAB / "external" / "ALPS" / "judge" / "answer_spec.py"
    if not p.exists():
        pytest.skip("external/ALPS/judge/answer_spec.py not present")
    # answer_spec.py imports etp_terms, which this checkout keeps in external/ALPS/generator/ (not next to it)
    gen = LAB / "external" / "ALPS" / "generator"
    if not (gen / "etp_terms.py").exists():
        pytest.skip("external/ALPS/generator/etp_terms.py not present")
    import sys
    if str(gen) not in sys.path:
        sys.path.append(str(gen))
    spec = importlib.util.spec_from_file_location("alps_answer_spec", p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_header_and_certificate_agree_with_the_alps_judge():
    """the statement generated here is ALPS's own statement (comments aside), and ALPS's textual scan of a
    submission finds nothing to reject in a generated certificate."""
    A = _alps_spec()
    squash = lambda s: re.sub(r"\s+", " ", A.strip_comments(s)).strip()
    rows = five_rows() + [{"law": REAL_LAW}]
    for r in rows:
        law = parse_law(r["law"])
        assert squash(LC.problem_header(law)) == squash(A.problem_header(r["law"].replace("*", " ◇ "))), r["law"]
    assert A.scan_submission(LC.certificate(parse_law(REAL_LAW), [(None, REAL)])) == []
    c = chains()[0]
    assert A.scan_submission(LC.certificate(parse_law(c["law"]), chain_of(c))) == []
    assert squash(LC.FOOTER) == squash(A.problem_footer("trivial"))
    assert set(A.ALLOWED_AXIOMS) == ALLOWED


# ------------------------------------------------------------------ end to end: core Lean compiles the certificates
def _lean(path):
    t0 = time.time()
    r = subprocess.run([str(LEAN), "+leanprover/lean4:v4.35.0", str(path)], capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=100)
    return r.returncode, (r.stdout or "") + (r.stderr or ""), round(time.time() - t0, 1)


def _judge(code, out):
    """accepted iff Lean exits 0, reports no error and no sorry, and the axioms of `solution` are the standard ones."""
    m = re.search(r"'solution' depends on axioms: \[([^\]]*)\]", out)
    axioms = sorted(a.strip() for a in m.group(1).split(",") if a.strip()) if m else []
    ok = (code == 0 and "error" not in out and "sorry" not in out
          and (m is not None or "'solution' does not depend on any axioms" in out) and set(axioms) <= ALLOWED)
    return ok, axioms


def _compile_all(tag, items):
    if os.environ.get("P8_SKIP_LEAN") == "1" or not LEAN.exists():
        pytest.skip("Lean not available or P8_SKIP_LEAN=1")
    d = OUT / "lean"
    d.mkdir(parents=True, exist_ok=True)
    res = []
    for name, law_text, chain in items:
        src = LC.full_file(parse_law(law_text), chain)
        f = d / f"{name}.lean"
        f.write_text(src, encoding="utf-8")
        code, out, secs = _lean(f)
        ok, axioms = _judge(code, out)
        res.append({"file": f.name, "law": law_text, "links": len(chain), "lines": src.count("\n"), "ok": ok,
                    "exit": code, "axioms": axioms, "secs": secs, "sha256": hashlib.sha256(src.encode()).hexdigest(),
                    "output_tail": out[-300:]})
    rf = d / "results.json"
    allres = json.loads(rf.read_text()) if rf.exists() else {}
    allres[tag] = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "results": res}
    rf.write_text(json.dumps(allres, indent=1))
    return res


def test_lean_compiles_five_one_link_certificates():
    proofs = stored_proofs()
    rows = five_rows()
    assert len(rows) == 5 and all(row_id(r) in proofs for r in rows)
    res = _compile_all("one_link_5", [(f"one_{row_id(r)[:13]}", r["law"], [(None, proofs[row_id(r)])]) for r in rows])
    assert [r["file"] for r in res if not r["ok"]] == []


def test_lean_compiles_the_free_variable_case():
    res = _compile_all("free_variable", [("free_P96fabd1972ff", REAL_LAW, [(None, REAL)])])
    assert res[0]["ok"], res[0]["output_tail"]


def test_lean_compiles_three_link_chains():
    cs = chains()
    res = _compile_all("three_link", [(f"chain3_{n}", c["law"], chain_of(c)) for n, c in enumerate(cs)])
    assert [r["file"] for r in res if not r["ok"]] == []
    assert all(r["links"] == 3 for r in res)


def test_lean_rejects_a_wrong_certificate():
    """the acceptor is the kernel: the certificate of one law does not compile against another law's statement."""
    other = five_rows()[0]["law"]
    if os.environ.get("P8_SKIP_LEAN") == "1" or not LEAN.exists():
        pytest.skip("Lean not available or P8_SKIP_LEAN=1")
    d = OUT / "lean"
    d.mkdir(parents=True, exist_ok=True)
    src = LC.problem_header(parse_law(other)) + LC.certificate(parse_law(REAL_LAW), [(None, REAL)]) + LC.FOOTER
    f = d / "wrong_statement.lean"
    f.write_text(src, encoding="utf-8")
    code, out, secs = _lean(f)
    ok, _ = _judge(code, out)
    assert not ok and code != 0
