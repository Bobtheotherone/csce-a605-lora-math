"""Tests of p8.recert (certificate by re-proof).

Fast tests need no prover.  The others call Vampire through WSL (at most 2 workers, timeouts at most 5 s) and core
Lean, on NON-TARGET laws only: a public trivial law of runs8/data/proof_rows.json (source alps:TRIVIAL) with its stored
clean refutation, and the order-one law x = x*x.  Outputs go to runs8/agents/recert/test/.
Set RECERT_FAST=1 to skip the prover tests.
"""
import hashlib
import json
import os
import shutil

import pytest

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import recert as R
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "recert" / "test"
slow = pytest.mark.skipif(os.environ.get("RECERT_FAST") == "1", reason="RECERT_FAST=1")


def stored_proof(min_lemmas=6):
    """(law text, clean refutation text) of the first non-target trivial law with at least min_lemmas lemmas."""
    rows = json.loads((K.LAB / "runs8" / "data" / "proof_rows.json").read_text())
    row = next(r for r in rows if len(r["lemmas"]) >= min_lemmas)
    pid = "P" + hashlib.sha1(row["law"].encode()).hexdigest()[:12] + "|" + row["strategy"]
    with (K.LAB / "runs8" / "data" / "prove_clean_t5.jsonl").open() as fh:
        for line in fh:
            if pid in line[:60]:
                rec = json.loads(line)
                if rec["id"] == pid and rec.get("proof"):
                    return row["law"], rec["proof"]
    raise AssertionError("stored proof not found: " + pid)


def test_norm_chain_forms():
    eq = parse_law("x*x = x")
    assert R.norm_chain([None]) == [(None, None)]
    assert R.norm_chain(["x*x = x", (None, "proof text")]) == [(eq, None), (None, "proof text")]
    assert R.norm_chain([eq, None]) == [(eq, None), (None, None)]
    assert R.norm_chain(json.loads(json.dumps([[show_law(eq), "p"], [None, None]]))) == [(eq, "p"), (None, None)]
    assert R.norm_chain(json.loads(json.dumps([eq, None]))) == [(eq, None), (None, None)]
    with pytest.raises(ValueError):
        R.norm_chain([eq])
    with pytest.raises(ValueError):
        R.norm_chain([None, None])
    with pytest.raises(ValueError):
        R.norm_chain([])


def test_line_links_layout():
    text = "\n".join([
        "namespace Problem", "", "def Law : Prop := True", "", "end Problem", "",
        "theorem solution : Problem.TrivialGoal := by",
        "  intro M op h",
        "  have ax0 : A := fun X0 => h X0",
        "  have lem1 : B := by",
        "    intro sK0",
        "    refine Classical.byContradiction (fun nh => ?_)",
        "    exact f1 (by grind)",
        "  have lem2 : C := by",
        "    intro sK0 sK1",
        "    exact f2 (by grind)",
        "  intro sK0 sK1",
        "  refine Classical.byContradiction (fun nh => ?_)",
        "  exact f3 (by grind)",
        "", "example : Problem.TrivialGoal := solution", "", "#print axioms solution"])
    ll = R.line_links(text)
    assert ll[:9] == [None] * 9
    assert ll[9:13] == [0] * 4 and ll[13:16] == [1] * 3 and ll[16:19] == [2] * 3
    assert ll[19:] == [None] * 4
    assert R._error_link(text, ["t.lean:15:4: error: grind failed"]) == 1
    assert R._error_link(text, ["t.lean:18:2: error: x"]) == 2
    assert R._error_link(text, ["t.lean:3:0: error: x"]) is None


def test_harvest_filters():
    law_text, proof = stored_proof()
    law = parse_law(law_text)
    cands = R.harvest(proof, law, [], None)
    keys = [show_law(c) for c in cands]
    assert len(cands) >= 5 and len(set(keys)) == len(keys)
    assert show_law(law) not in keys
    assert not any(isinstance(c[0], int) and isinstance(c[1], int) for c in cands)
    rest = R.harvest(proof, law, [cands[0]], cands[1])
    assert [show_law(c) for c in rest] == keys[2:]
    assert R.harvest("", law, [], None) == []


@slow
def test_direct_reproof_compiles():
    law_text, proof = stored_proof()
    d = OUT / "direct"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify(law_text, [(None, proof)], d, name="t_direct")
    assert rec["status"] == "certified", rec["failure"]
    assert rec["links_in"] == 1 and rec["links_out"] == 1 and rec["cuts_added"] == 0
    assert set(rec["lean"]["axioms"]) <= R.STD_AXIOMS and rec["lean"]["axioms_line"]
    text = (d / "t_direct.lean").read_text(encoding="utf-8")
    assert "sorry" not in text and "import" not in text
    assert hashlib.sha256((d / "t_direct.lean").read_bytes()).hexdigest() == rec["lean"]["sha256"]


@slow
def test_forced_split_compiles():
    """direct=False skips the direct stage: the chain must be built from cuts harvested from the stored refutation."""
    law_text, proof = stored_proof()
    d = OUT / "split"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify(law_text, [(None, proof)], d, direct=False, name="t_split")
    assert rec["status"] == "certified", rec["failure"]
    assert rec["split_links"] == [0] and rec["cuts_added"] >= 1
    assert rec["links_out"] == rec["cuts_added"] + 1
    assert rec["chain"][-1]["goal"] is None and rec["chain"][-1]["how"] == "split-target"
    assert set(rec["lean"]["axioms"]) <= R.STD_AXIOMS
    chain = json.loads((d / "t_split.chain.json").read_text())
    assert len(chain["proofs"]) == rec["links_out"] and chain["proofs"][-1][0] is None
    (d / "t_split.result.json").write_text(json.dumps(rec, indent=1))


@slow
def test_two_link_chain_and_reload():
    """a chain with an explicit lemma link (the first harvested equation, without its refutation) and x = y; then the
    written <name>.chain.json is given back as the input chain (the form `python -m p8.recert one --chain` reads)."""
    law_text, proof = stored_proof()
    lemma = R.harvest(proof, parse_law(law_text), [], None)[0]
    d = OUT / "two"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify(law_text, [show_law(lemma), None], d, name="t_two")
    assert rec["status"] == "certified", rec["failure"]
    assert rec["links_in"] == 2 and rec["links_out"] == 2 and rec["split_links"] == []
    assert [c["how"] for c in rec["chain"]] == ["direct", "direct"] and rec["chain"][0]["goal"] == show_law(lemma)
    text = (d / "t_two.lean").read_text(encoding="utf-8")
    assert "have lem1 :" in text and set(R.line_links(text)) == {None, 0, 1}
    again = json.loads((d / "t_two.chain.json").read_text())["proofs"]
    rec2 = R.certify(law_text, again, d / "again", name="t_two2", compile_lean=False)
    assert rec2["status"] == "translated" and rec2["links_out"] == 2 and rec2["lean"]["ok"] is None


def _portfolio(lid):
    dev = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    assert int(lid[1:]) < 300
    for tier in (1, 2):
        for line in (K.LAB / "runs8" / "probe" / f"triv_tier{tier}.jsonl").read_text().splitlines():
            r = json.loads(line)
            if r["id"] == lid and r.get("status") == "Theorem":
                return dev[lid], r["proof"]
    pytest.skip(f"no stored portfolio proof of {lid}")


def test_combined_route_translates_the_original_without_prover():
    """reviewer 2026-11-16: certify_combined first translates the ORIGINAL portfolio refutation with p8.lean_cert2
    (L0248: definitions and AVATAR, which p8.lean_cert refuses) and compiles it; no prover call (about 10 s of Lean)."""
    from p8 import lean_cert as LC
    law, proof = _portfolio("L0248")
    with pytest.raises(LC.CertError):
        LC.full_file(parse_law(law), [(None, proof)])
    d = OUT / "combined"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify_combined(law, [(None, proof)], d, name="L0248")
    assert rec["status"] == "certified" and rec["route"] == "lean_cert2", rec
    assert rec["prover_secs"] == 0.0 and set(rec["lean"]["axioms"]) <= R.STD_AXIOMS
    assert not list(d.glob("*.jsonl"))                                  # no prover batch was written


@slow
def test_combined_route_falls_back_to_reproof():
    """no original refutation: the combined route re-proves (clean strategies) and says why route 1 was skipped."""
    law_text, _ = stored_proof()
    d = OUT / "combined_fb"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify_combined(law_text, [None], d, name="t_fb")
    assert rec["route"] == "recert" and rec["first_route"]["error"] == "a link has no original refutation"
    assert rec["status"] == "certified", rec["failure"]


@slow
def test_failure_report_is_precise():
    """x = x*x does not collapse (the one-element... two-element semilattice is a model): the clean strategies
    saturate at once; the report names the link, the per-strategy statuses and the reason."""
    d = OUT / "fail"
    shutil.rmtree(d, ignore_errors=True)
    rec = R.certify("x = x*x", [None], d, timeout=2, name="t_fail")
    assert rec["status"] == "failed" and rec["lean"] is None
    f = rec["failure"]
    assert f["link"] == 0 and f["goal"] is None
    assert set(f["direct"]["by"]) == set(R.STRATS) and "Theorem" not in f["direct"]["by"].values()
    assert "no original refutation" in f["reason"]
    assert not (d / "t_fail.lean").exists()
