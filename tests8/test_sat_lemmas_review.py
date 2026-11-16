"""Reviewer's test of p8/wsl_vampire_sat.py (2026-11-16): a long proof is kept whole from its start marker (the
driver used to keep only the last 60,000 characters, which cut the axioms and the negated conjecture away).
The Vampire process is replaced by a fake; no WSL."""
import importlib.util
from pathlib import Path

from p8 import satlemmas as S


def _driver():
    spec = importlib.util.spec_from_file_location("wvs_review", Path(S.__file__).with_name("wsl_vampire_sat.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class _Proc:
    def __init__(self, lines):
        self.stdout = iter(lines)

    def wait(self):
        return 0

    def kill(self):
        pass


def test_long_proof_is_kept_from_its_start(monkeypatch):
    w = _driver()
    big = "m(" * 50 + "X0" + ",X1)" * 50
    lines = ["% preprocessing noise " + "z" * 200 + "\n"] * 600                       # > 80,000 chars before the proof
    lines += ["[SA] active: 3. m(X0,X1) = X0 [superposition 1,2]\n", "% SZS status Theorem for p\n",
              "% SZS output start Proof for p\n",
              "fof(f1,axiom,( ! [X0,X1] : m(X0,X1) = X0 ),file('p.p',law)).\n"]
    lines += [f"fof(f{k},plain,( {big} = X0 ),inference(superposition,[],[f1,f1])).\n" for k in range(2, 400)]
    lines += ["fof(f999,plain,( $false ),inference(trivial_inequality_removal,[],[f2])).\n",
              "% SZS output end Proof for p\n"]
    monkeypatch.setattr(w.subprocess, "Popen", lambda *a, **k: _Proc(lines))
    rec = w.run("vampire", {"id": "t", "tptp": "fof(a,axiom,$true).", "args": [], "timeout": 1})
    assert rec["status"] == "Theorem" and not rec.get("proof_truncated")
    assert rec["proof"].startswith("SZS output start Proof") and len(rec["proof"]) > 60000
    assert "file('p.p',law)" in rec["proof"] and rec["proof"].rstrip().endswith("SZS output end Proof for p")
    assert rec["n_active"] == 1 and rec["units"][0][1] == "m(X0,X1) = X0"
