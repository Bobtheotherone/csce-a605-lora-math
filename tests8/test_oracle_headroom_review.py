"""Reviewer's test of p8.headroom8.run_config2 (2026-11-16) with a scripted fake prover (no WSL)."""
import json

from protected.phase5.terms5 import parse_law, show_law
from p8 import chain2 as C2
from p8 import headroom8 as H


def _eqs(n):
    out = []
    for d in range(1, n + 1):
        t = 1
        for _ in range(d):
            t = (0, t)
        out.append(show_law(parse_law(show_law((0, t)))))
    return out


def test_run_config2_multi_c_solves_by_the_collapse_run(monkeypatch, tmp_path):
    monkeypatch.setattr(H, "OUT", tmp_path)
    seen = []

    def run_batch(jobs, out_path, workers=5, log=print):
        out = {}
        for j in jobs:
            kind = j["id"].split("|")[1]
            seen.append(kind)
            out[j["id"]] = ({"id": j["id"], "status": "Theorem", "secs": 0.1, "proof": "% SZS output start Proof\n"}
                            if kind == "C" else {"id": j["id"], "status": "Timeout", "secs": 1.0})
        return out
    monkeypatch.setattr(C2.T, "run_batch", run_batch)
    lemmas, laws = {"L0001": _eqs(10)}, {"L0001": "x = (x * y) * x"}
    cfg = {c["tag"]: c for c in H.queue()}["density_p100_b10"]
    info = H.run_config2(cfg, lemmas, laws, "multi_c", ("D10",), None)
    row = info["laws"]["L0001"]
    assert row["solved"] and row["legs"] == 1 and row["cands"] == 10 and not row["capped"]
    assert sorted(seen) == ["C", "M"] and info["prover_secs"] == 1.1
    stored = json.loads((tmp_path / "cfg2" / f"{info['name']}.json").read_text())
    assert stored["name"] == "density_p100_b10__multi_c_D10" and stored["laws"]["L0001"]["solved"]
