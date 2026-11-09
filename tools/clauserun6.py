"""Phase 6 clause-program LLM arm on a set of laws (open classes, or the calibration laws for a rediscovery check).
python -m tools.clauserun6 --model Qwen3-8B [--adapter artifacts/phase6/L2c-8B] --set open|calib --k 128 --out FILE
Every certified program is re-checked and also concrete-tested; attribution against the symbolic mask arm is computed
afterwards (runs6/maskbase6.json for the open laws)."""
import argparse
import json
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law
from protected.phase6 import record6
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from src.clausearm6 import propose_and_check


def law_set(name):
    if name == "calib":
        return {f"E{k}": parse_law(record5.CANDIDATE_96[k]) for k in record5.CALIBRATION_32}
    items = list(record5.open_96().items()) + [(k, v) for k, v in record5.UNKNOWN_FINITE_24.items()
                                               if k not in record5.TT_INFINITE_KNOWN]
    return {f"E{k}": parse_law(v) for k, v in items if k not in record6.RESOLVED_TRIVIAL_TWEE}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="Qwen3-8B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--set", default="open")
    ap.add_argument("--k", type=int, default=128)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    from src import qwen5
    shots = [tuple(x) for x in json.loads(Path("specs6/clause_shots.json").read_text())]
    laws = law_set(a.set)
    t0 = time.time()
    m = qwen5.load(a.model, a.adapter)
    res = propose_and_check(m, laws, shots, a.k, T=a.T, seed=a.seed)
    for n, r in res.items():
        r["concrete"] = []
        for prog_text in r["certified"]:
            prog = D.parse_program(prog_text, D.nvars(laws[n]))
            r["concrete"].append(C.semantic_test(laws[n], prog, trials=200)[:2])
    out = {"model": a.model, "adapter": a.adapter, "set": a.set, "k": a.k, "T": a.T, "seed": a.seed,
           "secs": round(time.time() - t0), "shots": shots, "results": res}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(out, indent=1))
    n_cert = sum(1 for r in res.values() if r["certified"])
    print(json.dumps({"laws": len(res), "laws_certified": n_cert,
                      "parse_rate": round(sum(r["parsed"] for r in res.values()) /
                                          max(1, sum(r["samples"] for r in res.values())), 3),
                      "distinct_mean": round(sum(r["distinct"] for r in res.values()) / max(1, len(res)), 1),
                      "secs": out["secs"]}))


if __name__ == "__main__":
    main()
