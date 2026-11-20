"""Vet the programs accepted by box run r10_s0 (2026-11-20) on the laptop: (1) the lab's sound checker
clause6.check_law, (2) clause6.semantic_test, (3) the independent evaluator p8.clausever (no shared code).
Programs are copied from the box terminal (RESULT slice 0); law texts come from runs8/clause/targets.json.
  python -m tools.vet_clause_r10 [ids|all] [trials]   -> appends to runs8/clause/r10_s0_vet.jsonl
"""
import json
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import clausever as CV

LAB = Path(__file__).resolve().parents[1]
WINS = [  # id | written by | program (orientation: the law as written)
    ("hunt:H0455", "symbolic:mask", "S(y,z,h1) & S(w,y,h2) & S(y,h2,h3) & S(y,h3,h4) => C(<y,<<h1,h4>,x>>,y,x)"),
    ("hunt:H0488", "symbolic:mask", "S(x,y,h1) & S(h1,y,h2) & S(h2,z,h3) & S(y,h3,h4) => C(<<h4,x>,<y,y>>,y,x)"),
    ("hunt:H1066", "lora", "S(x,z,h1) & S(h1,y,h2) & S(h2,y,h3) => C(y,<<x,<y,y>>,h3>,x)"),
    ("hunt:H1803", "symbolic:mask", "S(x,y,h1) & S(z,h1,h2) & S(y,h2,h3) => C(<y,<<<y,y>,h3>,x>>,y,x)"),
    ("hunt:H2308", "symbolic:mask", "S(x,y,h1) & S(h1,x,h2) & S(z,y,h3) & S(y,h3,h4) => C(<y,<<h2,h4>,x>>,y,x)"),
    ("hunt:H2560", "symbolic:mask", "S(y,x,h1) & S(x,z,h2) & S(h2,y,h3) => C(y,<<y,<x,h1>>,h3>,x)"),
    ("hunt:H3521", "symbolic:mask", "S(y,x,h1) & S(h1,y,h2) & S(y,z,h3) & S(h3,y,h4) => C(y,<y,<x,<h2,h4>>>,x)"),
    ("open_all:O0798", "symbolic:mask", "S(y,x,h1) & S(z,x,h2) => C(<h1,<<y,y>,<<x,x>,h2>>>,y,x)"),
    ("open_all:O1593", "symbolic:mask",
     "S(z,x,h1) & S(w,y,h2) & S(x,h2,h3) & S(h3,y,h4) & S(h1,h4,h5) => C(y,<x,<y,h5>>,x)"),
]


def main():
    law_of = {r["id"]: r["law"] for r in json.loads((LAB / "runs8/clause/targets.json").read_text())}
    only = sys.argv[1].split(",") if len(sys.argv) > 1 and sys.argv[1] != "all" else None
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    out = LAB / "runs8/clause/r10_s0_vet.jsonl"
    for i, by, prog in WINS:
        if only and i not in only:
            continue
        law = law_of[i]
        L = parse_law(law)
        t0 = time.time()
        P = D.parse_program(prog, D.nvars(L))
        ok, why = C.check_law(L, P, max_branches=20000)
        t1 = time.time() - t0
        sem = list(C.semantic_test(L, P, trials=1000, seed=1)[:2])
        rec = {"id": i, "by": by, "law": law, "program": prog, "check_law": [ok, why], "check_secs": round(t1, 2),
               "clause6_semantic_1000": sem, "independent": CV.run(law, prog, trials, 0)}
        with out.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(json.dumps({"id": i, "by": by, "check_law": ok, "check_secs": rec["check_secs"], "semantic": sem,
                          "independent": rec["independent"]["verdict"],
                          "exhaustive": rec["independent"]["exhaustive_small"]["ok"],
                          "targeted_inner_fired": rec["independent"]["targeted_inner"]["inner_fired"]}), flush=True)


if __name__ == "__main__":
    main()
