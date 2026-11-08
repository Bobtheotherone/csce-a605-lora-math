"""Vetting of a phase-4 LOOP discovery (descriptive; PHASE4_PLAN §5 "Vetting"), independent of the protected checker:

1. independent validity re-check: every normalised Latin square with identity 0 (= every loop up to isomorphism, all
   labellings with e = 0) of order 1..6 enumerated here by backtracking (counts must be the OEIS A000315 numbers
   1, 1, 1, 4, 56, 9408), every assignment of the law's variables, own evaluator;
2. Lean 4 Tier A for ALL loops (any cardinality): the frozen statement (protected.phase3.lean3.statement) with the
   corrected LOOP portfolio of tools/lean_ext3 (derived cancellation and local-identity lemmas);
3. the law's antecedent/consequent structure (which element the hypothesis forces to be the identity).

    python -m tools.vet4 "<law>" [--name tag]       -> runs4/vetting/<tag>.json
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.lean3 import LAKE, PROJECT, STD_AXIOMS  # noqa: E402
from tools.lean_ext3 import ext_statement  # noqa: E402

A000315 = {1: 1, 2: 1, 3: 1, 4: 4, 5: 56, 6: 9408}


def normalised_loops(n):
    """all n x n Latin squares with first row and column 0..n-1 (loops with identity 0)."""
    T = [[None] * n for _ in range(n)]
    for i in range(n):
        T[0][i] = i
        T[i][0] = i
    cells = [(i, j) for i in range(1, n) for j in range(1, n)]
    out = []

    def rec(k):
        if k == len(cells):
            out.append([row[:] for row in T])
            return
        i, j = cells[k]
        used = set(T[i][:j]) | {T[r][j] for r in range(i)}
        for v in range(n):
            if v not in used:
                T[i][j] = v
                rec(k + 1)
        T[i][j] = None
    rec(0)
    return out


def _ev(t, T, env):
    if t[0] == "v":
        return env[t[1]]
    return T[_ev(t[1], T, env), _ev(t[2], T, env)]


def holds(law, T):
    n = T.shape[0]
    k = max(L.nvars(law), 1)
    grids = np.meshgrid(*[np.arange(n)] * k, indexing="ij")
    env = [g.ravel() for g in grids]
    if law[0] == "EQ":
        return bool((_ev(law[1][0], T, env) == _ev(law[1][1], T, env)).all())
    hyp = _ev(law[1][0], T, env) == _ev(law[1][1], T, env)
    con = _ev(law[2][0], T, env) == _ev(law[2][1], T, env)
    return bool((~hyp | con).all()), bool(hyp.any())


def recheck(law):
    res = {}
    for n in range(1, 7):
        sq = normalised_loops(n)
        assert len(sq) == A000315[n], (n, len(sq))
        bad, sat = 0, 0
        for s in sq:
            r = holds(law, np.array(s))
            ok, used = (r, True) if isinstance(r, bool) else r
            bad += not ok
            sat += used
        res[n] = {"squares": len(sq), "violations": bad, "hypothesis_satisfiable_in": sat}
    return res


def lean(name, law):
    wd = LAB / "runs4" / "vetting" / f"lean_{name}"
    wd.mkdir(parents=True, exist_ok=True)
    body = ext_statement(name, law, "LOOP")
    src = "import Mathlib\n\nnamespace MDLab.Vet4\n\n" + body + f"\n#print axioms MDLab.Vet4.{name}\n\nend MDLab.Vet4\n"
    f = wd / "Vet4.lean"
    f.write_text(src, encoding="utf-8")
    t0 = time.time()
    p = subprocess.run([LAKE, "env", "lean", str(f)], cwd=PROJECT, capture_output=True, text=True, timeout=1800,
                       encoding="utf-8", errors="replace")
    log = p.stdout + p.stderr
    (wd / "Vet4.log").write_text(log, encoding="utf-8")
    err = re.search(r"Vet4\.lean:\d+:\d+: error", log) is not None
    m = re.search(rf"'MDLab\.Vet4\.{name}' depends on axioms: \[([^\]]*)\]", log)
    ax = set(x.strip() for x in m.group(1).split(",")) if m else set()
    none = re.search(rf"'MDLab\.Vet4\.{name}' does not depend on any axioms", log) is not None
    return {"lifted": bool(not err and (none or (m is not None and ax <= STD_AXIOMS))), "axioms": sorted(ax),
            "seconds": round(time.time() - t0, 1), "file": str(f.relative_to(LAB)), "statement": body}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("law")
    ap.add_argument("--name", default=None)
    a = ap.parse_args(argv)
    law = L.parse_canonical(a.law)
    assert law is not None, "unparseable law"
    key = L.show(law)
    name = a.name or ("v_" + hashlib.sha256(key.encode()).hexdigest()[:10])
    out = {"law": key, "kind": law[0], "independent_recheck": recheck(law), "lean_tier_a": lean(name, law)}
    out["valid_all_orders_le_6"] = all(v["violations"] == 0 for v in out["independent_recheck"].values())
    d = LAB / "runs4" / "vetting"
    d.mkdir(parents=True, exist_ok=True)
    (d / f"{name}.json").write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "lean_tier_a"} | {"lean_lifted": out["lean_tier_a"]["lifted"]},
                     indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
