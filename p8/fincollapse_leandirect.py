"""p8/fincollapse_leandirect.py -- role A1 (swarm 2026-11-20): compile A1 certificate batches with lean.exe directly,
with MDProofs' LEAN_PATH (the package build folders), instead of `lake env lean`.

Why: at 16:09-16:15 a `lake env lean` of A1 waited about five minutes before starting lean while other agents' lake
jobs ran on the same project.  The checking is unchanged: the same Lean 4 toolchain (v4.35.0) and the same Mathlib
build of MDProofs; acceptance = exit 0, no error, no sorry, `#print axioms` within propext, Classical.choice,
Quot.sound (p8/fincollapse_lean.py rules).  The search path is the one role A2 used (p8/fincollapse_smt.py LEAN_PATH);
the Cli package has no build folder and is not needed by Mathlib.Data.Fintype.Card.
    python -m p8.fincollapse_leandirect lean --rows runs8/swarm/A1/tgt_hrest_v3p.jsonl --limit 400
    python -m p8.fincollapse_leandirect file <path.lean>
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

from p8 import fincollapse as F
from p8 import fincollapse_lean as LEAN

LEAN_EXE = r"C:\Users\dimen\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe"
_MD = r"C:\Users\dimen\mdtools\lean\MDProofs"
LEAN_PATH = ";".join([_MD + r"\.lake\packages\%s\.lake\build\lib\lean" % p for p in
                      ("batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible",
                       "mathlib")]
                     + [_MD + r"\.lake\build\lib\lean",
                        r"C:\Users\dimen\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean"])


def compile_lean_direct(path, timeout: int = 900) -> dict:
    env = dict(os.environ)
    env["LEAN_PATH"] = LEAN_PATH
    t0 = time.perf_counter()
    try:
        p = subprocess.run([LEAN_EXE, str(Path(path).resolve())], cwd=_MD, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=timeout, env=env)
        outp = (p.stdout or "") + (p.stderr or "")
        code = p.returncode
    except subprocess.TimeoutExpired:
        outp, code = "TIMEOUT", -1
    secs = round(time.perf_counter() - t0, 1)
    found = re.findall(r"depends on axioms: \[([^\]]*)\]", outp)
    axioms = sorted({a.strip() for f in found for a in f.split(",")}) if found else \
        ([] if "does not depend on any axioms" in outp else None)
    ok = (code == 0 and "error" not in outp.lower() and axioms is not None
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} and "sorry" not in outp.lower())
    return {"ok": ok, "code": code, "secs": secs, "axioms": axioms,
            "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest(), "out_tail": outp[-1500:], "full_out": outp,
            "compiler": "lean.exe direct, MDProofs LEAN_PATH"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("arg", nargs="?")
    ap.add_argument("--rows")
    ap.add_argument("--limit", type=int, default=400)
    a = ap.parse_args()
    LEAN.compile_lean = compile_lean_direct          # used by LEAN.batch_compile in this process only
    if a.cmd == "lean":
        rp = F.LAB / a.rows
        F.lean_rows(rp, a.limit, F.PROOFS / rp.stem, F.OUT / f"lean_{rp.stem}.jsonl")
    elif a.cmd == "file":
        res = compile_lean_direct(Path(a.arg), 1800)
        print(json.dumps({k: v for k, v in res.items() if k != "full_out"}, indent=1))
    else:
        raise SystemExit("unknown command")


if __name__ == "__main__":
    main()
