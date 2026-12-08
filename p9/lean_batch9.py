"""p9.lean_batch9: compile the finite-collapse Lean files of the workstation sessions and record the outcome.
RUN THIS WHERE LEAN IS INSTALLED (the laptop).  On the workstation only --dry-run is possible.

Files:  runs9/fin/lean/<id>.lean                    A4's generator, derivations of 2026-11-30
        runs9/qprover/lean/<id>.lean                p9.qlean, folded derivations with named inverses (never compiled)
        runs9/qprover/lean/<id>_expanded_A4.lean    A4's generator on the expansion, where it is small
For every file:
  1. its text must not contain sorry, admit or native_decide;
  2. the statement of its main theorem (fincollapse_law if present, else fincollapse) is re-read with a parser of the
     Lean text written for this purpose and compared, up to renaming of variables, with the law of the certificate:
     the file must be about THE law, and conclude  forall ua ub : M, ua = ub;
  3. Lean is run on it (core Lean, no Mathlib); exit code 0 and the '#print axioms' lines are recorded.
Result: runs9/discovery/lean_results.json and a table.

  python -m p9.lean_batch9 --dry-run
  python -m p9.lean_batch9 --lean "C:/Users/dimen/.elan/bin/lean.exe +leanprover/lean4:v4.35.0" [--only O0059,O0456]
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shlex
import subprocess
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
BAD = ("sorry", "admit", "native_decide")
_TOK = re.compile(r"\s*(\(|\)|op\b|=|x\d+)")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def parse_lean_eq(s):
    """'x0 = (op (op x1 x0) x1)' -> (lhs, rhs) with variables as ints and products as ('*', a, b)."""
    toks, pos, s = [], 0, s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m:
            raise ValueError(f"unexpected text {s[pos:pos + 20]!r}")
        toks.append(m.group(1))
        pos = m.end()
    i = [0]

    def term():
        tk = toks[i[0]]
        i[0] += 1
        if tk == "(":
            if toks[i[0]] != "op":
                raise ValueError("expected op")
            i[0] += 1
            a = term()
            b = term()
            if toks[i[0]] != ")":
                raise ValueError("expected )")
            i[0] += 1
            return ("*", a, b)
        if tk.startswith("x"):
            return int(tk[1:])
        raise ValueError(f"unexpected token {tk}")
    lhs = term()
    if toks[i[0]] != "=":
        raise ValueError("expected =")
    i[0] += 1
    rhs = term()
    if i[0] != len(toks):
        raise ValueError("trailing tokens")
    return lhs, rhs


def statement(src):
    """(name of the main theorem, law statement as (lhs, rhs), conclusion ok?)"""
    name = "fincollapse_law" if re.search(r"^theorem fincollapse_law\b", src, re.M) else "fincollapse"
    m = re.search(r"^theorem " + name + r" \(M : Type\) \(op : M → M → M\)\n(.*?)\n  (?! )", src, re.M | re.S)
    if not m:
        raise ValueError("main theorem not found")
    head = m.group(1)
    hyp = re.search(r"\((?:e0|hL) : ∀ \([x0-9 ]+ : M\), (.*)\) :", head)
    if not hyp:
        raise ValueError("law hypothesis not found")
    extra = [l for l in head.splitlines() if l.strip().startswith("(") and not l.strip().startswith(("(hfin", "(hinj", "(e0", "(hL"))]
    return name, parse_lean_eq(hyp.group(1)), "∀ ua ub : M, ua = ub" in head, extra


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.lean_batch9")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--only", default="")
    ap.add_argument("--timeout", type=float, default=600.0)
    a = ap.parse_args(argv)
    from p9.qcheck import parse_law, same_up_to_renaming
    laws = {}
    for f in sorted((LAB / "runs9/fin/lean").glob("*_derivation.json")) + sorted((LAB / "runs9/qprover/lean").glob("*_folded.json")) + \
            sorted((LAB / "runs9/qprover/lean4").glob("*_folded.json")) + sorted((LAB / "runs9/qprover/lean4_dev").glob("*_folded.json")) + \
            sorted((LAB / "runs9/qprover/lean4_hard").glob("*_folded.json")) + sorted((LAB / "runs9/qprover/lean5_C").glob("*_folded.json")):
        d = json.loads(f.read_text())
        laws[f.name.rsplit("_folded", 1)[0].split("_")[0] if "lean4_dev" not in str(f) else f.name.rsplit("_folded", 1)[0]] = d["law"]
    files = [p for d in ("runs9/fin/lean", "runs9/qprover/lean", "runs9/qprover/lean4", "runs9/qprover/lean4_dev", "runs9/qprover/lean4_hard", "runs9/qprover/lean5_C") for p in sorted((LAB / d).glob("*.lean")) if "_mathlib" not in p.name]
    only = set(a.only.split(",")) if a.only else None
    out, t0 = [], time.time()
    for p in files:
        oid = p.name.split(".")[0] if "lean4_dev" in str(p) else p.name.split(".")[0].split("_")[0]
        if only and oid not in only:
            continue
        src = p.read_text(encoding="utf-8")
        rec = {"file": str(p.relative_to(LAB)), "id": oid, "sha256": sha(p), "bytes": len(src),
               "forbidden_words": [w for w in BAD if re.search(r"\b" + w + r"\b", src)]}
        try:
            name, st, concl, extra = statement(src)
            rec["main_theorem"] = name
            rec["statement_is_the_law"] = bool(oid in laws and same_up_to_renaming(st, parse_law(laws[oid])))
            rec["conclusion_ok"] = bool(concl)
            rec["extra_hypotheses"] = extra                 # must be empty: only hfin and the law
        except ValueError as ex:
            rec["statement_error"] = str(ex)
        if not a.dry_run:
            try:
                r = subprocess.run(shlex.split(a.lean) + [str(p)], capture_output=True, text=True, timeout=a.timeout)
                txt = (r.stdout or "") + (r.stderr or "")
                rec.update(exit_code=r.returncode, axioms=[l.strip() for l in txt.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l],
                           errors=[l.strip()[:200] for l in txt.splitlines() if "error" in l][:5])
            except subprocess.TimeoutExpired:
                rec.update(exit_code=None, errors=["timeout"])
            rec["compiled"] = rec.get("exit_code") == 0 and not rec["forbidden_words"] and not rec.get("errors")
        out.append(rec)
    res = LAB / "runs9" / "discovery" / "lean_results.json"
    res.parent.mkdir(parents=True, exist_ok=True)
    res.write_text(json.dumps({"written": time.strftime("%Y-%m-%d %H:%M:%S"), "lean": a.lean, "dry_run": a.dry_run, "files": out}, indent=1), encoding="utf-8")
    good = [r for r in out if r.get("statement_is_the_law") and r.get("conclusion_ok") and not r.get("extra_hypotheses") and not r["forbidden_words"]]
    print(f"files {len(out)}; statement is the law, conclusion right, no extra hypothesis, no forbidden word: {len(good)}; "
          f"problems: {[(r['file'].split('/')[-1], r.get('statement_error') or 'statement') for r in out if r not in good][:8]}")
    if not a.dry_run:
        ok = [r for r in good if r.get("compiled")]
        print(f"compiled with exit code 0: {len(ok)} of {len(out)}; failed: {[r['file'].split('/')[-1] for r in out if not r.get('compiled')][:20]}")
        ids = sorted({r["id"] for r in ok})
        print(f"laws with at least one compiled finite-collapse certificate: {len(ids)}")
    print(f"wrote {res.relative_to(LAB)} in {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
