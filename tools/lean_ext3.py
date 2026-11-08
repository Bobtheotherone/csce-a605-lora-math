"""DESCRIPTIVE Lean lifting with a corrected / extended tactic portfolio (post-freeze; never counts for P2, whose
Tier-A record is protected.phase3.lift3 with the frozen portfolio).  Same statements as the frozen harness
(protected.phase3.lean3.statement), different proof scripts:
  AFF   `ring1` instead of `ring` (Mathlib's `ring` falls back to `ring_nf` and "succeeds" without closing the goal,
        so the frozen `first | ring | linear_combination h | ...` never reached linear_combination: erratum), then
        linear_combination with small multipliers of h;
  LOOP  derived left/right cancellation from unique solvability and the identity laws, then grind / simp_all;
  QG    derived cancellation, then grind / simp_all;
  other the frozen portfolio.
Acceptance as in the frozen harness: no error in the theorem's span, `#print axioms` within the standard three.

    python -m tools.lean_ext3 <out-name> runs3/<id>/<dir> [...]   -> runs3/analysis/lean_ext_<out-name>.json"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.lean3 import LAKE, PORTFOLIO, PROJECT, STD_AXIOMS, statement  # noqa: E402

CANCEL = ("  have lc : ∀ a b c : M, a * b = a * c ↔ b = c := fun a b c =>\n"
          "    ⟨fun h => (hl a (a * b)).unique rfl h.symm, fun h => congrArg (a * ·) h⟩\n"
          "  have rc : ∀ a b c : M, b * a = c * a ↔ b = c := fun a b c =>\n"
          "    ⟨fun h => (hr a (b * a)).unique rfl h.symm, fun h => congrArg (· * a) h⟩\n")
IDENT = ("  have hel : ∀ a : M, e * a = a := fun a => (he a).1\n"
         "  have her : ∀ a : M, a * e = a := fun a => (he a).2\n"
         "  have lx : ∀ a b : M, a * b = a ↔ b = e := fun a b =>\n"
         "    ⟨fun h => (lc a b e).1 (h.trans (her a).symm), fun h => by rw [h]; exact her a⟩\n"
         "  have lx' : ∀ a b : M, a = a * b ↔ b = e := fun a b =>\n"
         "    ⟨fun h => (lx a b).1 h.symm, fun h => by rw [h]; exact (her a).symm⟩\n"
         "  have rx : ∀ a b : M, a * b = b ↔ a = e := fun a b =>\n"
         "    ⟨fun h => (rc b a e).1 (h.trans (hel b).symm), fun h => by rw [h]; exact hel b⟩\n"
         "  have rx' : ∀ a b : M, b = a * b ↔ a = e := fun a b =>\n"
         "    ⟨fun h => (rx a b).1 h.symm, fun h => by rw [h]; exact (hel b).symm⟩\n")
AFF_TAC = ["ring1", "linear_combination h", "linear_combination a * h", "linear_combination b * h",
           "linear_combination (-1 : R) * h", "linear_combination (a + b) * h", "linear_combination (a - b) * h",
           "linear_combination a * a * h", "linear_combination b * b * h", "linear_combination a * b * h"]


def ext_statement(name, law, cls):
    s = statement(name, law, cls)
    head, _ = s.split(":= by", 1)
    if cls == "AFF":
        body = "first\n" + "\n".join(f"    | {x}" for x in AFF_TAC)
        return f"{head}:= by\n  {body}\n"
    if cls in ("LOOP", "QG"):
        pre = CANCEL + (IDENT if cls == "LOOP" else "")
        lem = "lc, rc, hel, her, lx, lx', rx, rx'" if cls == "LOOP" else "lc, rc"
        tac = [f"(simp_all [{lem}]; done)", f"(simp_all [{lem}]; grind)", f"(subst_vars; simp_all [{lem}]; done)",
               f"grind [{lem}]", "(aesop; done)"]
        body = "first\n" + "\n".join(f"    | {x}" for x in tac)
        return f"{head}:= by\n{pre}  {body}\n"
    return s


def main(argv):
    name, dirs = argv[0], argv[1:]
    recs = {}
    for d in dirs:
        for f in Path(d).glob("certified_*.json"):
            for k, r in json.loads(f.read_text()).items():
                if r.get("status") == "certified":
                    recs[k] = r
    wd = LAB / "runs3" / "analysis" / f"lean_ext_{name}"
    wd.mkdir(parents=True, exist_ok=True)
    lines = ["import Mathlib", "", "namespace MDLab.Ext3", ""]
    spans, names = {}, {}
    for ck in sorted(recs):
        cls, key = ck.split("||")
        n = "e_" + hashlib.sha256(ck.encode()).hexdigest()[:12]
        names[ck] = n
        a = len(lines) + 1
        lines += ["set_option maxHeartbeats 400000 in"] + ext_statement(n, L.parse_canonical(key), cls).splitlines()[1:] + [""]
        spans[n] = (a, len(lines))
    for n in names.values():
        lines.append(f"#print axioms MDLab.Ext3.{n}")
    lines += ["", "end MDLab.Ext3", ""]
    f = wd / "Ext3.lean"
    f.write_text("\n".join(lines), encoding="utf-8")
    t0 = time.time()
    p = subprocess.run([LAKE, "env", "lean", str(f)], cwd=PROJECT, capture_output=True, text=True, timeout=3600,
                       encoding="utf-8", errors="replace")
    log = p.stdout + p.stderr
    (wd / "Ext3.log").write_text(log, encoding="utf-8")
    errs = [int(m.group(1)) for m in re.finditer(r"Ext3\.lean:(\d+):\d+: error", log)]
    res = {}
    for ck, n in names.items():
        a, b = spans[n]
        bad = any(a <= x <= b for x in errs)
        m = re.search(rf"'MDLab\.Ext3\.{n}' depends on axioms: \[([^\]]*)\]", log)
        ax = set(x.strip() for x in m.group(1).split(",")) if m else set()
        none = re.search(rf"'MDLab\.Ext3\.{n}' does not depend on any axioms", log) is not None
        res[ck] = {"name": n, "lifted": bool((not bad) and (none or (m is not None and ax <= STD_AXIOMS))),
                   "axioms": sorted(ax)}
    res["_meta"] = {"seconds": round(time.time() - t0, 1), "returncode": p.returncode, "file": str(f)}
    (LAB / "runs3" / "analysis" / f"lean_ext_{name}.json").write_text(json.dumps(res, indent=1))
    lifted = sum(1 for k, v in res.items() if k != "_meta" and v["lifted"])
    print(json.dumps({"items": len(names), "lifted": lifted, "meta": res["_meta"]}, indent=1))
    for k, v in res.items():
        if k != "_meta":
            print(v["lifted"], k)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
