"""PROTECTED (phase 3). Lean 4 lifting harness for Tier A (validity for ALL sizes, kernel-checked).

Statement per class (laws of G3 with variables x y z w):
  SG [Semigroup M]; CSG [CommSemigroup M]; MON [Monoid M]; BAND [Semigroup M] + (hb : ∀ a, a * a = a);
  QG [Mul M] + unique left/right division; LOOP = QG + two-sided identity e;
  QND [Quandle Q] with x*y := Shelf.act y x  (Mathlib racks act on the left; our quandles act on the right, so
      right self-distributivity (x*y)*z = (x*z)*(y*z) is Mathlib's self_distrib);
  AFF {R} [CommRing R] (a b) with x*y := a*x + b*y  (a law proved here holds in every ring, hence for all Z/n).
IMP laws become a hypothesis (h : s = t) and goal u = v.  A fixed tactic portfolio (pre-registered below) is tried
with `first`; acceptance = the file compiles with no error at the theorem, no `sorry`, and `#print axioms` ⊆
{propext, Classical.choice, Quot.sound}.  Failure means "not lifted" (Tier B), never "false".
"""
from __future__ import annotations

import re
import subprocess
import time
from pathlib import Path

from . import laws3 as L

LAKE = r"C:\Users\dimen\.elan\bin\lake.exe"
PROJECT = Path(r"C:\Users\dimen\mdtools\lean\MDProofs")
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PORTFOLIO = {
    "default": ["rfl", "simp only [mul_assoc]", "(simp only [mul_assoc] at *; assumption)",
                "simp [mul_assoc, mul_comm, mul_left_comm] at *", "grind", "aesop"],
    "BAND": ["simp only [mul_assoc, hb]", "(simp only [mul_assoc, hb] at *; assumption)", "grind", "aesop"],
    "QND": ["simp [Quandle.fix, Rack.self_distrib]", "grind [Quandle.fix, Rack.self_distrib]", "aesop"],
    "AFF": ["ring", "linear_combination h", "linear_combination a * h", "linear_combination b * h",
            "linear_combination (-1 : R) * h", "linear_combination (a + b) * h", "linear_combination (a - b) * h"],
}


def _term(t, cls):
    if t[0] == "v":
        return L.VARS[t[1]]
    a, b = _term(t[1], cls), _term(t[2], cls)
    if cls == "AFF":
        return f"(a * {a} + b * {b})"
    if cls == "QND":
        return f"(Shelf.act {b} {a})"
    return f"({a} * {b})"


def statement(name: str, law, cls: str) -> str:
    T = "R" if cls == "AFF" else ("Q" if cls == "QND" else "M")
    binders = {
        "SG": f"{{M : Type*}} [Semigroup M]", "CSG": f"{{M : Type*}} [CommSemigroup M]", "MON": f"{{M : Type*}} [Monoid M]",
        "BAND": f"{{M : Type*}} [Semigroup M] (hb : ∀ a : M, a * a = a)",
        "QG": "{M : Type*} [Mul M] (hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b)",
        "LOOP": ("{M : Type*} [Mul M] (e : M) (he : ∀ a : M, e * a = a ∧ a * e = a) "
                 "(hl : ∀ a b : M, ∃! x : M, a * x = b) (hr : ∀ a b : M, ∃! y : M, y * a = b)"),
        "QND": "{Q : Type*} [Quandle Q]", "AFF": "{R : Type*} [CommRing R] (a b : R)",
    }[cls]
    vs = " ".join(L.VARS[:max(L.nvars(law), 1)])
    (s, t) = law[1]
    eq1 = f"{_term(s, cls)} = {_term(t, cls)}"
    tac = PORTFOLIO.get(cls, PORTFOLIO["default"])
    if law[0] == "EQ":
        sig = f"({vs} : {T}) : {eq1}"
    else:
        (u, v) = law[2]
        sig = f"({vs} : {T}) (h : {eq1}) : {_term(u, cls)} = {_term(v, cls)}"
    body = "first\n" + "\n".join(f"    | {x}" for x in tac)
    return f"set_option maxHeartbeats 400000 in\ntheorem {name} {binders} {sig} := by\n  {body}\n"


def lift(items: list, workdir: Path, timeout_s: int = 3600) -> dict:
    """items: [(name, law, cls)].  Writes one Lean file, compiles it once, returns {name: {lifted, axioms, error}}."""
    workdir.mkdir(parents=True, exist_ok=True)
    lines = ["import Mathlib", "", "namespace MDLab.Disc3", ""]
    spans = {}
    for name, law, cls in items:
        start = len(lines) + 1
        lines += statement(name, law, cls).splitlines() + [""]
        spans[name] = (start, len(lines))
    for name, _, _ in items:
        lines.append(f"#print axioms MDLab.Disc3.{name}")
    lines += ["", "end MDLab.Disc3", ""]
    f = workdir / "Disc3.lean"
    f.write_text("\n".join(lines), encoding="utf-8")
    t0 = time.time()
    p = subprocess.run([LAKE, "env", "lean", str(f)], cwd=PROJECT, capture_output=True, text=True,
                       timeout=timeout_s, encoding="utf-8", errors="replace")
    log = p.stdout + p.stderr
    (workdir / "Disc3.log").write_text(log, encoding="utf-8")
    err_lines = [int(m.group(1)) for m in re.finditer(r"Disc3\.lean:(\d+):\d+: error", log)]
    out = {}
    for name, (a, b) in spans.items():
        bad = any(a <= ln <= b for ln in err_lines)
        m = re.search(rf"'MDLab\.Disc3\.{re.escape(name)}' depends on axioms: \[([^\]]*)\]", log)
        ax = set(x.strip() for x in m.group(1).split(",")) if m else set()
        none = re.search(rf"'MDLab\.Disc3\.{re.escape(name)}' does not depend on any axioms", log) is not None
        ok = (not bad) and (none or (m is not None and ax <= STD_AXIOMS)) and "sorry" not in ax
        out[name] = {"lifted": bool(ok), "axioms": sorted(ax), "error_in_span": bad}
    out["_meta"] = {"seconds": round(time.time() - t0, 1), "returncode": p.returncode, "file": str(f)}
    return out
