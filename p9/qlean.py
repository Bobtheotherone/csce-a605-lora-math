"""p9.qlean: Lean 4 source for a folded finite-collapse derivation (law / def / chain / fir, the format of p9.qcheck).

The file follows the shape of the files that p8.fintheory.lean_file writes (those compile on the laptop: A4's run 3),
generalised to defined symbols:

  theorem <name>_core (M : Type) (op : M -> M -> M) (d1 : M -> M -> M) ...          -- the defined symbols as parameters
      (hfin : every surjective self-map of M is injective)
      (e<law> : the law) (e<def> : forall x.., d1 x.. = body) ... : forall ua ub : M, ua = ub
        one `have` per line of the derivation: a chain is a `.trans` of `congrArg` steps (each with its type written
        out), a FIR line is one application of hfin, exactly as in A4's files
  theorem <name> (M) (op) (hfin) (e0 : the law) : forall ua ub : M, ua = ub
        := <name>_core M op (<name>_d1 M op) .. hfin e0 (fun _ _ => rfl) ..
           where  def <name>_d1 (M) (op) (x0 x1 : M) : M := body  is an ordinary non-recursive definition, so each
           defining equation holds by rfl: nothing is assumed about the defined symbols
  theorem <name>_law      for orientation "dual": the same for the law itself, through op' a b := op b a
  theorem <name>_finite   with mathlib=True: hfin discharged from [Finite M]

NOT COMPILED ON THE WORKSTATION (no Lean there; see p9.lean_remote for the cloud machine).  The derivation itself is checked by p9.qcheck (two checkers); this
file is its transcription for the kernel.
  python -m p9.qlean <certificate.json> <out.lean> [--mathlib]        certificate: {law, orientation, folded}
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

from p9.qcheck import MUL, T, V, mirror, parse_law, sub


def _vn(v):
    return f"x{v}"


def _lt(t, names):
    if isinstance(t, int):
        return names(t)
    head = "op" if t[0] == MUL else t[0]
    return "(" + head + " " + " ".join(_lt(a, names) for a in t[1:]) + ")"


def _get(t, pos):
    for p in pos:
        t = t[p + 1]
    return t


def _put(t, pos, u):
    if not pos:
        return u
    i = pos[0] + 1
    return t[:i] + (_put(t[i], pos[1:], u),) + t[i + 1:]


def lean_folded(der, law_text, orientation="law", theorem="fincollapse", mathlib=False) -> str:
    eqs, order = {}, []
    for row in der["eqs"]:
        eqs[row["id"]] = (T(row["l"]), T(row["r"]), row["just"])
        order.append(row["id"])
    ovars = {i: sorted(V(eqs[i][0]) | V(eqs[i][1])) for i in order}
    law_id = next(i for i in order if eqs[i][2]["rule"] == "law")
    defs = [i for i in order if eqs[i][2]["rule"] == "def"]

    def stmt(i):
        l, r, _ = eqs[i]
        return f"∀ ({' '.join(_vn(v) for v in ovars[i])} : M), {_lt(l, _vn)} = {_lt(r, _vn)}"

    def inst(i, s):
        return "(e%d %s)" % (i, " ".join(_lt(s[v], _vn) for v in ovars[i]))

    def chain(j, bound):
        # A chain may pass through terms with variables that the line itself does not have (a cited line used at an
        # instance whose extra variables cancel later).  Lean has no binder for them, so they are set to the line's
        # first variable: every step stays an instance of the cited line and both ends are unchanged.
        bset, d0 = set(bound), bound[0]

        def fix(t):
            extra = {v: d0 for v in V(t) if v not in bset}
            return sub(t, extra) if extra else t
        cur = fix(T(j["start"]))
        parts = []
        for ref, d, pos, sb in j["steps"]:
            s = {int(k): fix(T(v)) for k, v in sb}
            A, B = eqs[ref][0], eqs[ref][1]
            if d == "b":
                A, B = B, A
            nxt = _put(cur, tuple(pos), sub(B, s))
            core = inst(ref, s) + (".symm" if d == "b" else "")
            if pos:
                ctx = _lt(_put(cur, tuple(pos), -1), lambda v: "h" if v == -1 else _vn(v))
                pf = f"(congrArg (fun (h : M) => {ctx}) {core})"
            else:
                pf = core
            parts.append(f"({pf} : {_lt(cur, _vn)} = {_lt(nxt, _vn)})")
            cur = nxt
        if not parts:
            return "rfl"
        out = parts[0]
        for p in parts[1:]:
            out = f"({out}.trans {p})"
        return out

    def fir(i, j):
        par = j["parent"]
        P1, P2, _ = eqs[par]
        b, c, g, f = j["var"], j["c"], T(j["g"]), T(j["f"])
        right = P2 == b                                  # the parent is stored as  w = b
        F = _lt(f, lambda v: "h" if v == c else _vn(v))
        G = _lt(g, lambda v: "h" if v == b else _vn(v))
        inst_h = "(e%d %s)" % (par, " ".join("h" if v == b else _vn(v) for v in ovars[par]))
        inst_f = "(e%d %s)" % (par, " ".join(_lt(f, _vn) if v == b else _vn(v) for v in ovars[par]))
        surj = inst_h if right else f"{inst_h}.symm"
        eqf = inst_f if right else f"{inst_f}.symm"
        gf = _lt(sub(g, {b: f}), _vn)
        return f"exact hfin (fun (h : M) => {F}) (fun (h : M) => ⟨{G}, {surj}⟩) {gf} {_vn(c)} {eqf}"

    hfin = "(hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)"
    L = ["import Mathlib"] if mathlib else []
    L += ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    dparams = []
    for i in defs:
        l = eqs[i][0]
        dparams.append((l[0], len(l) - 1, i))
    def glt(t):
        if isinstance(t, int):
            return _vn(t)
        head = "op" if t[0] == MUL else f"{theorem}_{t[0]} M op"
        return "(" + head + " " + " ".join(glt(a) for a in t[1:]) + ")"
    for sym, k, i in dparams:
        l, r, _ = eqs[i]
        args = " ".join(_vn(v) for v in l[1:])
        L.append(f"def {theorem}_{sym} (M : Type) (op : M → M → M) ({args} : M) : M := {glt(r)}")
    L.append(f"theorem {theorem}_core (M : Type) (op : M → M → M)")
    for sym, k, _ in dparams:
        L.append(f"    ({sym} : {' → '.join(['M'] * (k + 1))})")
    L.append(f"    {hfin}")
    L.append(f"    (e{law_id} : {stmt(law_id)})")
    for _, _, i in dparams:
        L.append(f"    (e{i} : {stmt(i)})")
    L.append("    : ∀ ua ub : M, ua = ub := by")
    for i in order:
        l, r, j = eqs[i]
        if j["rule"] in ("law", "def"):
            continue
        vs = " ".join(_vn(v) for v in ovars[i])
        if j["rule"] == "chain":
            L.append(f"  have e{i} : {stmt(i)} := fun {vs} => {chain(j, ovars[i])}")
        else:
            L.append(f"  have e{i} : {stmt(i)} := by")
            L.append(f"    intro {vs}")
            L.append("    " + fir(i, j))
    L.append("  intro ua ub")
    k = der["final"]["id"]
    l, r, _ = eqs[k]
    vs = ovars[k]
    if isinstance(r, int) and r not in V(l):
        va = " ".join("ua" for _ in vs)
        vb = " ".join("ub" if v == r else "ua" for v in vs)
        L.append(f"  exact (e{k} {va}).symm.trans (e{k} {vb})")
    else:
        va = " ".join("ua" for _ in vs)
        vb = " ".join("ub" if v == l else "ua" for v in vs)
        L.append(f"  exact (e{k} {va}).trans (e{k} {vb}).symm")
    L.append(f"#print axioms {theorem}_core")
    L.append("")
    # the definitions discharged: global non-recursive defs, so each defining equation holds by rfl
    L.append(f"theorem {theorem} (M : Type) (op : M → M → M)")
    L.append(f"    {hfin}")
    L.append(f"    (e0 : {stmt(law_id)}) :")
    L.append("    ∀ ua ub : M, ua = ub :=")
    refl = " ".join("(fun " + " ".join("_" for _ in range(k)) + " => rfl)" for _, k, _ in dparams)
    gargs = " ".join(f"({theorem}_{sym} M op)" for sym, _, _ in dparams)
    L.append(f"  {theorem}_core M op {gargs} hfin e0 {refl}".rstrip())
    L.append(f"#print axioms {theorem}")
    main_thm = theorem
    law_stmt = stmt(law_id)
    if orientation == "dual":
        ol, orr = parse_law(law_text)                    # the law itself; the derivation is for its mirror image
        ml, mr = mirror(ol), mirror(orr)
        l0, r0 = eqs[law_id][0], eqs[law_id][1]
        m = _renaming((ml, mr), (l0, r0))
        if m is None:
            raise ValueError("the derivation's law line is not the mirror image of the law")
        ov = sorted(V(ol) | V(orr))
        v0 = ovars[law_id]
        ostmt = f"∀ ({' '.join(_vn(v) for v in ov)} : M), {_lt(ol, _vn)} = {_lt(orr, _vn)}"
        L.append("")
        L.append(f"theorem {theorem}_law (M : Type) (op : M → M → M)")
        L.append(f"    {hfin}")
        L.append(f"    (hL : {ostmt}) :")
        L.append("    ∀ ua ub : M, ua = ub :=")
        lam = f"(fun ({' '.join(_vn(v) for v in v0)} : M) => hL {' '.join(_vn(m[v]) for v in ov)})"
        L.append(f"  {theorem} M (fun a b => op b a) hfin {lam}")
        L.append(f"#print axioms {theorem}_law")
        main_thm = f"{theorem}_law"
        law_stmt = ostmt
    if mathlib:
        L.append("")
        L.append(f"theorem {theorem}_finite (M : Type) [Finite M] (op : M → M → M) (e0 : {law_stmt}) :")
        L.append("    ∀ ua ub : M, ua = ub :=")
        L.append(f"  {main_thm} M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) e0")
        L.append(f"#print axioms {theorem}_finite")
    return "\n".join(L) + "\n"


def _renaming(e1, e2):
    """The one-to-one renaming of variables that takes the pair of terms e1 to e2, or None."""
    fwd, bwd = {}, {}

    def go(a, b):
        if isinstance(a, int) != isinstance(b, int):
            return False
        if isinstance(a, int):
            return fwd.setdefault(a, b) == b and bwd.setdefault(b, a) == a
        if a[0] != b[0] or len(a) != len(b):
            return False
        return all(go(x, y) for x, y in zip(a[1:], b[1:]))
    return fwd if go(e1[0], e2[0]) and go(e1[1], e2[1]) else None


def balanced(src: str) -> bool:
    """A cheap sanity check of the generated text: brackets balance on every line."""
    for line in src.splitlines():
        d = 0
        for ch in line:
            if ch in "(⟨":
                d += 1
            elif ch in ")⟩":
                d -= 1
                if d < 0:
                    return False
        if d != 0:
            return False
    return True


if __name__ == "__main__":
    d = json.loads(Path(sys.argv[1]).read_text())
    src = lean_folded(d["folded"], d["law"], d.get("orientation", "law"), mathlib="--mathlib" in sys.argv)
    Path(sys.argv[2]).write_text(src, encoding="utf-8")
    print("written", sys.argv[2], "| lines", src.count("\n"), "| brackets balanced:", balanced(src))
