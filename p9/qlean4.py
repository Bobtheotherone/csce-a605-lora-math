"""p9.qlean4: Lean 4 source for folded certificates WITH the rules inj / inv (p9.qp4, p9.qcheck).

One theorem, tactic mode, everything local (no global definitions), so that a defined symbol may use an inverse
introduced earlier and vice versa:

  theorem fincollapse (M : Type) (op : M → M → M)
      (hfin : every surjective self-map of M is injective)
      (hinj : every injective self-map of M is surjective)
      (e0 : the law) : ∀ ua ub : M, ua = ub := by
    have e1 : law := e0
    def line      obtain ⟨d1, e4⟩ : ∃ d1 : M → .. → M, ∀ .., d1 .. = body := ⟨fun .. => body, fun .. => rfl⟩
    chain line    have e7 : ∀ .., l = r := fun .. => <congrArg/.trans chain>          (as p9.qlean)
    fir line      have e9 : .. := by intro ..; exact hfin ..                         (as p9.qlean)
    inj line      have j12 : ∀ (c910 .. c900 c901 : M), t(c900, c..) = t(c901, c..) → c900 = c901 := by
                    intro c910 .. c900 c901 hyp
                    have s.. : ..  (the sub-derivation; earlier lines are cited as they are)
                    exact <chain from c900 to c901>
                  obtain ⟨i1, e12⟩ : ∃ i1 : M → .. → M, ∀ z p.., t[x := i1 z p..] = z :=
                    ⟨fun z p.. => Classical.choose (hinj (fun x => t) (fun a b h => j12 p.. a b h) z),
                     fun z p.. => Classical.choose_spec (hinj (fun x => t) (fun a b h => j12 p.. a b h) z)⟩
    inv line      have e13 : ∀ x p.., i1 t p.. = x := fun .. => j12 p.. (i1 t p..) x (e12 t p..)
  fincollapse_law     for orientation "dual" (op' a b := op b a)
  fincollapse_finite  with mathlib=True: hfin and hinj discharged from [Finite M]
Both hypotheses hfin and hinj hold in every finite M (Finite.injective_iff_surjective); the theorem says nothing about
infinite M.  The generator is untrusted: a file counts only when Lean accepts it.

  python -m p9.qlean4 export <result files of p9.qp4 run with --keep> [--out runs9/qprover/lean4]
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import collections
import json
import sys
from pathlib import Path

from p9.qcheck import MUL, T, V, mirror, parse_law, sub

LAB = Path(__file__).resolve().parents[1]
HFIN = "(hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)"
HINJ = "(hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)"


def _vn(v):
    return f"x{v}"


def _lt(t, names=_vn):
    if isinstance(t, int):
        return names(t)
    if len(t) == 1:
        return t[0]                                   # a constant of a sub-derivation
    head = "op" if t[0] == MUL else t[0]
    return "(" + head + " " + " ".join(_lt(a, names) for a in t[1:]) + ")"


def _put(t, pos, u):
    if not pos:
        return u
    i = pos[0] + 1
    return t[:i] + (_put(t[i], pos[1:], u),) + t[i + 1:]


def lean4(der, law_text, orientation="law", theorem="fincollapse", mathlib=False) -> str:
    rows = {r["id"]: r for r in der["eqs"]}
    order = [r["id"] for r in der["eqs"]]
    eqs = {i: (T(rows[i]["l"]), T(rows[i]["r"]), rows[i]["just"]) for i in order}
    ovars = {i: sorted(V(eqs[i][0]) | V(eqs[i][1])) for i in order}
    law_id = next(i for i in order if eqs[i][2]["rule"] == "law")

    def stmt(l, r, vs):
        q = f"∀ ({' '.join(_vn(v) for v in vs)} : M), " if vs else ""
        return f"{q}{_lt(l)} = {_lt(r)}"

    def chain(start, L, R, steps, name, vars_of, bound, default=None):
        bset = set(bound)
        d0 = bound[0] if bound else default              # a closed line: any element of M will do

        def fix(t):
            extra = {v: d0 for v in V(t) if v not in bset}
            if extra and d0 is None:
                raise ValueError("a chain of a closed line passes through a term with variables")
            return sub(t, extra) if extra else t
        cur = fix(T(start))
        parts = []
        for ref, d, pos, sb in steps:
            s = {int(k): fix(T(v)) for k, v in sb}
            A, B = (eqs_all[ref][0], eqs_all[ref][1])
            if d == "b":
                A, B = B, A
            nxt = _put(cur, tuple(pos), sub(B, s))
            vs = vars_of(ref)
            core = f"({name(ref)} {' '.join(_lt(s[v]) for v in vs)})" if vs else name(ref)
            core += ".symm" if d == "b" else ""
            if pos:
                ctx = _lt(_put(cur, tuple(pos), -1), lambda v: "h" if v == -1 else _vn(v))
                pf = f"(congrArg (fun (h : M) => {ctx}) {core})"
            else:
                pf = core
            parts.append(f"({pf} : {_lt(cur)} = {_lt(nxt)})")
            cur = nxt
        if cur != fix(R) or fix(T(start)) != fix(L):
            raise ValueError("chain does not connect its ends")
        if not parts:
            return "rfl"
        out = parts[0]
        for p in parts[1:]:
            out = f"({out}.trans {p})"
        return out

    eqs_all = dict(eqs)
    L = (["import Mathlib"] if mathlib else []) + ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    L.append(f"theorem {theorem} (M : Type) (op : M → M → M)")
    L.append(f"    {HFIN}")
    L.append(f"    {HINJ}")
    l0, r0, _ = eqs[law_id]
    L.append(f"    (e0 : {stmt(l0, r0, ovars[law_id])}) :")
    L.append("    ∀ ua ub : M, ua = ub := by")
    injs = {}
    for i in order:
        l, r, j = eqs[i]
        rule = j["rule"]
        vs = ovars[i]
        lam = " ".join(_vn(v) for v in vs)
        if rule == "law":
            L.append(f"  have e{i} : {stmt(l, r, vs)} := e0")
        elif rule == "def":
            k = len(l) - 1
            args = " ".join(_vn(v) for v in l[1:])
            typ = " → ".join(["M"] * (k + 1))
            L.append(f"  obtain ⟨{l[0]}, e{i}⟩ : ∃ {l[0]} : {typ}, {stmt(l, r, vs)} := ⟨fun {args} => {_lt(r)}, fun {lam} => rfl⟩")
        elif rule == "chain":
            pf = chain(j["start"], l, r, j["steps"], lambda ref: f"e{ref}", lambda ref: ovars[ref], vs)
            L.append(f"  have e{i} : {stmt(l, r, vs)} := " + (f"fun {lam} => {pf}" if vs else pf))
        elif rule == "fir":
            P1, P2, _ = eqs[j["parent"]]
            b, c, g, f = j["var"], j["c"], T(j["g"]), T(j["f"])
            right = P2 == b
            par = j["parent"]
            F = _lt(f, lambda v: "h" if v == c else _vn(v))
            G = _lt(g, lambda v: "h" if v == b else _vn(v))
            inst_h = "(e%d %s)" % (par, " ".join("h" if v == b else _vn(v) for v in ovars[par]))
            inst_f = "(e%d %s)" % (par, " ".join(_lt(f) if v == b else _vn(v) for v in ovars[par]))
            surj = inst_h if right else f"{inst_h}.symm"
            eqf = inst_f if right else f"{inst_f}.symm"
            L.append(f"  have e{i} : {stmt(l, r, vs)} := by")
            L.append(f"    intro {lam}")
            L.append(f"    exact hfin (fun (h : M) => {F}) (fun (h : M) => ⟨{G}, {surj}⟩) {_lt(sub(g, {b: f}))} {_vn(c)} {eqf}")
        elif rule == "inj":
            sym, t, x, z, ps = j["sym"], T(j["t"]), j["x"], j["z"], list(j["params"])
            sb = j["sub"]
            cs = sb["consts"]
            ca, cb, cp = cs["a"], cs["b"], list(cs["params"])
            cmap = {p: (c,) for p, c in zip(ps, cp)}
            ta, tb = sub(t, {x: (ca,), **cmap}), sub(t, {x: (cb,), **cmap})
            binders = " ".join(cp + [ca, cb])
            L.append(f"  have j{i} : ∀ ({binders} : M), {_lt(ta)} = {_lt(tb)} → {ca} = {cb} := by")
            L.append(f"    intro {binders} hyp")
            names, svars = {}, {}
            for row in sb["eqs"]:
                k = row["id"]
                sl, sr, sj = T(row["l"]), T(row["r"]), row["just"]
                key = ("s", k)
                eqs_all[key] = (sl, sr)
                if sj["rule"] == "ext":
                    names[key], svars[key] = f"e{sj['ref']}", ovars[sj["ref"]]
                elif sj["rule"] == "hyp":
                    names[key], svars[key] = "hyp", []
                else:
                    svs = sorted(V(sl) | V(sr))
                    names[key], svars[key] = f"s{i}_{k}", svs
                    steps = [[("s", st[0])] + list(st[1:]) for st in sj["steps"]]
                    pf = chain(sj["start"], sl, sr, steps, lambda ref: names[ref], lambda ref: svars[ref], svs, (ca,))
                    q = " ".join(_vn(v) for v in svs)
                    L.append(f"    have s{i}_{k} : {stmt(sl, sr, svs)} := " + (f"fun {q} => {pf}" if svs else pf))
            fin = sb["final"]
            steps = [[("s", st[0])] + list(st[1:]) for st in fin["steps"]]
            pf = chain(fin["start"], (ca,), (cb,), steps, lambda ref: names[ref], lambda ref: svars[ref], [], (ca,))
            L.append(f"    exact {pf}")
            k = 1 + len(ps)
            typ = " → ".join(["M"] * (k + 1))
            tx = _lt(t)                                    # t with x as the bound variable x{x}
            pargs = " ".join(_vn(p) for p in ps)
            hj = f"(fun a b h => j{i} {pargs} a b h)" if ps else f"(fun a b h => j{i} a b h)"
            call = f"hinj (fun ({_vn(x)} : M) => {tx}) {hj} {_vn(z)}"
            lamz = " ".join(_vn(v) for v in [z] + ps)
            L.append(f"  obtain ⟨{sym}, e{i}⟩ : ∃ {sym} : {typ}, {stmt(l, r, vs)} :=")
            L.append(f"    ⟨fun {lamz} => Classical.choose ({call}), fun {lam} => Classical.choose_spec ({call})⟩")
            injs[i] = (sym, t, x, z, ps)
        elif rule == "inv":
            sym, t, x, z, ps = injs[j["parent"]]
            par = j["parent"]
            u = sub(t, {})                                # t over x and the parameters
            iu = (sym, u) + tuple(ps)
            e_par = "(e%d %s)" % (par, " ".join(_lt(u) if v == z else _vn(v) for v in ovars[par]))
            pargs = " ".join(_vn(p) for p in ps)
            L.append(f"  have e{i} : {stmt(l, r, vs)} := fun {lam} => j{par} {pargs} {_lt(iu)} {_vn(x)} {e_par}".replace("  ", " ").replace("have", "  have", 1) if False else
                     f"  have e{i} : {stmt(l, r, vs)} := fun {lam} => j{par} {pargs + ' ' if pargs else ''}{_lt(iu)} {_vn(x)} {e_par}")
        else:
            raise ValueError(f"unsupported rule {rule}")
    k = der["final"]["id"]
    l, r, _ = eqs[k]
    vs = ovars[k]
    L.append("  intro ua ub")
    if isinstance(r, int) and r not in V(l):
        va = " ".join("ua" for _ in vs)
        vb = " ".join("ub" if v == r else "ua" for v in vs)
        L.append(f"  exact (e{k} {va}).symm.trans (e{k} {vb})")
    else:
        va = " ".join("ua" for _ in vs)
        vb = " ".join("ub" if v == l else "ua" for v in vs)
        L.append(f"  exact (e{k} {va}).trans (e{k} {vb}).symm")
    L.append(f"#print axioms {theorem}")
    main_thm = theorem
    law_stmt = stmt(l0, r0, ovars[law_id])
    if orientation == "dual":
        from p9.qlean import _renaming
        ol, orr = parse_law(law_text)
        m = _renaming((mirror(ol), mirror(orr)), (l0, r0))
        if m is None:
            raise ValueError("the derivation's law line is not the mirror image of the law")
        ov = sorted(V(ol) | V(orr))
        ostmt = f"∀ ({' '.join(_vn(v) for v in ov)} : M), {_lt(ol)} = {_lt(orr)}"
        L += ["", f"theorem {theorem}_law (M : Type) (op : M → M → M)", f"    {HFIN}", f"    {HINJ}", f"    (hL : {ostmt}) :",
              "    ∀ ua ub : M, ua = ub :=",
              f"  {theorem} M (fun a b => op b a) hfin hinj (fun ({' '.join(_vn(v) for v in ovars[law_id])} : M) => hL {' '.join(_vn(m[v]) for v in ov)})",
              f"#print axioms {theorem}_law"]
        main_thm, law_stmt = f"{theorem}_law", ostmt
    if mathlib:
        L += ["", f"theorem {theorem}_finite (M : Type) [Finite M] (op : M → M → M) (e0 : {law_stmt}) :", "    ∀ ua ub : M, ua = ub :=",
              f"  {main_thm} M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0",
              f"#print axioms {theorem}_finite"]
    return "\n".join(L) + "\n"


def export(files, out="runs9/qprover/lean4"):
    from p9 import qcheck
    od = LAB / out
    od.mkdir(parents=True, exist_ok=True)
    n = collections.Counter()
    for fn in files:
        for line in Path(LAB / fn).read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get("status") != "PROVED" or not r.get("folded") or not r.get("ok") or r.get("expect"):
                continue
            oid = str(r["id"]).replace(":", "_")
            fd, o = r["folded"], r["orientation"]
            if not (qcheck.replay(fd, r["law"], o)[0] and qcheck.closure(fd, r["law"], o)[0]):
                n["rejected on re-check"] += 1
                continue
            try:
                src = lean4(fd, r["law"], o)
                srcm = lean4(fd, r["law"], o, mathlib=True)
            except ValueError as ex:
                n["generator error"] += 1
                print("generator error", oid, ex)
                continue
            (od / f"{oid}_folded.json").write_text(json.dumps({"id": oid, "law": r["law"], "orientation": o, "folded": fd, "source": fn}))
            (od / f"{oid}.lean").write_text(src, encoding="utf-8")
            (od / f"{oid}_mathlib.lean").write_text(srcm, encoding="utf-8")
            n["written"] += 1
    print(dict(n), "->", out)


if __name__ == "__main__":
    if sys.argv[1] == "export":
        args = sys.argv[2:]
        out = "runs9/qprover/lean4"
        if "--out" in args:
            k = args.index("--out")
            out = args[k + 1]
            args = args[:k] + args[k + 2:]
        export(args, out)
