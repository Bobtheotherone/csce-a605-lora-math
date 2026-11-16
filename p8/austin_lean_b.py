"""Austin side, part B: automatic core-Lean certificates for SINGLE mask clauses WITH premises.

Input: a law x = T (terms5 format) and a one-clause program  S(p1,q1,h1) & ... & S(pm,qm,hm) => C(pL,pR,x)  that
protected.phase6.clause6.check_law accepts (for the law, or for its dual: orientation 'dual').
Output: a core Lean 4 file (no Mathlib) proving ALPS's Problem.AustinGoal for the law
(statement text: p8.lean_cert.problem_header, the same text as external/ALPS/judge/answer_spec.problem_header).

How the proof is built (human-written machinery, credit: this file, 2026-11-13):
  PRELUDE    Tree, size, proper-subtree lemmas, and `opOf R`: the operation of ANY relation R on trees (the chosen
             output where R fires, the free pair elsewhere; Classical.choice), with `opOf_cases` and `opOf_of`
             (the latter needs only that R is functional).  Reusable for every clause program.
  per law    mutual inductive S / C (the least fixed point of the clause), `C_inv` (inversion with named
             witnesses), `C_fun` (functionality, by unifying two inversions: needs the output variable to occur
             in the head inputs), `op := opOf C`, then `law`:
             every product of T is generalised to a variable w_i with the fact  w_i = node A B  or  C A B w_i ;
             each fact is split; an exceptional fact is inverted to depth `depth` (head equations are unified
             by `cases`, whose built-in acyclicity check closes the occurs-check branches; each premise is split
             into Raw / clause); at every surviving leaf the root clause must fire (`C.mk`, premises by
             `S.free` or by a C fact of the branch).
  The script is one `<;>` chain, so it never needs to know which branches Lean closes.
A file COUNTS only if `lean` exits 0 with no error / sorry and `solution` uses only propext, Classical.choice,
Quot.sound: see `compile_lean`.  Nothing here reads a target law; `certify` is given the law by the caller.

Not covered (Lean then fails and `certify` reports it): branches the checker closes by its cyclic back-link
rule (needs an induction on the derivation), clauses whose output variable occurs only inside a premise,
programs with several clauses.
"""
from __future__ import annotations

import hashlib
import os
import re
import subprocess
import time

from protected.phase5.terms5 import parse_law, show_law, dual, mirror, var_list, is_var
from protected.phase6.clause6 import check_law, internal_nodes, tvars
from protected.phase6.clausedsl6 import parse_program, nvars

LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAWNAMES = "xyzwuv"

PRELUDE = r"""
/- Reusable prelude: finite binary trees and the operation of a functional relation. -/
inductive Tree : Type where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree

namespace Tree

def size : Tree → Nat
  | atom _ => 1
  | node l r => l.size + r.size + 1

theorem size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp only [size] <;> omega

theorem size_left_lt (l r : Tree) : l.size < (node l r).size := by
  simp only [size]; omega

theorem size_right_lt (l r : Tree) : r.size < (node l r).size := by
  simp only [size]; omega

theorem ne_node_left (l r : Tree) : l ≠ node l r := by
  intro h
  have e := congrArg size h
  simp only [size] at e
  omega

theorem ne_node_right (l r : Tree) : r ≠ node l r := by
  intro h
  have e := congrArg size h
  simp only [size] at e
  omega

theorem atom_ne : atom 0 ≠ atom 1 := by
  intro h
  injection h with h'
  exact absurd h' (by decide)

open Classical in
/-- The operation of a relation `R`: the chosen output where `R` fires, the free pair elsewhere. -/
noncomputable def opOf (R : Tree → Tree → Tree → Prop) (a b : Tree) : Tree :=
  if h : ∃ o, R a b o then Classical.choose h else node a b

set_option linter.deprecated false in
theorem opOf_cases (R : Tree → Tree → Tree → Prop) (a b : Tree) :
    opOf R a b = node a b ∨ R a b (opOf R a b) := by
  by_cases h : ∃ o, R a b o
  · right
    unfold opOf
    rw [dif_pos h]
    exact Classical.choose_spec h
  · left
    unfold opOf
    rw [dif_neg h]

set_option linter.deprecated false in
theorem opOf_of (R : Tree → Tree → Tree → Prop)
    (hfun : ∀ a b o o', R a b o → R a b o' → o = o') {a b o : Tree} (h : R a b o) :
    opOf R a b = o := by
  have hex : ∃ o, R a b o := ⟨o, h⟩
  unfold opOf
  rw [dif_pos hex]
  exact hfun a b _ _ (Classical.choose_spec hex) h

end Tree
"""


class GenError(ValueError):
    pass


def _pat(t, nm) -> str:
    return nm[t] if is_var(t) else f"(node {_pat(t[0], nm)} {_pat(t[1], nm)})"


def shape(clause) -> dict:
    """Shape features of a clause (used for the report: which shapes compile)."""
    head_in = tvars(clause.head[0]) | tvars(clause.head[1])
    hs = [h for _, _, h in clause.prem]

    def count(t, v):
        return int(t == v) if is_var(t) else count(t[0], v) + count(t[1], v)
    occ = [count(clause.head[0], h) + count(clause.head[1], h) if is_var(h) else -1 for h in hs]
    nested = any(h in (tvars(p) | tvars(q)) for p, q, _ in clause.prem for h in hs if is_var(h))
    return {"premises": len(clause.prem), "h_head_occurrences": occ, "nested_premises": nested,
            "out_in_head": is_var(clause.head[2]) and clause.head[2] in head_in,
            "premise_only_vars": len(clause.all_vars() - head_in - set(h for h in hs if is_var(h)))}


def _inv(h, d, ctr, nvar, m) -> str:
    """Tactic: invert the fact `h : C _ _ _`, unify its head equations, split its premises (depth d more)."""
    ctr[0] += 1
    k = ctr[0]
    vs = " ".join(f"t{k}_{j}" for j in range(nvar))
    hps = [f"hp{k}_{j}" for j in range(m)]
    names = ", ".join(vs.split() + [f"ea{k}", f"eb{k}", f"eo{k}"] + hps)
    s = f"(obtain ⟨{names}⟩ := C_inv {h}) <;> (cases ea{k}) <;> (cases eb{k}) <;> (cases eo{k})"
    for hp in hps:
        s += " <;> " + _prem(hp, d, ctr, nvar, m)
    return s


def _prem(hp, d, ctr, nvar, m) -> str:
    """Tactic: split the premise `hp : h = node p q ∨ C p q h`; unify the Raw equation, invert the clause case
    (d more levels)."""
    nxt = _inv(hp, d - 1, ctr, nvar, m) if d > 0 else "skip"
    return (f"(rcases {hp} with {hp} | {hp}) <;> (first | (have hq : _ = _ := {hp}; clear {hp}; cases hq)"
            f" | ({nxt}))")


def model_section(law, clause, depth: int = 2) -> str:
    """Lean text (inside `namespace Tree`): S, C, C_inv, C_fun, op, op_cases, op_of_C and `law`."""
    x, t = law
    nv = nvars(law)
    cvars = sorted(clause.all_vars())
    nm = {v: f"q{i}" for i, v in enumerate(cvars)}
    m = len(clause.prem)
    pL, pR, pO = (_pat(u, nm) for u in clause.head)
    binder = " ".join(nm[v] for v in cvars)
    prem_types = [f"S {_pat(p, nm)} {_pat(q, nm)} {_pat(h, nm)}" for p, q, h in clause.prem]
    mk = "".join(pt + " → " for pt in prem_types) + f"C {pL} {pR} {pO}"
    inv_prems = [f"({_pat(h, nm)} = node {_pat(p, nm)} {_pat(q, nm)} ∨ C {_pat(p, nm)} {_pat(q, nm)} {_pat(h, nm)})"
                 for p, q, h in clause.prem]
    inv_body = " ∧ ".join([f"a = {pL}", f"b = {pR}", f"o = {pO}"] + inv_prems)
    snames = " ".join(f"s{j}" for j in range(m))
    wit = ", ".join(["_"] * len(cvars) + ["rfl", "rfl", "rfl"] + [f"S_inv s{j}" for j in range(m)])
    f1 = ", ".join([f"u{i}" for i in range(len(cvars))] + ["ea", "eb", "eo"] + [f"ha{j}" for j in range(m)])
    f2 = ", ".join([f"v{i}" for i in range(len(cvars))] + ["ea'", "eb'", "eo'"] + [f"hb{j}" for j in range(m)])
    fctr = [1000]
    fsplit = " <;> ".join([_prem(f"ha{j}", depth, fctr, len(cvars), m) for j in range(m)]
                          + [_prem(f"hb{j}", depth, fctr, len(cvars), m) for j in range(m)] + ["rfl"])
    ffin = f"(first | rfl | ({fsplit}))" if m else "rfl"
    out = []
    out.append("mutual\n/-- `S a b o`: `o` is the free pair or an exceptional output of `a ◇ b`. -/\n"
               "inductive S : Tree → Tree → Tree → Prop where\n"
               "  | free (a b : Tree) : S a b (node a b)\n"
               "  | exc {a b o : Tree} : C a b o → S a b o\n"
               "/-- `C a b o`: the clause fires on `(a, b)` with output `o` (least fixed point). -/\n"
               "inductive C : Tree → Tree → Tree → Prop where\n"
               f"  | mk {{{binder} : Tree}} : {mk}\nend\n")
    out.append("theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by\n"
               "  cases h with\n  | free => exact Or.inl rfl\n  | exc h => exact Or.inr h\n")
    out.append(f"theorem C_inv {{a b o : Tree}} (h : C a b o) :\n    ∃ {binder} : Tree, {inv_body} := by\n"
               f"  cases h with\n  | mk {snames} => exact ⟨{wit}⟩\n")
    out.append("/-- Functionality: two firings on the same inputs have the same output. -/\n"
               "theorem C_fun (a b o o' : Tree) (h : C a b o) (h' : C a b o') : o = o' := by\n"
               f"  obtain ⟨{f1}⟩ := C_inv h\n  obtain ⟨{f2}⟩ := C_inv h'\n"
               "  (cases eo) <;> (cases eo') <;> (cases ea) <;> (cases eb) <;> (cases ea') <;> (cases eb')\n"
               f"    <;> {ffin}\n")
    out.append("/-- The magma operation of the clause model. -/\n"
               "noncomputable def op (a b : Tree) : Tree := opOf C a b\n\n"
               "theorem op_cases (a b : Tree) : op a b = node a b ∨ C a b (op a b) := opOf_cases C a b\n\n"
               "theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := opOf_of C C_fun h\n")
    # ---- the law
    an = [f"a{i}" for i in range(nv)]

    def full(u):
        return an[u] if is_var(u) else f"(op {full(u[0])} {full(u[1])})"
    lines = [f"theorem law ({' '.join(an)} : Tree) : op {full(t[0])} {full(t[1])} = {an[x]} := by"]
    wname = {}
    order = []

    def gname(u):
        if is_var(u):
            return an[u]
        key = (gname(u[0]), gname(u[1]))
        if key not in wname:
            i = len(wname) + 1
            wname[key] = f"w{i}"
            order.append(i)
            lines.append(f"  have c{i} := op_cases {key[0]} {key[1]}")
            lines.append(f"  generalize op {key[0]} {key[1]} = w{i} at c{i} ⊢")
        return wname[key]
    gname(t[0])
    gname(t[1])
    ctr = [0]
    steps = []
    for i in order:
        steps.append(f"(rcases c{i} with c{i} | c{i}) <;> (first | (subst c{i}) | "
                     f"({_inv(f'c{i}', depth, ctr, len(cvars), m)}))")
    root = "(apply op_of_C; apply C.mk)"
    if m:
        root += " <;> (first | (exact S.free _ _) | (apply S.exc; assumption))"
    steps.append(root)
    lines.append("  " + "\n    <;> ".join(steps))
    out.append("\n".join(lines) + "\n")
    return "\n".join(out)


FOOTER = "\nexample : Problem.AustinGoal := solution\n\n#print axioms solution\n"


def certificate(law, clause, orientation: str = "law", depth: int = 2) -> str:
    """The submission body (what ALPS's judge receives): prelude, model, `solution`."""
    nv = nvars(law)
    if orientation == "law":
        lm = law
        opt = "Tree.op"
        args = [LAWNAMES[i] for i in range(nv)]
    elif orientation == "dual":
        lm = dual(law)
        ml, mr = mirror(law[0]), mirror(law[1])
        mp = {v: i for i, v in enumerate(var_list(mr, var_list(ml)))}
        inv = {i: v for v, i in mp.items()}
        opt = "(fun a b => Tree.op b a)"
        args = [LAWNAMES[inv[j]] for j in range(nv)]
    else:
        raise GenError("orientation must be 'law' or 'dual'")
    body = ("/- law: " + show_law(law) + f"   (clause model of the {orientation}) -/\n" + PRELUDE
            + "\nnamespace Tree\n\n" + model_section(lm, clause, depth) + "\nend Tree\n\n"
            + "theorem solution : Problem.AustinGoal :=\n"
            + f"  ⟨Tree, {opt}, ⟨Tree.atom 0, Tree.atom 1, Tree.atom_ne⟩,\n"
            + f"   fun {' '.join(LAWNAMES[:nv])} => (Tree.law {' '.join(args)}).symm⟩\n")
    return body


def full_file(law, clause, orientation: str = "law", depth: int = 2) -> str:
    from p8.lean_cert import problem_header
    return problem_header(law) + certificate(law, clause, orientation, depth) + FOOTER


BANNED = ["sorry", "admit", "native_decide", "unsafe", "implemented_by", "macro_rules", "macro ", "syntax ",
          "elab ", "namespace Problem"]


def scan(body: str) -> list:
    """The textual rejects of ALPS's judge (answer_spec.BANNED), applied to the submission body."""
    code = re.sub(r"/-.*?-/", " ", body, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", " ", code)
    return [t for t in BANNED if t in code]


def compile_lean(text: str, path: str, timeout: int = 100) -> dict:
    """Write `text` to `path`, run core Lean on it, and decide whether it COUNTS."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + [path], capture_output=True, text=True, timeout=timeout, encoding="utf-8",
                           errors="replace")
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -9
    axioms = None
    mm = re.search(r"'solution' depends on axioms: \[([^\]]*)\]", out)
    if mm:
        axioms = sorted(a.strip() for a in mm.group(1).split(",") if a.strip())
    elif "'solution' does not depend on any axioms" in out:
        axioms = []
    ok = (code == 0 and "error" not in out and "sorry" not in out and axioms is not None
          and set(axioms) <= ALLOWED_AXIOMS)
    return {"ok": ok, "exit": code, "axioms": axioms, "seconds": round(time.time() - t0, 2),
            "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(), "path": path.replace("\\", "/"),
            "errors": [ln[-260:] for ln in out.splitlines() if "error" in ln][:3], "output_head": out[:600]}


def certify(law_text: str, program_text: str, out_dir: str, depths=(1, 2, 3), timeout: int = 100) -> dict:
    """Check the program with the lab checker (law, then dual), generate, compile.  Returns a record."""
    law = parse_law(law_text)
    rec = {"law": law_text, "program": program_text, "ok": False}
    try:
        cl = parse_program(program_text, nvars(law))
    except Exception as e:                                  # noqa: BLE001
        rec["why"] = f"parse: {e}"
        return rec
    if len(cl) != 1:
        rec["why"] = f"{len(cl)} clauses (only single clauses are handled)"
        return rec
    orient = None
    for o, lm in (("law", law), ("dual", dual(law))):
        if nvars(lm) == nvars(law) and check_law(lm, cl)[0]:
            orient = o
            break
    if orient is None:
        rec["why"] = "clause6.check_law accepts neither the law nor its dual"
        return rec
    rec["orientation"] = orient
    rec["shape"] = shape(cl[0])
    tag = hashlib.sha1((law_text + "|" + program_text).encode("utf-8")).hexdigest()[:12]
    for d in depths:
        body = certificate(law, cl[0], orient, d)
        bad = scan(body)
        if bad:
            rec["why"] = f"banned tokens {bad}"
            return rec
        res = compile_lean(full_file(law, cl[0], orient, d), os.path.join(out_dir, f"A{tag}_d{d}.lean"), timeout)
        rec.setdefault("tries", []).append({"depth": d, **res})
        if res["ok"]:
            rec.update(ok=True, depth=d, lean=res["path"], sha256=res["sha256"], axioms=res["axioms"],
                       seconds=res["seconds"])
            return rec
    last = rec["tries"][-1]
    rec["why"] = "lean did not accept: " + (" | ".join(last["errors"]) or last["output_head"][:200])
    return rec


if __name__ == "__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser()
    ap.add_argument("--law", required=True)
    ap.add_argument("--program", required=True)
    ap.add_argument("--out", default="runs8/agents/austin-lean-b/lean")
    a = ap.parse_args()
    print(json.dumps(certify(a.law, a.program, a.out), indent=1, ensure_ascii=False))
