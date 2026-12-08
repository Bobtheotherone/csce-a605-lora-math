"""p8/austincert.py -- complete, kernel-checked Austin certificates (swarm role G1, 2026-11-20).

WHAT A CERTIFICATE IS
A law L : x = T is AUSTIN when (i) some magma with two distinct elements satisfies L and (ii) every FINITE magma
satisfying L is trivial.  An Austin certificate is ONE Lean 4 + Mathlib file per law (proofs/phase8/austin/<Tag>.lean)
in which the assembler (this file) states both halves itself, BEFORE any producer's text is read by Lean:

    namespace AustinCert.<Tag>
    abbrev Law {M : Type} (op : M → M → M) : Prop := ∀ x y z : M, x = <T with op>      -- canonical variable order
    abbrev ModelHalf : Prop := ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op
    abbrev FiniteCollapseHalf : Prop := ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b
    abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf
    end AustinCert.<Tag>
    namespace AustinCert.<Tag>.ModelPart      <model part, verbatim, imports hoisted>      end ...
    namespace AustinCert.<Tag>.CollapsePart   <finite-collapse part, verbatim>             end ...
    theorem AustinCert.<Tag>.model_half           : _root_.AustinCert.<Tag>.ModelHalf          := <bridge>
    theorem AustinCert.<Tag>.finite_collapse_half : _root_.AustinCert.<Tag>.FiniteCollapseHalf := <bridge>
    theorem AustinCert.<Tag>.austin               : _root_.AustinCert.<Tag>.Austin             := ⟨.., ..⟩
    #print axioms AustinCert.<Tag>.austin

Without a finite-collapse part the file proves model_half and the CONDITIONAL theorem
    theorem AustinCert.<Tag>.austin_of_finite_collapse (hfin : FiniteCollapseHalf) : Austin
and the claim names the external source of (ii) (ALPS admissibility).  `--core` writes a model-only file without
Mathlib (no FiniteCollapseHalf), compiled in about 1 s.

INTERFACE FOR PRODUCERS (roles B1, B2, B3: models; A1, A2, E3: finite collapse)
A part is a Lean file plus a manifest (JSON, or the same keys on the command line):
    half         "model" | "collapse"
    file         the .lean file (core Lean, or `import Mathlib` / `import Mathlib.*` lines at the top only)
    law          the law the part's theorem is about (text; parsed with protected.phase5.terms5.parse_law)
    form         model:    "alps"      theorem : Problem.AustinGoal   (ALPS answer format: p8.austin_lean_a/b/c)
                           "canonical" theorem : ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ ∀ x y .., x = ..
                           "magma"     theorem : ∀ x y .. : C, x = ..  about a carrier C and an operation; the
                                       manifest names carrier, op, elem_a, elem_b, ne (a proof of elem_a ≠ elem_b)
                 collapse: "canonical" theorem : ∀ (M : Type) [Finite M] (op : M → M → M), (∀ x y .. : M, x = ..)
                                                  → ∀ a b : M, a = b
                           "fintype"   the same with [Fintype M]
    theorem      the theorem's name relative to the part's own top level (e.g. "solution", "TM.law")
    producer     who wrote the part (role id, tool, version) -- recorded, never trusted
The part's law may be the target or its DUAL (mirror image); the assembler finds out which and writes the bridge
(opposite operation, variables permuted).  Laws are compared after canonical renaming; anything else is refused.
Every statement in a part is checked by the Lean kernel through the bridge: a part that proves something else does
not compile.  A part may not contain: sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, partial,
macro, syntax, elab, notation, infix/prefix/postfix, run_cmd/run_tac/run_elab/run_meta, initialize, #eval, #exit,
_root_, export, open private, `Lean.`, `AustinCert`, imports below the top, or set_option outside a whitelist
(maxHeartbeats, maxRecDepth, synthInstance.*, linter.*, pp.*, trace.*, autoImplicit, relaxedAutoImplicit).
VERIFIED means: `lake env lean` (MDProofs, Lean v4.35.0 + Mathlib) exits 0 with no error and no sorry, and
`#print axioms AustinCert.<Tag>.austin` lists only propext, Classical.choice, Quot.sound; the file's sha256 is
recorded in proofs/phase8/austin/registry.jsonl together with each part's sha256 and producer.

MINIMAL FINITE-COLLAPSE METHOD (`fc`; G1's own, general, developed on public non-target laws only)
If one factor A of the outer product of T contains no x (x = A * B or x = B * A), then for every value of A's
variables the map s -> A*s (or s -> s*A) is onto (its preimage of x is B), hence one-to-one on a finite carrier
(Mathlib: Finite.injective_iff_surjective).  The prover instantiates the law over a bounded universe of ground terms
in two fresh elements a, b, closes the instances under congruence AND that cancellation (an E-graph with a
proof forest), and, if a ~ b, writes an explicit Lean proof: each merge becomes a `have` whose proof is a law
instance, congruence (congr/congrArg) or cancellation (the injectivity hypothesis applied to a chain of earlier
haves).  No tactic search runs in Lean apart from `intro`/`exact`.  Sound by construction; incomplete.

CLI (from lab/, PYTHONPATH as usual):
  python -m p8.austincert fc --law "x = ..." [--levels 0,1,2] [--out part.lean]
  python -m p8.austincert model --law "x = ..." --program "..." [--orientation law|dual] --out part.lean
  python -m p8.austincert model --law "x = ..." --term-model --out part.lean
  python -m p8.austincert assemble --law "x = ..." --tag E25964 --model m.json [--collapse c.json] [--core]
  python -m p8.austincert proto            end-to-end on the public KNOWN_AUSTIN_10 laws (development only)
  python -m p8.austincert table            the registry as a table
Human-written machinery (credit, INVARIANTS A1): this file, written by the G1 agent; it proposes no construction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime
from itertools import product
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, dual, mirror, var_list, is_var, class_key

LAB = Path(__file__).resolve().parents[1]
LEAN = r"C:\Users\dimen\.elan\bin\lean.exe"
TOOLCHAIN = "+leanprover/lean4:v4.35.0"
LAKE = r"C:\Users\dimen\.elan\bin\lake.exe"
MDPROOFS = Path(r"C:\Users\dimen\mdtools\lean\MDProofs")
OUTDIR = LAB / "proofs" / "phase8" / "austin"
PARTS = OUTDIR / "parts"
REGISTRY = OUTDIR / "registry.jsonl"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMES = "xyzwuv"
VERSION = "austincert v1.1 (G1, 2026-11-20)"
# 13:20: the statements need only `Finite` (and the bridges `Finite.injective_iff_surjective`, `Fintype.ofFinite`).
# These two modules cost about 2 GB and a minute under load, `import Mathlib` about 6.6 GB and several minutes
# (measured: runs8/swarm/G1/lean_probe/min_import.lean).  A part that imports all of Mathlib still gets it.
BASE_IMPORTS = ["Mathlib.Data.Fintype.Card", "Mathlib.Data.Fintype.EquivFin"]


class CertError(Exception):
    pass


def now() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def sha_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


# ===================================================================================== laws and their Lean statements
def nvars(law) -> int:
    return len(var_list(law[1], var_list(law[0])))


def lean_term(t, names=NAMES, op="op") -> str:
    if is_var(t):
        return names[t]
    return f"({op} {lean_term(t[0], names, op)} {lean_term(t[1], names, op)})"


def law_prop(law, typ="M", op="op") -> str:
    nv = nvars(law)
    if nv > len(NAMES):
        raise CertError(f"more than {len(NAMES)} variables")
    return f"∀ {' '.join(NAMES[:nv])} : {typ}, {lean_term(law[0], op=op)} = {lean_term(law[1], op=op)}"


def check_tag(tag: str) -> str:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,40}", tag or ""):
        raise CertError(f"bad tag {tag!r}: letters, digits, underscore; starts with a letter")
    return tag


def default_tag(law) -> str:
    return "L" + sha_text(show_law(law))[:10]


def dual_perm(target):
    """rho: target variable -> variable index in dual(target) (canonical renaming of the mirror image)."""
    m = mirror(target[0]), mirror(target[1])
    return {v: i for i, v in enumerate(var_list(m[1], var_list(m[0])))}


def orientation_of(part_law, target) -> str:
    if part_law == target:
        return "law"
    if part_law == dual(target):
        return "dual"
    raise CertError(f"the part's law {show_law(part_law)} is neither the target {show_law(target)} nor its dual")


def statement_block(law, tag: str, core: bool = False) -> str:
    ns = f"AustinCert.{tag}"
    s = f"""namespace {ns}

/-- The law `{show_law(law)}` as a property of a magma `(M, op)`; variables in first-occurrence order. -/
abbrev Law {{M : Type}} (op : M → M → M) : Prop :=
  {law_prop(law)}

/-- (i) The law has a nontrivial model: a magma with two distinct elements that satisfies it. -/
abbrev ModelHalf : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op
"""
    if not core:
        s += """
/-- (ii) Every finite magma that satisfies the law is trivial. -/
abbrev FiniteCollapseHalf : Prop :=
  ∀ (M : Type) [Finite M] (op : M → M → M), Law op → ∀ a b : M, a = b

/-- Austin: a nontrivial model exists, and every finite model is trivial. -/
abbrev Austin : Prop := ModelHalf ∧ FiniteCollapseHalf
"""
    return s + f"\nend {ns}\n"


# ===================================================================================== parts: loading and screening
BANNED_WORDS = ["sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by", "extern", "partial",
                "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix", "infixl", "infixr",
                "prefix", "postfix", "run_cmd", "run_tac", "run_elab", "run_meta", "initialize",
                "builtin_initialize", "_root_", "export", "AustinCert", "ofReduceBool", "ofReduceNat"]
BANNED_RE = [re.compile(r"(?<![A-Za-z0-9_.'])" + re.escape(w) + r"(?![A-Za-z0-9_'])") for w in BANNED_WORDS]
BANNED_RAW = ["#eval", "#exit", "open private", "Lean.", "debug.", "@[extern", "@[implemented_by"]
SET_OPTION_OK = ("maxHeartbeats", "maxRecDepth", "synthInstance.", "linter.", "pp.", "trace.", "autoImplicit",
                 "relaxedAutoImplicit")


def strip_comments(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:                                      # nested /- -/ comments, then -- line comments
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        else:
            out.append(src[i])
            i += 1
    return re.sub(r"--[^\n]*", " ", "".join(out))


def split_imports(src: str):
    """(imports, body): leading `import` lines (after comments/blank lines) are hoisted; any later import is an
    error.  Only Mathlib imports are accepted."""
    lines = src.splitlines()
    imports, i = [], 0
    in_comment = False
    while i < len(lines):
        s = lines[i].strip()
        if in_comment:
            if "-/" in s:
                in_comment = False
            i += 1
            continue
        if s.startswith("/-") and "-/" not in s[2:]:
            in_comment = True
            i += 1
            continue
        if not s or s.startswith("--") or (s.startswith("/-") and s.endswith("-/")):
            i += 1
            continue
        if s.startswith("import "):
            for mod in s[len("import "):].split():
                if not (mod == "Mathlib" or mod.startswith("Mathlib.")):
                    raise CertError(f"import {mod} is not allowed (Mathlib only)")
                imports.append(mod)
            lines[i] = ""
            i += 1
            continue
        break
    body = "\n".join(lines)
    if re.search(r"^\s*import\s", strip_comments(body), flags=re.M):
        raise CertError("an import below the top of the part")
    return imports, body


def screen(body: str) -> list:
    code = strip_comments(body)
    bad = [w for w, rx in zip(BANNED_WORDS, BANNED_RE) if rx.search(code)]
    bad += [w for w in BANNED_RAW if w in code]
    for m in re.finditer(r"set_option\s+([A-Za-z0-9_.]+)", code):
        if not m.group(1).startswith(SET_OPTION_OK):
            bad.append(f"set_option {m.group(1)}")
    opened = []
    for m in re.finditer(r"^\s*(?:noncomputable\s+|public\s+)?(namespace|section|mutual|end)\b[ \t]*([A-Za-z0-9_.]*)",
                         code, flags=re.M):
        kw, name = m.group(1), m.group(2)
        if kw == "mutual":
            opened.append("")
        elif kw in ("namespace", "section"):
            opened.append(name)
        elif not opened:
            bad.append(f"unbalanced end {name}")
        else:
            top = opened.pop()
            if name and name != top and not top.endswith("." + name) and not name.endswith(top):
                bad.append(f"end {name} closes {top}")
    if opened:
        bad.append(f"unclosed namespace/section {opened}")
    return bad


def load_part(spec: dict, target) -> dict:
    """Normalise a part manifest: read the file, check the law and its orientation, screen the text."""
    p = dict(spec)
    if p.get("half") not in ("model", "collapse"):
        raise CertError("half must be 'model' or 'collapse'")
    path = Path(p["file"])
    if not path.is_absolute():
        path = LAB / path
    src = path.read_text(encoding="utf-8")
    p["file"] = str(path)
    p["sha256"] = sha_text(src)
    p["imports"], p["body"] = split_imports(src)
    bad = screen(p["body"])
    if bad:
        raise CertError(f"{p['half']} part {path.name}: refused tokens {bad}")
    plaw = parse_law(p["law"])
    p["orientation"] = orientation_of(plaw, target)
    forms = {"model": ("alps", "canonical", "magma"), "collapse": ("canonical", "fintype")}[p["half"]]
    if p.get("form") not in forms:
        raise CertError(f"{p['half']} form must be one of {forms}")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", p.get("theorem", "")):
        raise CertError("theorem must be a Lean name")
    if p["form"] == "magma":
        for k in ("carrier", "op", "elem_a", "elem_b", "ne"):
            if not p.get(k):
                raise CertError(f"form 'magma' needs '{k}'")
        # these strings are pasted into the bridge: names and numerals only, and a fixed menu for the proof of a ≠ b
        name = r"[A-Za-z_][A-Za-z0-9_.']*"
        for k in ("carrier", "op"):
            if not re.fullmatch(name, p[k]):
                raise CertError(f"'{k}' must be a Lean name")
        for k in ("elem_a", "elem_b"):
            if not re.fullmatch(rf"{name}( [0-9]+)*", p[k]):
                raise CertError(f"'{k}' must be a Lean name applied to numerals")
        if p["ne"] not in ("by decide", "by simp", "by intro h; cases h") and not re.fullmatch(name, p["ne"]):
            raise CertError("'ne' must be 'by decide', 'by simp', 'by intro h; cases h' or a Lean name")
    return p


# ===================================================================================== bridges and assembly
def _args_dual_model(target) -> str:
    """arguments for the dual law's hypothesis, in the dual's binder order, named by target variables"""
    rho = dual_perm(target)
    inv = {i: v for v, i in rho.items()}
    return " ".join(NAMES[inv[j]] for j in range(nvars(target)))


def _args_dual_collapse(target) -> str:
    """arguments for the target law's hypothesis h, in the target's binder order, named by dual binders"""
    rho = dual_perm(target)
    return " ".join(NAMES[rho[v]] for v in range(nvars(target)))


def model_bridge(part: dict, target, tag: str) -> str:
    R = f"_root_.AustinCert.{tag}"
    P = f"{R}.ModelPart"
    thm = f"{P}.{part['theorem']}"
    binders = " ".join(NAMES[:nvars(target)])
    if part["form"] in ("alps", "canonical"):
        if part["orientation"] == "law":
            body = f"  {thm}"
        else:
            body = (f"  match {thm} with\n"
                    f"  | ⟨M, op, hne, hl⟩ => ⟨M, fun a b => op b a, hne, fun {binders} => hl {_args_dual_model(target)}⟩")
    else:
        C, O = f"{P}.{part['carrier']}", f"{P}.{part['op']}"
        ea, eb = f"{P}.{part['elem_a']}", f"{P}.{part['elem_b']}"
        opt = O if part["orientation"] == "law" else f"(fun a b => {O} b a)"
        args = binders if part["orientation"] == "law" else _args_dual_model(target)
        ne = part["ne"].replace("@P.", f"{P}.")
        body = f"  ⟨{C}, {opt}, ⟨{ea}, {eb}, {ne}⟩, fun {binders} => {thm} {args}⟩"
    return f"theorem AustinCert.{tag}.model_half : {R}.ModelHalf :=\n{body}\n"


def collapse_bridge(part: dict, target, tag: str) -> str:
    R = f"_root_.AustinCert.{tag}"
    thm = f"{R}.CollapsePart.{part['theorem']}"
    inst = "inst" if part["form"] == "canonical" else "(Fintype.ofFinite M)"
    if part["orientation"] == "law":
        body = f"  fun M inst op h => @{thm} M {inst} op h"
    else:
        binders = " ".join(NAMES[:nvars(target)])
        body = (f"  fun M inst op h => @{thm} M {inst} (fun a b => op b a)\n"
                f"    (fun {binders} => h {_args_dual_collapse(target)})")
    return f"theorem AustinCert.{tag}.finite_collapse_half : {R}.FiniteCollapseHalf :=\n{body}\n"


def assemble(target_text: str, tag: str, model: dict, collapse: dict | None = None, core: bool = False,
             meta: dict | None = None):
    """(Lean text, record).  model/collapse: part manifests (see the module docstring)."""
    target = parse_law(target_text)
    if not (is_var(target[0]) and not is_var(target[1])):
        raise CertError("the law must have the shape x = T")
    tag = check_tag(tag)
    mp = load_part(model, target)
    cp = load_part(collapse, target) if collapse else None
    if core and (cp or mp["imports"]):
        raise CertError("--core: a model part without imports and no finite-collapse part")
    imports = [] if core else sorted(set(BASE_IMPORTS + mp["imports"] + (cp["imports"] if cp else [])))
    if "Mathlib" in imports:
        imports = ["Mathlib"]
    meta = dict(meta or {})
    kind = "core-model" if core else ("full" if cp else "model+conditional")
    head = [f"import {m}" for m in imports]

    def safe(s) -> str:
        """text placed inside the header comment can neither close nor nest it (a producer string with '-/' could
        otherwise inject commands, e.g. set_option debug.skipKernelTC, before the statements)"""
        return str(s).replace("-/", "- /").replace("/-", "/ -")
    doc = [f"/-!\n# Austin certificate {tag}: `{show_law(target)}`\n",
           f"Assembled by p8/austincert.py ({VERSION}) at {now()} (system clock).  Kind: {kind}.",
           f"Class key (renaming, duality): `{class_key(target)}`."]
    for k, v in meta.items():
        doc.append(safe(f"{k}: {v}"))
    for p in (mp, cp):
        if p:
            doc.append(safe(f"{p['half']} part: {Path(p['file']).name}  sha256 {p['sha256']}  form {p['form']}  "
                            f"orientation {p['orientation']}  producer: {p.get('producer', '?')}"))
    doc.append("The statements below are written by the assembler before any part; the parts are checked through "
               "the bridges at the end.\n-/\n")
    out = []
    if head:
        out.append("\n".join(head) + "\n")
    out.append("\n".join(doc))
    out.append(statement_block(target, tag, core))
    for p, nm in ((mp, "ModelPart"), (cp, "CollapsePart")):
        if p:
            out.append(f"namespace AustinCert.{tag}.{nm}\n\n{p['body'].strip()}\n\nend AustinCert.{tag}.{nm}\n")
    out.append(model_bridge(mp, target, tag))
    thms = [f"AustinCert.{tag}.model_half"]
    R = f"_root_.AustinCert.{tag}"
    if cp:
        out.append(collapse_bridge(cp, target, tag))
        out.append(f"theorem AustinCert.{tag}.austin : {R}.Austin :=\n"
                   f"  ⟨{R}.model_half, {R}.finite_collapse_half⟩\n")
        thms = [f"AustinCert.{tag}.austin"] + thms
    elif not core:
        out.append(f"theorem AustinCert.{tag}.austin_of_finite_collapse (hfin : {R}.FiniteCollapseHalf) :\n"
                   f"    {R}.Austin :=\n  ⟨{R}.model_half, hfin⟩\n")
        thms.append(f"AustinCert.{tag}.austin_of_finite_collapse")
    out.append("\n".join(f"#print axioms {t}" for t in thms) + "\n")
    text = "\n".join(out)
    rec = {"tag": tag, "law": show_law(target), "class_key": class_key(target), "kind": kind,
           "imports": imports, "theorems": thms, "assembled": now(), "assembler": VERSION,
           "parts": [{k: p.get(k) for k in ("half", "file", "sha256", "form", "orientation", "theorem", "producer",
                                            "law")} for p in (mp, cp) if p]}
    rec.update({k: v for k, v in meta.items() if k not in rec})
    return text, rec


# ===================================================================================== Lean as the acceptor
def run_lean(path: Path, mathlib: bool, timeout: int) -> dict:
    path = Path(path).resolve()
    if mathlib:
        cmd, cwd = [LAKE, "env", "lean", str(path)], str(MDPROOFS)
    else:
        cmd, cwd = [LEAN, TOOLCHAIN, str(path)], None
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout,
                           cwd=cwd)
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -9
    return {"exit": code, "seconds": round(time.time() - t0, 1), "output": out}


def axioms_of(out: str, name: str):
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", out, flags=re.S)
    if m:
        return sorted(a.strip() for a in m.group(1).split(",") if a.strip())
    if f"'{name}' does not depend on any axioms" in out:
        return []
    return None


def judge(res: dict, theorems: list) -> dict:
    out = res["output"]
    errs = [ln for ln in out.splitlines() if re.search(r"\berror\b", ln)]
    ax = {t: axioms_of(out, t) for t in theorems}
    why = None
    if res["exit"] != 0 or errs:
        why = "lean error" if res["output"] != "TIMEOUT" else "timeout"
    elif "sorry" in out:
        why = "sorry"
    elif any(v is None for v in ax.values()):
        why = "no axiom report"
    elif any(set(v) - ALLOWED_AXIOMS for v in ax.values()):
        why = "axioms outside propext, Classical.choice, Quot.sound"
    return {"ok": why is None, "why": why or "ok", "axioms": ax, "errors": [e[-300:] for e in errs[:5]],
            "lean_seconds": res["seconds"], "exit": res["exit"]}


def toolchain_info() -> dict:
    info = {"lean": "leanprover/lean4:v4.35.0"}
    try:
        man = json.loads((MDPROOFS / "lake-manifest.json").read_text(encoding="utf-8"))
        for pk in man.get("packages", []):
            if pk.get("name") == "mathlib":
                info["mathlib_rev"] = pk.get("rev")
    except Exception as e:                                                   # noqa: BLE001
        info["mathlib_rev"] = f"unknown ({type(e).__name__})"
    return info


def certify(target_text: str, tag: str, model: dict, collapse: dict | None = None, core: bool = False,
            meta: dict | None = None, out_path: Path | None = None, timeout: int = 1500, register: bool = True) -> dict:
    """assemble, write, compile, judge, record."""
    text, rec = assemble(target_text, tag, model, collapse, core, meta)
    out_path = Path(out_path) if out_path else OUTDIR / f"{tag}{'_core' if core else ''}.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(text, encoding="utf-8", newline="\n")
    rec.update(file=str(out_path.relative_to(LAB)).replace("\\", "/") if str(out_path).startswith(str(LAB))
               else str(out_path), sha256=sha_text(text), bytes=len(text.encode("utf-8")))
    res = run_lean(out_path, mathlib=not core, timeout=timeout)
    rec.update(judge(res, rec["theorems"]))
    rec.update(toolchain_info())
    rec["checked"] = now()
    if not rec["ok"]:
        rec["output_head"] = res["output"][:2000]
    rec["claim"] = claim_text(rec)
    if register:
        REGISTRY.parent.mkdir(parents=True, exist_ok=True)
        with REGISTRY.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return rec


def claim_text(rec: dict) -> str:
    """The exact wording of the claim a registry record supports (A2, A7)."""
    law, tag = rec["law"], rec["tag"]
    who = "; ".join(f"{p['half']} half by {p.get('producer', '?')}" for p in rec.get("parts", []))
    if not rec.get("ok"):
        return f"NOT VERIFIED: Lean did not accept the certificate for {law} ({rec.get('why')})."
    sha = rec["sha256"][:16]
    if rec["kind"] == "full":
        return (f"VERIFIED (Lean 4 kernel, Mathlib {str(rec.get('mathlib_rev', '?'))[:12]}): {law} is Austin -- it "
                f"has a nontrivial model and every finite model is trivial.  Theorem AustinCert.{tag}.austin, file "
                f"{rec['file']} sha256 {sha}..., axioms {rec['axioms'].get(f'AustinCert.{tag}.austin')}.  {who}.  "
                f"Novelty: not claimed here; public-record check (A7) is separate.")
    ext = rec.get("finite_source") or "an external proof that every finite model is trivial"
    return (f"VERIFIED (Lean 4 kernel): {law} has a nontrivial model (AustinCert.{tag}.model_half, file "
            f"{rec['file']} sha256 {sha}...).  NOT verified by this lab: that every finite model is trivial; "
            f"source: {ext}.  Hence: Austin CONDITIONAL on that external certificate"
            + (" (the file proves austin_of_finite_collapse : FiniteCollapseHalf -> Austin)." if rec["kind"] !=
               "core-model" else ".") + f"  {who}.")


# ===================================================================================== minimal finite-collapse prover
class EGraph:
    """Hash-consed ground terms over atoms with one binary symbol; congruence closure with a proof forest
    (Nieuwenhuis-Oliveras) and one more rule, cancellation: op(u,s) ~ op(u',t), u ~ u', u in an injective class
    => s ~ t (and the mirror rule for right factors)."""

    def __init__(self):
        self.key2id, self.kids, self.name, self.uf, self.csize = {}, [], [], [], []
        self.members, self.uses, self.pf, self.tsize = [], [], [], []
        self.sig, self.edges, self.pending = {}, [], []

    def _new(self, kids, nm, ts):
        i = len(self.kids)
        self.kids.append(kids)
        self.name.append(nm)
        self.uf.append(i)
        self.csize.append(1)
        self.members.append([i])
        self.uses.append([])
        self.pf.append(None)
        self.tsize.append(ts)
        return i

    def find(self, x):
        uf = self.uf
        r = x
        while uf[r] != r:
            r = uf[r]
        while uf[x] != r:
            uf[x], x = r, uf[x]
        return r

    def atom(self, nm):
        k = ("atom", nm)
        if k not in self.key2id:
            self.key2id[k] = self._new(None, nm, 0)
        return self.key2id[k]

    def op(self, l, r):
        k = (l, r)
        i = self.key2id.get(k)
        if i is not None:
            return i
        i = self._new(k, None, self.tsize[l] + self.tsize[r] + 1)
        self.key2id[k] = i
        fl, fr = self.find(l), self.find(r)
        self.uses[fl].append(i)
        if fr != fl:
            self.uses[fr].append(i)
        m = self.sig.get((fl, fr))
        if m is None:
            self.sig[(fl, fr)] = i
        else:
            self.pending.append((i, m, ("cong",)))
        return i

    def term(self, t, env):
        if is_var(t):
            return env[t]
        return self.op(self.term(t[0], env), self.term(t[1], env))

    def _link(self, x, y, eid):
        node, link = x, self.pf[x]
        self.pf[x] = None
        while link is not None:
            parent, e = link
            nxt = self.pf[parent]
            self.pf[parent] = (node, e)
            node, link = parent, nxt
        self.pf[x] = (y, eid)

    def propagate(self):
        while self.pending:
            x, y, reason = self.pending.pop()
            rx, ry = self.find(x), self.find(y)
            if rx == ry:
                continue
            eid = len(self.edges)
            self.edges.append((x, y, reason))
            self._link(x, y, eid)
            if self.csize[rx] > self.csize[ry]:
                rx, ry = ry, rx
            self.uf[rx] = ry
            self.csize[ry] += self.csize[rx]
            self.members[ry].extend(self.members[rx])
            self.members[rx] = []
            for u in self.uses[rx]:
                l, r = self.kids[u]
                sk = (self.find(l), self.find(r))
                m = self.sig.get(sk)
                if m is None:
                    self.sig[sk] = u
                elif self.find(m) != self.find(u):
                    self.pending.append((u, m, ("cong",)))
            self.uses[ry].extend(self.uses[rx])
            self.uses[rx] = []

    def path(self, u, v):
        """[(from, to, eid)] along the proof forest from u to v (same class)."""
        if u == v:
            return []
        anc, chain_u, n = {}, [u], u
        while True:
            anc[n] = len(chain_u) - 1
            link = self.pf[n]
            if link is None:
                break
            n = link[0]
            chain_u.append(n)
        chain_v, n = [v], v
        while n not in anc:
            link = self.pf[n]
            if link is None:
                raise CertError("explain: nodes are not connected")
            n = link[0]
            chain_v.append(n)
        steps = [(chain_u[i], chain_u[i + 1], self.pf[chain_u[i]][1]) for i in range(anc[n])]
        down = [(chain_v[i + 1], chain_v[i], self.pf[chain_v[i]][1]) for i in range(len(chain_v) - 1)]
        return steps + list(reversed(down))

    def rep(self, c):
        return min(self.members[c], key=lambda i: (self.tsize[i], i))

    def match(self, pat, c, bind, limit=64):
        """one binding (pattern variable -> class) under which some member of class c is an instance of pat"""
        if is_var(pat):
            if pat in bind:
                return bind if bind[pat] == c else None
            b2 = dict(bind)
            b2[pat] = c
            return b2
        for mem in self.members[c][:limit]:
            k = self.kids[mem]
            if k is None:
                continue
            b1 = self.match(pat[0], self.find(k[0]), bind, limit)
            if b1 is None:
                continue
            b2 = self.match(pat[1], self.find(k[1]), b1, limit)
            if b2 is not None:
                return b2
        return None


def fc_shape(law) -> dict:
    """which outer factors are free of x (each gives an onto, hence on finite carriers one-to-one, translation)"""
    x, T = law
    if is_var(T):
        raise CertError("x = variable")
    sides = {}
    if x not in var_list(T[0]):
        sides["L"] = T[0]
    if x not in var_list(T[1]):
        sides["R"] = T[1]
    return sides


def _by_total_size(groups, nv, cap):
    """(assignments, truncated): tuples of nodes (one per law variable) in increasing total size, whole size layers
    only, at most `cap` of them"""
    out, sizes = [], range(len(groups))
    for s in range((len(groups) - 1) * nv + 1):
        vecs = [v for v in product(sizes, repeat=nv) if sum(v) == s]
        n = 0
        for v in vecs:
            m = 1
            for i in v:
                m *= len(groups[i])
            n += m
        if len(out) + n > cap:
            return out, True
        for v in vecs:
            out.extend(product(*[groups[i] for i in v]))
    return out, False


def fc_search(law, levels=(0, 1, 2), max_instances=60000, time_limit=120.0, max_passes=60, truncate=False):
    """Ground cancellative congruence closure.  Returns a dict with ok, the E-graph and the level, or why not.
    truncate=False (v1): a level whose full instance set exceeds the cap ends the search.  truncate=True (v2): such a
    level uses the instances of smallest total size (whole layers) up to the cap."""
    t0 = time.time()
    sides = fc_shape(law)
    if not sides:
        return {"ok": False, "why": "no factor of the outer product is free of x: no onto translation"}
    nv = nvars(law)
    x, T = law
    last = None
    for k in levels:
        eg = EGraph()
        a, b = eg.atom("a"), eg.atom("b")
        lv = [[a, b]]
        for n in range(1, k + 1):
            lv.append([eg.op(l, r) for i in range(n) for l in lv[i] for r in lv[n - 1 - i]])
        U = [t for row in lv for t in row]
        n_inst = len(U) ** nv
        cut = False
        if n_inst > max_instances:
            if not truncate:
                last = {"ok": False, "why": f"level {k}: {n_inst} instances exceed the cap {max_instances}",
                        "level": k}
                break
            assigns, cut = _by_total_size(lv, nv, max_instances)
            n_inst = len(assigns)
        else:
            assigns = product(U, repeat=nv)
        for args in assigns:
            env = dict(enumerate(args))
            eg.pending.append((args[x], eg.term(T, env), ("inst", args)))
            eg.propagate()
        eg.propagate()
        passes = 0
        while eg.find(a) != eg.find(b) and passes < max_passes and time.time() - t0 < time_limit:
            passes += 1
            if not _cancel_pass(eg, sides):
                break
        st = {"level": k, "universe": len(U), "instances": n_inst, "truncated": cut, "nodes": len(eg.kids),
              "merges": len(eg.edges), "passes": passes, "seconds": round(time.time() - t0, 2)}
        if eg.find(a) == eg.find(b):
            return {"ok": True, "eg": eg, "a": a, "b": b, "sides": sides, **st}
        last = {"ok": False, "why": "a ~ b not derived", **st}
        if time.time() - t0 > time_limit:
            last["why"] = "time limit"
            break
    return last


def _cancel_pass(eg: EGraph, sides: dict) -> bool:
    """one round of the cancellation rule over all product nodes; True if something merged"""
    before = len(eg.edges)
    for side, A in sides.items():
        cache = {}
        nodes = [i for i in range(len(eg.kids)) if eg.kids[i] is not None]
        # 1. classes that contain an instance of A: build that instance (a node) so the proof can name it
        for n in nodes:
            l, r = eg.kids[n]
            c = eg.find(l if side == "L" else r)
            if c in cache:
                continue
            bind = eg.match(A, c, {})
            if bind is None:
                cache[c] = None
                continue
            env = {v: eg.rep(cl) for v, cl in bind.items()}
            cache[c] = (eg.term(A, env), tuple(env[v] for v in sorted(env)))
        eg.propagate()
        byroot = {}
        for cc, inf in cache.items():
            if inf is not None and eg.find(inf[0]) == eg.find(cc):
                byroot.setdefault(eg.find(cc), inf)
        # 2. two products in one class with the same injective factor: their other factors merge
        tbl = {}
        for n in nodes:
            l, r = eg.kids[n]
            fac, oth = (l, r) if side == "L" else (r, l)
            c = eg.find(fac)
            info = byroot.get(c)
            if info is None:
                continue
            key = (eg.find(n), c)
            m = tbl.get(key)
            if m is None:
                tbl[key] = n
                continue
            mo = eg.kids[m][1] if side == "L" else eg.kids[m][0]
            if eg.find(mo) != eg.find(oth):
                eg.pending.append((mo, oth, ("inj", side, m, n, info[0], info[1])))
        eg.propagate()
    return len(eg.edges) > before


class LeanProof:
    """explicit Lean proof terms from the proof forest"""

    def __init__(self, eg: EGraph, hyp_law="h", hyp_inj=None):
        self.eg, self.h, self.hinj = eg, hyp_law, hyp_inj or {}
        self.lines, self.done, self.s_memo = [], {}, {}

    def s(self, n) -> str:
        if n in self.s_memo:
            return self.s_memo[n]
        k = self.eg.kids[n]
        out = self.eg.name[n] if k is None else f"(op {self.s(k[0])} {self.s(k[1])})"
        self.s_memo[n] = out
        return out

    def eq(self, u, v) -> str:
        steps = self.eg.path(u, v)
        if not steps:
            return f"(Eq.refl {self.s(u)})"
        parts = []
        for a, b, eid in steps:
            nm = self.edge(eid)
            x, y, _ = self.eg.edges[eid]
            parts.append(nm if (x, y) == (a, b) else f"{nm}.symm")
        p = parts[0]
        for q in parts[1:]:
            p = f"({p}.trans {q})"
        return p

    def edge(self, eid) -> str:
        if eid in self.done:
            return self.done[eid]
        x, y, reason = self.eg.edges[eid]
        kind = reason[0]
        if kind == "inst":
            pr = f"{self.h} {' '.join(self.s(t) for t in reason[1])}"
        elif kind == "cong":
            (l1, r1), (l2, r2) = self.eg.kids[x], self.eg.kids[y]
            if l1 == l2:
                pr = f"congrArg (op {self.s(l1)}) {self.eq(r1, r2)}"
            elif r1 == r2:
                pr = f"congrArg (fun t => op t {self.s(r1)}) {self.eq(l1, l2)}"
            else:
                pr = f"congr (congrArg op {self.eq(l1, l2)}) {self.eq(r1, r2)}"
        else:
            _, side, m, n, ainst, binds = reason
            (lm, rm), (ln, rn) = self.eg.kids[m], self.eg.kids[n]
            if side == "L":
                c1 = f"(congrArg (fun t => op t {self.s(rm)}) {self.eq(ainst, lm)})"
                c3 = f"(congrArg (fun t => op t {self.s(rn)}) {self.eq(ln, ainst)})"
            else:
                c1 = f"(congrArg (op {self.s(lm)}) {self.eq(ainst, rm)})"
                c3 = f"(congrArg (op {self.s(ln)}) {self.eq(rn, ainst)})"
            chain = f"({c1}.trans ({self.eq(m, n)}.trans {c3}))"
            pr = f"{self.hinj[side]} {' '.join(self.s(t) for t in binds)} _ _ {chain}"
        nm = f"e{eid}"
        self.lines.append(f"have {nm} : {self.s(x)} = {self.s(y)} := {pr}")
        self.done[eid] = nm
        return nm


def fc_lean(law, found: dict, theorem="finite_collapse", producer="p8/austincert.py fc") -> str:
    """the finite-collapse part (form 'canonical') for `law` from a successful fc_search"""
    eg, sides = found["eg"], found["sides"]
    x, T = law
    nv = nvars(law)
    hyp = {}
    inj_lines = []
    for side, A in sides.items():
        av = sorted(set(var_list(A)))
        ps = {v: f"p{i}" for i, v in enumerate(av)}
        names = {**{v: ps[v] for v in av}, x: "q"}
        A_s = lean_term(A, names=_NameMap(names))
        args = " ".join(names.get(v, "q") for v in range(nv))
        f = f"op {A_s}" if side == "L" else f"fun s => op s {A_s}"
        stmt_l = f"op {A_s} s = op {A_s} t" if side == "L" else f"op s {A_s} = op t {A_s}"
        nm = f"hinj{side}"
        hyp[side] = nm
        binders = " ".join(ps[v] for v in av)
        inj_lines += [f"have {nm} : ∀ ({binders + ' ' if binders else ''}s t : M), {stmt_l} → s = t := by",
                      (f"  intro {binders}" if binders else "  skip"),
                      f"  exact (Finite.injective_iff_surjective (f := {f})).mpr (fun q => ⟨_, (h {args}).symm⟩)"]
    lp = LeanProof(eg, "h", hyp)
    final = lp.eq(found["a"], found["b"])
    st = {k: found.get(k) for k in ("level", "universe", "instances", "truncated", "nodes", "merges", "passes",
                                     "seconds")}
    body = [f"intro M inst op h a b"] + inj_lines + lp.lines + [f"exact {final}"]
    return (f"import Mathlib.Data.Fintype.Card\n\n/-!\nFinite-collapse part for `{show_law(law)}`, written by {producer} ({VERSION}) at "
            f"{now()}.\nMethod: onto translations ({', '.join(sorted(sides))}) are one-to-one on a finite carrier; "
            f"ground cancellative congruence closure over terms in a, b.\nSearch: {json.dumps(st)}; "
            f"{len(lp.lines)} merges used.\n-/\n\n"
            f"theorem {theorem} : ∀ (M : Type) [Finite M] (op : M → M → M),\n"
            f"    ({law_prop(law)}) → ∀ a b : M, a = b := by\n" + "\n".join("  " + ln for ln in body) + "\n")


class _NameMap:
    def __init__(self, m):
        self.m = m

    def __getitem__(self, v):
        return self.m[v]


# ===================================================================================== model parts from lab tools
def model_part_clause(law_text: str, program: str, orientation: str = "law", depth: int = 2) -> tuple:
    """(Lean text, manifest fields) for a single-clause program: p8.austin_lean_a (premise-free) or
    p8.austin_lean_b (premises; inversion depth `depth`).  Both write ALPS's Problem.AustinGoal for the TARGET law
    (form 'alps')."""
    from protected.phase6.clausedsl6 import parse_program
    target = parse_law(law_text)
    lm = target if orientation == "law" else dual(target)
    cl = parse_program(program, nvars(lm))
    if len(cl) != 1:
        raise CertError("single-clause programs only (multi-clause: another producer)")
    if not cl[0].prem:
        from p8 import austin_lean_a
        text, _ = austin_lean_a.full_file(law_text, program, orientation=orientation)
        prod = "p8/austin_lean_a.py (premise-free clause)"
    else:
        from p8 import austin_lean_b
        text = austin_lean_b.full_file(target, cl[0], orientation, depth)
        prod = f"p8/austin_lean_b.py (clause with premises, depth {depth})"
    return text, {"half": "model", "form": "alps", "theorem": "solution", "law": law_text,
                  "producer": f"{prod}; program {program} ({orientation})"}


def model_part_term(law_text: str, ns: str = "TM") -> tuple:
    """(Lean text, manifest fields) for the term model of p8.leanmodel9 (completion of the law alone)."""
    from p8 import leanmodel9
    text, info = leanmodel9.emit(law_text, ns)
    return text, {"half": "model", "form": "magma", "theorem": f"{ns}.law", "law": law_text,
                  "carrier": f"{ns}.Tr", "op": f"{ns}.op", "elem_a": f"{ns}.Tr.leaf 0", "elem_b": f"{ns}.Tr.leaf 1",
                  "ne": "by decide", "producer": f"p8/leanmodel9.py term model {info}"}


# ===================================================================================== commands
def _write_part(text: str, manifest: dict, out: Path) -> dict:
    out = Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8", newline="\n")
    manifest = dict(manifest, file=str(out), sha256=sha_text(text), written=now())
    out.with_suffix(".json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False), encoding="utf-8")
    return manifest


def cmd_fc(a):
    law = parse_law(a.law)
    lv = tuple(int(v) for v in a.levels.split(","))
    r = fc_search(law, levels=lv, max_instances=a.max_instances, time_limit=a.time_limit, truncate=a.truncate)
    summ = {k: v for k, v in r.items() if k not in ("eg", "a", "b")}
    if r["ok"] and a.out:
        text = fc_lean(law, r)
        man = _write_part(text, {"half": "collapse", "form": "canonical", "theorem": "finite_collapse",
                                 "law": show_law(law), "producer": "p8/austincert.py fc (G1)", "search": summ},
                          Path(a.out))
        summ["part"] = man["file"]
        if a.compile:
            res = run_lean(Path(a.out), mathlib=True, timeout=a.timeout)
            summ["lean"] = judge(res, [])
            summ["lean"]["output_head"] = res["output"][:800]
    print(json.dumps(summ, indent=1, ensure_ascii=False, default=str))
    return 0 if r["ok"] else 1


def cmd_model(a):
    if a.term_model:
        text, man = model_part_term(a.law)
    else:
        text, man = model_part_clause(a.law, a.program, a.orientation)
    man = _write_part(text, man, Path(a.out))
    print(json.dumps(man, indent=1, ensure_ascii=False))
    return 0


def _load_manifest(x):
    if x is None:
        return None
    p = Path(x)
    if not p.is_absolute():
        p = LAB / p
    if p.suffix == ".json":
        return json.loads(p.read_text(encoding="utf-8"))
    return json.loads(p.with_suffix(".json").read_text(encoding="utf-8"))


def cmd_assemble(a):
    meta = {}
    if a.target_id:
        meta["target_id"] = a.target_id
    if a.finite_source:
        meta["finite_source"] = a.finite_source
    rec = certify(a.law, a.tag, _load_manifest(a.model), _load_manifest(a.collapse), core=a.core, meta=meta,
                  timeout=a.timeout, register=not a.no_register)
    print(json.dumps({k: v for k, v in rec.items() if k != "output_head"}, indent=1, ensure_ascii=False))
    if not rec["ok"]:
        print(rec.get("output_head", "")[:2000])
    return 0 if rec["ok"] else 1


def cmd_table(a):
    if not REGISTRY.exists():
        print("no registry yet")
        return 0
    rows = [json.loads(x) for x in REGISTRY.read_text(encoding="utf-8").splitlines() if x.strip()]
    print("checked | tag | kind | ok | law | sha256[:16] | lean s | axioms")
    for r in rows:
        ax = sorted({a_ for v in (r.get("axioms") or {}).values() if v for a_ in v})
        print(f"{r.get('checked')} | {r['tag']} | {r['kind']} | {r['ok']} | {r['law']} | {r['sha256'][:16]} | "
              f"{r.get('lean_seconds')} | {','.join(ax)}")
    return 0


def main(argv=None):
    sys.setrecursionlimit(100000)
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fc")
    f.add_argument("--law", required=True)
    f.add_argument("--levels", default="0,1,2")
    f.add_argument("--max-instances", type=int, default=60000)
    f.add_argument("--time-limit", type=float, default=120.0)
    f.add_argument("--truncate", action="store_true", help="v2: over-cap levels use the smallest instances")
    f.add_argument("--out")
    f.add_argument("--compile", action="store_true")
    f.add_argument("--timeout", type=int, default=1500)
    m = sub.add_parser("model")
    m.add_argument("--law", required=True)
    m.add_argument("--program")
    m.add_argument("--orientation", default="law", choices=["law", "dual"])
    m.add_argument("--term-model", action="store_true")
    m.add_argument("--out", required=True)
    s = sub.add_parser("assemble")
    s.add_argument("--law", required=True)
    s.add_argument("--tag", required=True)
    s.add_argument("--model", required=True, help="model part manifest (.json) or part file with a .json beside it")
    s.add_argument("--collapse")
    s.add_argument("--core", action="store_true")
    s.add_argument("--target-id")
    s.add_argument("--finite-source", help="text naming the external finite-collapse certificate (model-only)")
    s.add_argument("--timeout", type=int, default=1500)
    s.add_argument("--no-register", action="store_true")
    sub.add_parser("table")
    a = ap.parse_args(argv)
    return {"fc": cmd_fc, "model": cmd_model, "assemble": cmd_assemble, "table": cmd_table}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
