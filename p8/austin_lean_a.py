"""Phase 8, Austin side, part A: automatic core-Lean certificates for PREMISE-FREE single-clause programs.

Input: a law  x = T  (canonical, protected.phase5.terms5.parse_law) and a program  '=> C(pL, pR, pO)'  (one clause,
no premises) that protected.phase6.clause6.check_law accepts.  The program defines a magma on finite binary trees:
a*b = pO.theta if (a, b) = (pL, pR).theta for some theta (repeated variables mean equality), else the free pair <a,b>.

Output: a Lean 4 file (core only, no imports)  [ALPS header] ++ [body] ++ [ALPS footer]  whose body proves
    theorem solution : Problem.AustinGoal
with M := Tree (atoms indexed by Nat, one pairing constructor) and
    aop a b := if a = pL[proj] /\\ b = pR[proj] then pO[proj] else Tree.node a b
where proj are the projections (Tree.l / Tree.r paths) of the first occurrence of each clause variable; the test is
decidable equality on Tree, and it holds iff (a, b) is an instance of the head.  Two lemmas characterise aop:
    aop_hit   : aop pL pR = pO                         (all clause variables universally quantified)
    aop_cases : aop a b = node a b  \\/  exists c.., a = pL /\\ b = pR /\\ aop a b = pO
The law is proved by the checker's own exploration (post-order over the distinct subterms of T): where the head
matches the node's inputs the value is aop_hit; otherwise `rcases aop_cases` splits into the free branch and the
exceptional branch, in which the equations a = pL, b = pR are solved by first-order unification written out as Lean
tactics (Tree.node.inj / subst); an occurs-check failure  v = t[v]  closes the branch by the size argument
(congrArg Tree.size, simp only [Tree.size], omega).  The Lean kernel is the acceptor; this generator is untrusted.

Human-written machinery (credit, INVARIANTS A1): the Tree model, the lemmas and the proof schema are written by the
lab agent; they are general (any premise-free single clause) and were developed on non-target laws only.

    python -m p8.austin_lean_a --law "x = (y*((x*x)*y))*(z*z)" --program "=> C(<y,<<x,x>,y>>,<z,z>,x)" --out f.lean --compile
    python -m p8.austin_lean_a --examples --out-dir runs8/agents/austin-lean-a      (non-target examples, resumable)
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

from protected.phase5.terms5 import parse_law, show_law
from protected.phase6.clause6 import check_law, mask_clause, Clause
from protected.phase6.clausedsl6 import parse_program, show_program, nvars

LEAN = "C:/Users/dimen/.elan/bin/lean.exe"
TOOLCHAIN = "+leanprover/lean4:v4.35.0"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NAMES = "xyzwuv"


class AustinCertError(Exception):
    pass


# ---------------------------------------------------------------- the statement (ALPS answer_spec.problem_header)
def _law_alps(law) -> str:
    def s(t, top):
        if isinstance(t, int):
            return NAMES[t]
        r = f"{s(t[0], False)} ◇ {s(t[1], False)}"
        return r if top else f"({r})"
    return f"{s(law[0], True)} = {s(law[1], True)}"


def _law_lean(t) -> str:
    return NAMES[t] if isinstance(t, int) else f"(op {_law_lean(t[0])} {_law_lean(t[1])})"


def problem_header(law) -> str:
    """Same text as external/ALPS/judge/answer_spec.problem_header for the canonical law (binders in first-seen
    order, which is the canonical numbering of parse_law)."""
    nv = nvars(law)
    binders = " ".join(NAMES[:nv])
    body = f"{_law_lean(law[0])} = {_law_lean(law[1])}"
    return f'''/-
  Problem statement. GENERATED — do not edit, do not redefine in a submission.

    law:  {_law_alps(law)}

  Exactly one of `AustinGoal` and `TrivialGoal` is true, given the separately
  machine-checked fact that this law admits no nontrivial FINITE model.
-/
namespace Problem

/-- A magma satisfying the law. -/
def Law {{M : Type}} (op : M → M → M) : Prop :=
  ∀ {binders} : M, {body}

/-- There is a nontrivial model. (It is then necessarily infinite.) -/
def AustinGoal : Prop :=
  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op

/-- Every model collapses. Equivalently `law ⊨ x = y`. -/
def TrivialGoal : Prop :=
  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b

end Problem
'''


FOOTER = '''
-- GENERATED. Forces `solution` to have exactly the type we asked for.
example : Problem.AustinGoal := solution

#print axioms solution
'''

PRELUDE = '''set_option linter.unusedVariables false

/-- Finite binary trees over countably many atoms: the carrier of every clause model. -/
inductive Tree where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq

namespace Tree

/-- Number of constructors.  A tree is never a proper subtree of itself: `v = t[v]` contradicts `size`. -/
def size : Tree → Nat
  | atom _ => 1
  | node a b => size a + size b + 1

def l : Tree → Tree
  | atom n => atom n
  | node a _ => a

def r : Tree → Tree
  | atom n => atom n
  | node _ b => b

theorem ite_hit {c : Prop} [Decidable c] (hc : c) {t e : Tree} : (if c then t else e) = t := by simp [hc]

theorem ite_miss {c : Prop} [Decidable c] (hc : ¬c) {t e : Tree} : (if c then t else e) = e := by simp [hc]

theorem atoms_ne : Tree.atom 0 ≠ Tree.atom 1 := by
  intro h
  have hs := congrArg (fun t => match t with | Tree.atom n => n | Tree.node _ _ => 0) h
  exact absurd hs (by decide)

end Tree
'''

BANNED = ("sorry", "admit", "native_decide", "unsafe", "implemented_by", "macro_rules", "macro ", "syntax ", "elab ",
          "namespace Problem")


# ---------------------------------------------------------------- terms over Lean names (str) and pairs (tuples)
def _lt(t) -> str:
    return t if isinstance(t, str) else f"(Tree.node {_lt(t[0])} {_lt(t[1])})"


def _sub1(t, v, u):
    if isinstance(t, str):
        return u if t == v else t
    return (_sub1(t[0], v, u), _sub1(t[1], v, u))


def _occurs(v, t) -> bool:
    return t == v if isinstance(t, str) else (_occurs(v, t[0]) or _occurs(v, t[1]))


def _inst(p, m):
    return m[p] if isinstance(p, str) else (_inst(p[0], m), _inst(p[1], m))


def _match(pat, t, th):
    if isinstance(pat, str):
        if pat in th:
            return th if th[pat] == t else None
        th[pat] = t
        return th
    if isinstance(t, str):
        return None
    if _match(pat[0], t[0], th) is None:
        return None
    return _match(pat[1], t[1], th)


def _pvars(p, acc):
    if isinstance(p, str):
        if p not in acc:
            acc.append(p)
    else:
        _pvars(p[0], acc)
        _pvars(p[1], acc)
    return acc


def _paths(p, base, acc):
    if isinstance(p, str):
        acc.setdefault(p, base)
    else:
        _paths(p[0], f"(Tree.l {base})", acc)
        _paths(p[1], f"(Tree.r {base})", acc)
    return acc


# ---------------------------------------------------------------- the generator
class _Gen:
    def __init__(self, law, clause, max_lines=20000):
        x, t = law
        if not isinstance(x, int) or isinstance(t, int):
            raise AustinCertError("law must have the shape x = T")
        if clause.prem:
            raise AustinCertError("part A handles premise-free clauses only")
        self.x, self.nv = x, nvars(law)

        def pat(u):
            return f"p{u}" if isinstance(u, int) else (pat(u[0]), pat(u[1]))
        pL, pR, pO = (pat(u) for u in clause.head)
        order = _pvars(pR, _pvars(pL, []))
        if any(v not in order for v in _pvars(pO, [])):
            raise AustinCertError("an output variable does not occur in the head inputs")
        ren = {v: f"c{j}" for j, v in enumerate(order)}
        self.pL, self.pR, self.pO = _inst(pL, ren), _inst(pR, ren), _inst(pO, ren)
        self.cv = [f"c{j}" for j in range(len(order))]
        self.nodes, index = [], {}

        def post(u):
            if isinstance(u, int):
                return ("v", u)
            if u in index:
                return ("n", index[u])
            a, b = post(u[0]), post(u[1])
            index[u] = len(self.nodes)
            self.nodes.append((a, b))
            return ("n", index[u])
        post(t)
        self.lines, self.max_lines = [], max_lines
        self.fresh = 0
        self.stats = {"nodes": len(self.nodes), "splits": 0, "leaves": 0, "occurs_closed": 0, "substs": 0}

    def emit(self, depth, s):
        self.lines.append("  " * (depth + 1) + s)
        if len(self.lines) > self.max_lines:
            raise AustinCertError("proof too long")

    def _io(self, i, env, vals):
        (lk, li), (rk, ri) = self.nodes[i]
        A = env[li] if lk == "v" else vals[li]
        B = env[ri] if rk == "v" else vals[ri]
        El = f"(Eq.refl {_lt(A)})" if lk == "v" else f"E{li}"
        Er = f"(Eq.refl {_lt(B)})" if rk == "v" else f"E{ri}"
        return A, B, El, Er

    def explore(self, i, env, vals, depth):
        A, B, El, Er = self._io(i, env, vals)
        root = i == len(self.nodes) - 1
        th = _match((self.pL, self.pR), (A, B), {})
        if th is not None:
            out = _inst(self.pO, th)
            args = " ".join(_lt(th[c]) for c in self.cv)
            self.emit(depth, f"have E{i} := (aop_congr {El} {Er}).trans (aop_hit {args})")
            if root:
                if out != env[self.x]:
                    raise AustinCertError("a branch fires at the root with an output other than x")
                self.emit(depth, f"exact E{i}.symm")
                self.stats["leaves"] += 1
                return
            self.explore(i + 1, env, vals + [out], depth)
            return
        if root:
            raise AustinCertError("a branch does not provably fire at the root")
        self.stats["splits"] += 1
        cs = [f"k{i}_{j}" for j in range(len(self.cv))]
        self.emit(depth, f"rcases aop_cases {_lt(A)} {_lt(B)} with hf{i} | ⟨{', '.join(cs)}, hA{i}, hB{i}, ho{i}⟩")
        # free branch
        self.emit(depth, f"· have E{i} := (aop_congr {El} {Er}).trans hf{i}")
        self.explore(i + 1, env, vals + [(A, B)], depth + 1)
        # exceptional branch: solve A = pL, B = pR by unification, mirrored step by step in Lean
        self.emit(depth, "· skip")
        d = depth + 1
        m = dict(zip(self.cv, cs))
        env2, vals2 = dict(env), list(vals)
        out = _inst(self.pO, m)
        eqs = [(f"hA{i}", A, _inst(self.pL, m)), (f"hB{i}", B, _inst(self.pR, m))]
        while eqs:
            name, s, t = eqs.pop(0)
            if s == t:
                continue
            if isinstance(s, str) or isinstance(t, str):
                # Lean's `subst h` with h : s = t eliminates the right side if it is a variable, else the left
                v, u = (t, s) if isinstance(t, str) else (s, t)
                if _occurs(v, u):
                    self.emit(d, f"exact absurd (congrArg Tree.size {name}) (by simp only [Tree.size] <;> omega)")
                    self.stats["occurs_closed"] += 1
                    return
                self.emit(d, f"subst {name}")
                self.stats["substs"] += 1
                env2 = {k: _sub1(w, v, u) for k, w in env2.items()}
                vals2 = [_sub1(w, v, u) for w in vals2]
                out = _sub1(out, v, u)
                eqs = [(n, _sub1(a, v, u), _sub1(b, v, u)) for n, a, b in eqs]
            else:
                self.fresh += 1
                n1, n2 = f"q{self.fresh}a", f"q{self.fresh}b"
                self.emit(d, f"obtain ⟨{n1}, {n2}⟩ := Tree.node.inj {name}")
                self.emit(d, f"clear {name}")
                eqs = [(n1, s[0], t[0]), (n2, s[1], t[1])] + eqs
        A2, B2, El, Er = self._io(i, env2, vals2)
        self.emit(d, f"have E{i} := (aop_congr {El} {Er}).trans ho{i}")
        self.explore(i + 1, env2, vals2 + [out], d)


def orientation_wrapper(target, lm, op_name: str) -> tuple:
    """(operation term, binders, arguments) for `solution` when the clause model is a model of the law `lm` and the
    certificate is for `target`.  lm == target: the operation itself.  lm == dual(target): the OPPOSITE operation
    fun a b => op b a (target's right side evaluated with it is mirror(T) evaluated with op, which is lm's right side
    up to the canonical renaming of variables); the arguments map lm's variable j to target's variable name.
    Takeover 2026-11-16 (the builder certified the dual LAW instead of the stored law for dual-oriented rows)."""
    from protected.phase5.terms5 import dual, mirror, var_list
    nv = nvars(target)
    binders = " ".join(NAMES[:nv])
    if lm == target:
        return op_name, binders, binders
    if lm != dual(target):
        raise AustinCertError("the clause model's law is neither the target law nor its dual")
    mp = {v: i for i, v in enumerate(var_list(mirror(target[1]), var_list(mirror(target[0]))))}
    inv = {i: v for v, i in mp.items()}
    return f"(fun a b => {op_name} b a)", binders, " ".join(NAMES[inv[j]] for j in range(nv))


def _law_lean_v(t, op_name) -> str:
    return f"v{t}" if isinstance(t, int) else f"({op_name} {_law_lean_v(t[0], op_name)} {_law_lean_v(t[1], op_name)})"


def certificate(law, clause, target=None) -> tuple:
    """(submission body, stats).  law: canonical (x, T), the law the clause is a model of; clause: a premise-free
    protected.phase6.clause6.Clause; target: the law whose Problem.AustinGoal is proved (default: law; or the law
    whose dual is `law`, through the opposite operation)."""
    target = law if target is None else target
    g = _Gen(law, clause)
    env = {v: f"v{v}" for v in range(g.nv)}
    g.explore(0, env, [], 0)
    proj = _paths(g.pR, "b", _paths(g.pL, "a", {}))
    PL, PR, PO = (_lt(_inst(p, proj)) for p in (g.pL, g.pR, g.pO))
    pl, pr, po = _lt(g.pL), _lt(g.pR), _lt(g.pO)
    cvs = " ".join(g.cv)
    wit = ", ".join(proj[c] for c in g.cv)
    vs = " ".join(f"v{v}" for v in range(g.nv))
    opt, binders, args = orientation_wrapper(target, law, "aop")
    body = PRELUDE + f'''
/-- The clause model: the exceptional product where (a, b) is an instance of the head, else the free pair. -/
def aop (a b : Tree) : Tree :=
  if a = {PL} ∧ b = {PR} then {PO} else Tree.node a b

theorem aop_hit ({cvs} : Tree) : aop {pl} {pr} = {po} := by
  unfold aop; exact Tree.ite_hit ⟨rfl, rfl⟩

theorem aop_cases (a b : Tree) : aop a b = Tree.node a b ∨
    ∃ {cvs} : Tree, a = {pl} ∧ b = {pr} ∧ aop a b = {po} := by
  by_cases h : a = {PL} ∧ b = {PR}
  · exact Or.inr ⟨{wit}, h.1, h.2, by unfold aop; exact Tree.ite_hit h⟩
  · exact Or.inl (by unfold aop; exact Tree.ite_miss h)

theorem aop_congr {{a a' b b' : Tree}} (ha : a = a') (hb : b = b') : aop a b = aop a' b' := by
  subst ha hb; rfl

theorem aop_law ({vs} : Tree) : v{law[0]} = {_law_lean_v(law[1], "aop")} := by
''' + "\n".join(g.lines) + f'''

theorem solution : Problem.AustinGoal :=
  ⟨Tree, {opt}, ⟨Tree.atom 0, Tree.atom 1, Tree.atoms_ne⟩, fun {binders} => aop_law {args}⟩
'''
    code = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", body, flags=re.DOTALL))
    bad = [tok for tok in BANNED if tok in code]
    if bad:
        raise AustinCertError(f"body contains a token ALPS's judge bans: {bad}")
    g.stats["lines"] = len(g.lines)
    return body, g.stats


def parse_pair(law_text: str, program_text: str):
    """(canonical law, the single premise-free clause).  Raises AustinCertError on any other shape."""
    law = parse_law(law_text)
    if not isinstance(law[0], int) or isinstance(law[1], int) or nvars(law) > len(NAMES):
        raise AustinCertError("law must have the shape x = T with at most 6 variables")
    cs = parse_program(program_text, nvars(law))
    if len(cs) != 1 or cs[0].prem:
        raise AustinCertError("part A handles a single premise-free clause")
    return law, cs[0]


def full_file(law_text: str, program_text: str, require_checker: bool = True, orientation: str = "law") -> tuple:
    """(Lean file text, stats) of the certificate for the law `law_text`.  orientation 'law': the program is a clause
    model of the law; 'dual': of its dual (protected.phase5.terms5.dual), and the certificate uses the opposite
    operation.  With require_checker the lab's clause checker must accept the program for that orientation first."""
    from protected.phase5.terms5 import dual
    target = parse_law(law_text)
    if orientation not in ("law", "dual"):
        raise AustinCertError("orientation must be 'law' or 'dual'")
    lm = target if orientation == "law" else dual(target)
    law, clause = parse_pair(show_law(lm), program_text)
    if require_checker:
        ok, why = check_law(law, [clause], max_branches=20000)
        if not ok:
            raise AustinCertError(f"clause checker rejects the program: {why}")
    body, stats = certificate(law, clause, target)
    return problem_header(target) + "\n" + body + FOOTER, stats


# ---------------------------------------------------------------- Lean as the acceptor
_AX = re.compile(r"'solution' depends on axioms: \[([^\]]*)\]")


def compile_lean(path: str, timeout: int = 110) -> dict:
    """Run core Lean on the file.  ok iff exit 0, no error, no sorry, and solution's axioms within the allowlist."""
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, TOOLCHAIN, path], capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"ok": False, "why": "timeout", "seconds": round(time.time() - t0, 2)}
    out = (r.stdout or "") + (r.stderr or "")
    res = {"exit": r.returncode, "seconds": round(time.time() - t0, 2), "axioms": None}
    m = _AX.search(out)
    if m:
        res["axioms"] = sorted(a.strip() for a in m.group(1).split(",") if a.strip())
    elif "'solution' does not depend on any axioms" in out:
        res["axioms"] = []
    why = None
    if r.returncode != 0 or "error" in out:
        why = "lean error"
    elif "sorry" in out:
        why = "sorry"
    elif res["axioms"] is None:
        why = "no axiom footprint printed"
    elif set(res["axioms"]) - ALLOWED_AXIOMS:
        why = "axioms outside the allowlist"
    res["ok"] = why is None
    res["why"] = why or "ok"
    if why:
        res["output"] = out[:1500]
    res["warnings"] = out.count("warning")
    return res


def certify(law_text: str, program_text: str, out_path: str, compile_: bool = True, orientation: str = "law",
            timeout: int = 110) -> dict:
    """Write the certificate file and (optionally) compile it.  Returns a JSON-able record."""
    rec = {"law": law_text, "program": program_text, "file": out_path, "orientation": orientation}
    try:
        src, stats = full_file(law_text, program_text, orientation=orientation)
    except (AustinCertError, RecursionError, ValueError) as e:
        rec.update(stage="generate", ok=False, why=f"{type(e).__name__}: {e}")
        return rec
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(src)
    rec.update(stats=stats, sha256=hashlib.sha256(src.encode("utf-8")).hexdigest(), bytes=len(src.encode("utf-8")))
    if not compile_:
        rec.update(stage="written", ok=None, why="not compiled")
        return rec
    rec.update(stage="lean", **compile_lean(out_path, timeout))
    return rec


# ---------------------------------------------------------------- non-target examples
def example_pairs(max_dev_id: int = 300, build_budget_s: float = 60.0, max_examples: int = 400,
                  per_law: int = 6) -> list:
    """Non-target (law text, program text, source) triples with a premise-free single clause:
    A  rows of handoff/data/clause_rows.json and clause_rows_patch.json with such a program;
    B  such programs in runs8/probe/triv_masks.json;
    C  the empty-mask clause  => C(L, R, x)  of the same files' laws and of KNOWN_AUSTIN_10, where the lab's
       checker accepts it.  Laws of runs8/sets/dev.json with id >= L0300 are skipped."""
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    hand = os.path.join(os.path.dirname(here), "handoff", "data")
    out, seen, laws = [], set(), []

    def add(law_text, prog, src):
        try:
            law, clause = parse_pair(law_text, prog)
        except Exception:
            return
        from p8.clause_check2 import firewalled                    # takeover 2026-11-16: firewall classes of
        if firewalled(show_law(law)):                              # handoff/data/clause_rows*.json are dropped
            return
        if not check_law(law, [clause], max_branches=5000)[0]:
            # the stored program may belong to the dual orientation of the stored law
            law2 = _dual(law)
            if law2 is not None and check_law(law2, [clause], max_branches=5000)[0]:
                law, src = law2, src + ":dual"
        key = (show_law(law), show_program([clause], nvars(law)))
        if key not in seen:
            seen.add(key)
            out.append({"law": key[0], "program": key[1], "source": src})

    def _dual(law):
        try:
            from protected.phase5.terms5 import dual, canon
            d = dual(law)
            d = canon(d[0], d[1])
            return d if isinstance(d[0], int) and not isinstance(d[1], int) else None
        except Exception:
            return None

    blocked, dev_seen = set(), 0
    try:
        dev = json.load(open(os.path.join(here, "runs8", "sets", "dev.json"), encoding="utf-8"))
        items = dev if isinstance(dev, list) else dev.get("laws", dev.get("rows", []))
        if isinstance(items, dict):
            items = [{"id": k, "law": (v if isinstance(v, str) else (v.get("law") if isinstance(v, dict) else None))}
                     for k, v in items.items()]
        for it in items:
            if isinstance(it, (list, tuple)) and len(it) >= 2:
                it = {"id": it[0], "law": it[1]}
            if isinstance(it, dict) and str(it.get("id", "")).startswith("L"):
                txt = it.get("law") or it.get("text")
                if isinstance(txt, str):
                    dev_seen += 1
                    if int(str(it["id"])[1:]) >= max_dev_id:
                        blocked.add(show_law(parse_law(txt)))
    except Exception as e:                                   # the dev file is optional for this function
        print("dev.json not read:", repr(e)[:100], file=sys.stderr)
    print(f"dev.json: {dev_seen} laws read, {len(blocked)} with id >= L{max_dev_id:04d} are skipped", file=sys.stderr)

    def simple(p):
        return isinstance(p, str) and p.strip().startswith("=> C(") and ";" not in p

    for fn in ("clause_rows.json", "clause_rows_patch.json"):
        try:
            rows = json.load(open(os.path.join(hand, fn), encoding="utf-8"))
        except Exception:
            continue
        for r in rows:
            if not isinstance(r, dict) or not isinstance(r.get("law"), str):
                continue
            laws.append((r["law"], fn))
            if simple(r.get("program")):
                add(r["law"], r["program"], f"A:{fn}")
    try:
        masks = json.load(open(os.path.join(here, "runs8", "probe", "triv_masks.json"), encoding="utf-8"))
    except Exception:
        masks = {}
    if not dev_seen:
        masks = {}                                           # cannot tell which dev laws are off limits: use none
    for law_text, prog in masks.items():
        try:
            if show_law(parse_law(law_text)) in blocked:
                continue
        except Exception:
            continue
        if isinstance(prog, dict):
            prog = prog.get("program")
        laws.append((law_text, "triv_masks.json"))
        if simple(prog):
            add(law_text, prog, "B:triv_masks.json")
    try:
        from protected.phase5.record5 import KNOWN_AUSTIN_10
        its = KNOWN_AUSTIN_10.values() if isinstance(KNOWN_AUSTIN_10, dict) else KNOWN_AUSTIN_10
        for it in its:
            cands = [it] if isinstance(it, str) else (list(it.values()) if isinstance(it, dict) else
                                                      (list(it) if isinstance(it, (tuple, list)) else []))
            for txt in cands:
                if isinstance(txt, str) and "=" in txt:
                    laws.append((txt, "KNOWN_AUSTIN_10"))
                elif isinstance(txt, tuple) and len(txt) == 2 and isinstance(txt[0], int):
                    laws.append((show_law(txt), "KNOWN_AUSTIN_10"))
            if isinstance(it, tuple) and len(it) == 2 and isinstance(it[0], int) and isinstance(it[1], tuple):
                laws.append((show_law(it), "KNOWN_AUSTIN_10"))
    except Exception as e:
        print("KNOWN_AUSTIN_10 not read:", repr(e)[:100], file=sys.stderr)
    # D: the generated non-target development laws (p8.common.dev_laws applies the target firewall itself)
    t0 = time.time()
    try:
        from p8.common import dev_laws
        pool = [(txt, f"dev_laws:{p}") for p, txt in dev_laws("train", status=("MODEL", "HARD", "FIN"))]
    except Exception as e:
        print("dev_laws not read:", repr(e)[:100], file=sys.stderr)
        pool = []
    print(f"law sources: {len(laws)} stored, {len(pool)} dev_laws('train')", file=sys.stderr)
    from protected.phase6.clausedsl6 import generalizations
    done, n_gen = set(), 0
    for law_text, src in laws + pool:
        if time.time() - t0 > build_budget_s or len(out) >= max_examples:
            print(f"example building stopped early at {len(done)} laws", file=sys.stderr)
            break
        try:
            law = parse_law(law_text)
        except Exception:
            continue
        k = show_law(law)
        if k in done or k in blocked or not isinstance(law[0], int) or isinstance(law[1], int) \
                or nvars(law) > len(NAMES):
            continue
        done.add(k)
        n_before = len(out)
        tag = "D" if src.startswith("dev_laws") else "C"
        c = mask_clause(law, set())
        ok, _ = check_law(law, [c], max_branches=2000)
        if ok:
            add(k, show_program([c], nvars(law)), f"{tag}:empty-mask:{src}")
        # E: the head of a GENERALIZATION of the law (some repeated variable occurrences made fresh): still one
        # premise-free clause, accepted for the law itself, with a head that is not the law's own two subterms
        got = 0
        for G in generalizations(law, 8):
            cg = mask_clause(G, set())
            if check_law(law, [cg], max_branches=2000)[0]:
                add(k, show_program([cg], nvars(law)), f"E:generalized-head:{src}")
                got += 1
                n_gen += 1
                if got >= per_law:
                    break
        # F: a TRUNCATED head (one non-variable subterm of the head replaced by a fresh variable)
        got = 0
        nv = nvars(law)
        for trunc in _truncations((law[1][0], law[1][1]), nv):
            if law[0] not in _ivars(trunc, set()):
                continue
            cf = Clause([], (trunc[0], trunc[1], law[0]))
            if check_law(law, [cf], max_branches=2000)[0]:
                add(k, show_program([cf], nv), f"F:truncated-head:{src}")
                got += 1
                if got >= per_law:
                    break
        if len(out) == n_before:
            continue
        # G, H (only for laws that already have an example): a truncated generalized head, a doubly truncated head
        got = 0
        for G in generalizations(law, 8):
            for trunc in _truncations((G[1][0], G[1][1]), nvars(G)):
                if got >= per_law:
                    break
                if law[0] in _ivars(trunc, set()):
                    cg = Clause([], (trunc[0], trunc[1], law[0]))
                    if check_law(law, [cg], max_branches=2000)[0]:
                        add(k, show_program([cg], nv), f"G:generalized-truncated-head:{src}")
                        got += 1
        got = 0
        for t1 in _truncations((law[1][0], law[1][1]), nv):
            for t2 in _truncations(t1, nv + 1):
                if got >= per_law:
                    break
                if law[0] in _ivars(t2, set()):
                    ch = Clause([], (t2[0], t2[1], law[0]))
                    if check_law(law, [ch], max_branches=2000)[0]:
                        add(k, show_program([ch], nv), f"H:doubly-truncated-head:{src}")
                        got += 1
    return out


def _ivars(t, acc):
    if isinstance(t, int):
        acc.add(t)
    else:
        _ivars(t[0], acc)
        _ivars(t[1], acc)
    return acc


def _truncations(pair, fresh):
    """the pair (L, R) with one proper non-variable subterm replaced by the fresh variable."""
    def rec(t):
        if isinstance(t, int):
            return
        yield fresh
        for a in rec(t[0]):
            yield (a, t[1])
        for b in rec(t[1]):
            yield (t[0], b)
    for a in rec(pair[0]):
        yield (a, pair[1])
    for b in rec(pair[1]):
        yield (pair[0], b)


def run_examples(out_dir: str, budget_s: float = 95.0, workers: int = 2, rebuild: bool = False,
                 build_only: bool = False) -> dict:
    from concurrent.futures import ThreadPoolExecutor
    t0 = time.time()
    os.makedirs(os.path.join(out_dir, "lean"), exist_ok=True)
    ex_path = os.path.join(out_dir, "examples.json")
    if os.path.exists(ex_path) and not rebuild:
        pairs = json.load(open(ex_path, encoding="utf-8"))
    else:
        pairs = example_pairs()
        json.dump(pairs, open(ex_path, "w", encoding="utf-8"), indent=1)
        if build_only:
            return {"examples": len(pairs), "built_only": True}
    res_path = os.path.join(out_dir, "results.jsonl")
    have = set()
    if os.path.exists(res_path):
        for line in open(res_path, encoding="utf-8"):
            if line.strip():
                r = json.loads(line)
                have.add((r["law"], r["program"]))
    todo = [p for p in pairs if (p["law"], p["program"]) not in have]

    def one(p):
        if time.time() - t0 > budget_s:
            return None
        h = hashlib.sha1((p["law"] + "|" + p["program"]).encode("utf-8")).hexdigest()[:12]
        rec = certify(p["law"], p["program"], os.path.join(out_dir, "lean", f"A{h}.lean"))
        rec["source"] = p["source"]
        return rec
    n = 0
    with ThreadPoolExecutor(max_workers=max(1, min(2, workers))) as ex, open(res_path, "a", encoding="utf-8") as fh:
        for rec in ex.map(one, todo):
            if rec is not None:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
                fh.flush()
                n += 1
    return {"examples": len(pairs), "already": len(have), "ran": n, "left": len(todo) - n}


def summarize(out_dir: str) -> dict:
    rows = [json.loads(x) for x in open(os.path.join(out_dir, "results.jsonl"), encoding="utf-8") if x.strip()]
    last = {}
    for r in rows:
        last[(r["law"], r["program"])] = r
    rows = list(last.values())
    s = {"n": len(rows), "ok": sum(1 for r in rows if r.get("ok")), "by_source": {}, "failures": [], "axioms": {}}
    for r in rows:
        k = r.get("source", "?").split(":")[0]
        a = s["by_source"].setdefault(k, {"n": 0, "ok": 0})
        a["n"] += 1
        a["ok"] += 1 if r.get("ok") else 0
        if r.get("ok"):
            ax = ",".join(r.get("axioms") or []) or "(none)"
            s["axioms"][ax] = s["axioms"].get(ax, 0) + 1
        else:
            s["failures"].append({"law": r["law"], "program": r["program"], "stage": r.get("stage"),
                                  "why": r.get("why"), "output": (r.get("output") or "")[:300]})
    oks = [r for r in rows if r.get("ok")]
    if oks:
        s["max_lines"] = max(r["stats"]["lines"] for r in oks)
        s["max_seconds"] = max(r["seconds"] for r in oks)
        s["mean_seconds"] = round(sum(r["seconds"] for r in oks) / len(oks), 2)
        s["max_splits"] = max(r["stats"]["splits"] for r in oks)
    json.dump(s, open(os.path.join(out_dir, "summary.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--law")
    ap.add_argument("--program")
    ap.add_argument("--out")
    ap.add_argument("--compile", action="store_true")
    ap.add_argument("--examples", action="store_true")
    ap.add_argument("--summary", action="store_true")
    ap.add_argument("--rebuild", action="store_true", help="with --examples: rebuild examples.json only")
    ap.add_argument("--out-dir", default="runs8/agents/austin-lean-a")
    a = ap.parse_args()
    if a.examples:
        r = run_examples(a.out_dir, rebuild=a.rebuild, build_only=a.rebuild)
        print(json.dumps(r))
        if not r.get("built_only"):
            print(json.dumps({k: v for k, v in summarize(a.out_dir).items() if k != "failures"}))
    elif a.summary:
        print(json.dumps(summarize(a.out_dir), indent=1, ensure_ascii=False))
    else:
        rec = certify(a.law, a.program, a.out, a.compile)
        print(json.dumps(rec, ensure_ascii=False, indent=1))
        sys.exit(0 if rec.get("ok") in (True, None) else 1)


if __name__ == "__main__":
    main()
