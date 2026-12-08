"""Swarm role B2 (2026-11-20): kernel replay of clause models by reflection.

Python side of proofs/phase8/clause_reflect/ClauseReflect.lean (one soundness theorem, `check_sound`):
  * `Crit` mirrors the Lean Boolean criterion `check` step for step (same clash algorithm, same post-order walk,
    same fuel), so a measured `True` predicts what the kernel will decide with `decide +kernel`;
  * `derive` reads the marking (free / opaque inner nodes) and the root substitution tau off a program; nothing
    is written by hand for any law;
  * `emit_lean` writes a per-law Lean file whose theorem says, in plain Lean, that a nontrivial magma satisfies
    the law; `compile` runs Lean on it and records exit code, axioms and sha256.

Criteria (see the Lean file's header):
  NO-OVERLAP  (br = False): at every free inner node, no clause head (renamed apart) unifies with the node's
              inputs together with the free-node constraints below it; opaque nodes are unconstrained.
  BRANCH      (br = True): as NO-OVERLAP, but each opaque node splits into the free case and one case per clause
              (its inputs and output equated with that clause's copy); every case that does not clash must pass.
Usage (from lab/, PYTHONPATH = compat;lab):
  python -m p8.clausereflect dev                    # development: non-target archive programs
  python -m p8.clausereflect measure [--cap-min M]  # Python mirror on the accepted target candidates
  python -m p8.clausereflect emit --set NAME [--cap-min M] [--limit N]   # Lean files + kernel check, resumable
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from itertools import combinations
from pathlib import Path

sys.setrecursionlimit(100000)

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "B2"
LEANDIR = LAB / "proofs" / "phase8" / "clause_reflect"
BUILD = LEANDIR / "build"
LEAN = r"C:\Users\dimen\.elan\bin\lean.exe"
TOOLCHAIN = "+leanprover/lean4:v4.35.0"

FUEL = 1_000_000          # clash fuel (an upper bound; Lean and Python stop at the same step)
MAX_BRANCH_NODES = 200_000   # Python-side cap on explored walk states in branching mode (reported, never a pass)

NAMES = "xyzwuvabcdefghijklmnopqrst"


# ---------------------------------------------------------------- terms
# law terms / clause patterns: int (variable) or (a, b) (node)
# symbolic terms (Lean `Term UV`): ('v', atom) or ('n', a, b); atoms ('L', v) | ('O', u) | ('C', u, j, v)

def is_var(t):
    return isinstance(t, int)


def atom_of(u):
    return ("v", ("L", u)) if is_var(u) else ("v", ("O", u))


def copy_in(u, j, p):
    if is_var(p):
        return ("v", ("C", u, j, p))
    return ("n", copy_in(u, j, p[0]), copy_in(u, j, p[1]))


def occurs(v, t):
    while True:
        if t[0] == "v":
            return t[1] == v
        if occurs(v, t[1]):
            return True
        t = t[2]


def subst1(v, s, t):
    if t[0] == "v":
        return s if t[1] == v else t
    return ("n", subst1(v, s, t[1]), subst1(v, s, t[2]))


class Fuel(Exception):
    pass


def clash(E, fuel=FUEL, stats=None):
    """Mirror of ClauseReflect.clash: True certifies that E has no solution in finite trees."""
    E = list(E)
    n = fuel
    while True:
        if n == 0:
            if stats is not None:
                stats["fuel_out"] = stats.get("fuel_out", 0) + 1
            return False
        if not E:
            return False
        n -= 1
        (a, b), rest = E[0], E[1:]
        if a[0] == "n" and b[0] == "n":
            E = [(a[1], b[1]), (a[2], b[2])] + rest
        elif a[0] == "v" and b[0] == "v":
            if a[1] == b[1]:
                E = rest
            else:
                v = a[1]
                E = [(subst1(v, b, x), subst1(v, b, y)) for x, y in rest]
        elif a[0] == "v":
            if occurs(a[1], b):
                return True
            v = a[1]
            E = [(subst1(v, b, x), subst1(v, b, y)) for x, y in rest]
        else:
            if occurs(b[1], a):
                return True
            v = b[1]
            E = [(subst1(v, a, x), subst1(v, a, y)) for x, y in rest]


# ---------------------------------------------------------------- marked terms (Lean MTm)
# ('var', v) | ('free', a, b) | ('opq', a, b)

def erase(m):
    if m[0] == "var":
        return m[1]
    return (erase(m[1]), erase(m[2]))


def sym(m):
    if m[0] == "var":
        return ("v", ("L", m[1]))
    if m[0] == "free":
        return ("n", sym(m[1]), sym(m[2]))
    return ("v", ("O", (erase(m[1]), erase(m[2]))))


def flatten(m, acc=None):
    acc = [] if acc is None else acc
    if m[0] == "var":
        return acc
    flatten(m[1], acc)
    flatten(m[2], acc)
    acc.append((m[0] == "free", erase(m[1]), erase(m[2])))
    return acc


def facts(m, acc=None):
    """Same order as Lean's MTm.facts (order is irrelevant to the result)."""
    acc = [] if acc is None else acc
    if m[0] == "var":
        return acc
    if m[0] == "opq":
        acc.append((sym(m[1]), sym(m[2]), ("v", ("O", (erase(m[1]), erase(m[2]))))))
    facts(m[1], acc)
    facts(m[2], acc)
    return acc


def all_opq(t):
    return ("var", t) if is_var(t) else ("opq", all_opq(t[0]), all_opq(t[1]))


# ---------------------------------------------------------------- the criterion (mirror of Lean `check`)
def fire_eqs(u0, u1, j, c):
    u = (u0, u1)
    return [(atom_of(u0), copy_in(u, j, c.head[0])), (atom_of(u1), copy_in(u, j, c.head[1]))]


def fr_copy(k, p):
    if is_var(p):
        return ("v", ("F", k, p))
    return ("n", fr_copy(k, p[0]), fr_copy(k, p[1]))


def prems_cl(u, j, c):
    return [(copy_in(u, j, p), copy_in(u, j, q), copy_in(u, j, h)) for p, q, h in c.prem]


def prems_fr(k, c):
    return [(fr_copy(k, p), fr_copy(k, q), fr_copy(k, h)) for p, q, h in c.prem]


def _has_fr(k, t):
    if t[0] == "v":
        return t[1][0] == "F" and t[1][1] == k
    return _has_fr(k, t[1]) or _has_fr(k, t[2])


IMP_STEPS = 64         # recursion fuel of `imp` (Lean: the first argument)


class Crit:
    """Mirror of Lean `explore` (and `imp`, the premise reasoning: depth = None disables it)."""

    def __init__(self, P, br, fuel=FUEL, max_states=MAX_BRANCH_NODES, depth=None, imp_steps=IMP_STEPS,
                 carry=False):
        self.P, self.br, self.fuel, self.max_states = P, br, fuel, max_states
        self.depth, self.imp_steps, self.carry = depth, imp_steps, carry
        self.stats = {"clash_calls": 0, "states": 0, "closed_cases": 0, "first_fail": None, "imp_calls": 0}

    def _clash(self, E):
        self.stats["clash_calls"] += 1
        return clash(E, self.fuel, self.stats)

    def tick(self):
        self.stats["states"] += 1
        if self.stats["states"] > self.max_states:
            raise Fuel("walk states")

    def imp(self, n, d, k, G, E):
        """True: no assignment satisfies E and every S-goal of G (mirror of Lean `imp`)."""
        self.tick()
        self.stats["imp_calls"] += 1
        if n == 0:
            return False
        if not G:
            return self._clash(E)
        (p, q, h), G2 = G[0], G[1:]
        E1 = [(h, ("n", p, q))] + E
        if not (self._clash(E1) or self.imp(n - 1, d, k, G2, E1)):
            return False
        if any(_has_fr(k, a) or _has_fr(k, b) or _has_fr(k, c) for a, b, c in G) or \
                any(_has_fr(k, a) or _has_fr(k, b) for a, b in E):
            return False
        for c in self.P:
            E2 = [(p, fr_copy(k, c.head[0])), (q, fr_copy(k, c.head[1])), (h, fr_copy(k, c.head[2]))] + E
            if self._clash(E2):
                continue
            G3 = ([] if d == 0 else prems_fr(k, c)) + G2
            if not self.imp(n - 1, d - 1 if d > 0 else 0, k + 1, G3, E2):
                return False
        return True

    def closed(self, E, goals):
        """A case is closed if its equations clash, or (premise reasoning) its premises cannot hold."""
        if self._clash(E):
            return True
        if self.depth is None or not goals:
            return False
        return self.imp(self.imp_steps, self.depth, 0, goals, E)

    def explore(self, L, i, E, O=()):
        """O: S-goals (premises of the clause firings assumed in this case), carried jointly when
        self.carry is set (mirror of Lean `explore`)."""
        self.tick()
        if i == len(L):
            return True
        free, u0, u1 = L[i]
        u = (u0, u1)
        fe = (atom_of(u), ("n", atom_of(u0), atom_of(u1)))
        if free:
            for j, c in enumerate(self.P):
                if not self.closed(fire_eqs(u0, u1, j, c) + E, prems_cl(u, j, c) + list(O)):
                    if self.stats["first_fail"] is None:
                        self.stats["first_fail"] = {"node_index": i, "clause": j}
                    return False
            return self.explore(L, i + 1, [fe] + E, O)
        if self.br:
            E1 = [fe] + E
            if self.closed(E1, list(O)) if self.carry else self._clash(E1):
                self.stats["closed_cases"] += 1
            elif not self.explore(L, i + 1, E1, O):
                return False
            for j, c in enumerate(self.P):
                E2 = [(atom_of(u), copy_in(u, j, c.head[2]))] + fire_eqs(u0, u1, j, c) + E
                O2 = (prems_cl(u, j, c) + list(O)) if self.carry else []
                if self.closed(E2, prems_cl(u, j, c) + (list(O) if self.carry else [])):
                    self.stats["closed_cases"] += 1
                elif not self.explore(L, i + 1, E2, tuple(O2)):
                    return False
            return True
        return self.explore(L, i + 1, E, O)


def func_check(P, fuel=FUEL):
    """Mirror of Lean funcCheck."""
    def occ(v, t):
        return t == v if is_var(t) else occ(v, t[0]) or occ(v, t[1])

    def allv(t, p):
        return p(t) if is_var(t) else allv(t[0], p) and allv(t[1], p)

    def tag(t, s):
        return ("v", (s, t)) if is_var(t) else ("n", tag(t[0], s), tag(t[1], s))
    for c in P:
        if not allv(c.head[2], lambda v: occ(v, c.head[0]) or occ(v, c.head[1])):
            return False
    for c in P:
        for c2 in P:
            if clause_key(c) == clause_key(c2):
                continue
            E = [(tag(c.head[0], "l"), tag(c2.head[0], "r")), (tag(c.head[1], "l"), tag(c2.head[1], "r"))]
            if not clash(E, fuel):
                return False
    return True


def clause_key(c):
    return (tuple(tuple(p) for p in c.prem), tuple(c.head))


def bind(p, tau):
    if is_var(p):
        return tau.get(p, ("v", ("L", 0)))
    return ("n", bind(p[0], tau), bind(p[1], tau))


def root_ok(P, x, m0, m1, k, tau):
    """Mirror of Lean rootOK (tau: dict clause var -> symbolic term; missing = Lean default)."""
    if k >= len(P):
        return False
    c = P[k]
    if bind(c.head[0], tau) != sym(m0) or bind(c.head[1], tau) != sym(m1):
        return False
    if bind(c.head[2], tau) != ("v", ("L", x)):
        return False
    F = facts(m0) + facts(m1)
    for p, q, h in c.prem:
        f = (bind(p, tau), bind(q, tau), bind(h, tau))
        if f[2] == ("n", f[0], f[1]):
            continue
        if f not in F:
            return False
    return True


# ---------------------------------------------------------------- reading the marking and tau off a program
def derive_marking(t, pat, prem_by_out):
    if is_var(t):
        return ("var", t)
    if not is_var(pat):
        return ("free", derive_marking(t[0], pat[0], prem_by_out), derive_marking(t[1], pat[1], prem_by_out))
    if pat in prem_by_out:
        p, q, _ = prem_by_out[pat]
        return ("opq", derive_marking(t[0], p, prem_by_out), derive_marking(t[1], q, prem_by_out))
    return ("opq", all_opq(t[0]), all_opq(t[1]))


def match(p, s, tau):
    """One-way matching of a clause pattern against a symbolic term; returns an extended copy or None."""
    if is_var(p):
        if p in tau:
            return tau if tau[p] == s else None
        t2 = dict(tau)
        t2[p] = s
        return t2
    if s[0] != "n":
        return None
    tau = match(p[0], s[1], tau)
    return None if tau is None else match(p[1], s[2], tau)


def solve_premises(prem, tau, F):
    """Backtracking: bind the premise variables so that every premise is raw or a fact."""
    if not prem:
        return tau
    p, q, h = prem[0]
    rest = prem[1:]
    for f in F:
        t2 = match(p, f[0], tau)
        t2 = None if t2 is None else match(q, f[1], t2)
        t2 = None if t2 is None else match(h, f[2], t2)
        if t2 is not None:
            r = solve_premises(rest, t2, F)
            if r is not None:
                return r
    vs = _pvars(p) | _pvars(q)
    if vs <= set(tau):
        a, b = bind(p, tau), bind(q, tau)
        t2 = match(h, ("n", a, b), tau)
        if t2 is not None:
            r = solve_premises(rest, t2, F)
            if r is not None:
                return r
    return None


def _pvars(t, acc=None):
    acc = set() if acc is None else acc
    if is_var(t):
        acc.add(t)
    else:
        _pvars(t[0], acc)
        _pvars(t[1], acc)
    return acc


def derive(law, P):
    """For each clause k as the root clause: marking (m0, m1) and tau with root_ok.  Returns list of options."""
    x, t = law
    if is_var(t):
        return []
    out = []
    for k, c in enumerate(P):
        pbo = {}
        for pr in c.prem:
            if is_var(pr[2]) and pr[2] not in pbo:
                pbo[pr[2]] = pr
        m0 = derive_marking(t[0], c.head[0], pbo)
        m1 = derive_marking(t[1], c.head[1], pbo)
        tau = match(c.head[0], sym(m0), {})
        tau = None if tau is None else match(c.head[1], sym(m1), tau)
        tau = None if tau is None else match(c.head[2], ("v", ("L", x)), tau)
        if tau is None:
            continue
        F = facts(m0) + facts(m1)
        tau = solve_premises(list(reversed(c.prem)), tau, F)
        if tau is None:
            continue
        if root_ok(P, x, m0, m1, k, tau):
            out.append((k, m0, m1, tau))
    return out


def evaluate(law, P, k, m0, m1, tau, br, depth=None, carry=False, fuel=FUEL, max_states=MAX_BRANCH_NODES):
    """Mirror of Lean `check` (the term-shape conjunct holds by construction).  Returns (ok, stats)."""
    x, t = law
    st = {"func": func_check(P, fuel)}
    if not st["func"]:
        return False, st
    L = flatten(m0) + flatten(m1)
    cr = Crit(P, br, fuel, max_states, depth, carry=carry)
    try:
        ok = cr.explore(L, 0, [])
    except Fuel:
        ok, cr.stats["capped"] = False, True
    st.update(cr.stats)
    st["free_nodes"] = sum(1 for n in L if n[0])
    st["opaque_nodes"] = sum(1 for n in L if not n[0])
    st["root"] = root_ok(P, x, m0, m1, k, tau)
    return ok and st["root"] and (erase(m0), erase(m1)) == t, st


# criteria, weakest first; name -> (br, premise depth or None, carry obligations)
CONFIGS = {"nooverlap": (False, None, False), "branch": (True, None, False),
           "prem0": (False, 0, False), "prem1": (False, 1, False), "prem2": (False, 2, False),
           "bprem0": (True, 0, False), "bprem1": (True, 1, False), "bprem2": (True, 2, False),
           "carry1": (True, 1, True), "carry2": (True, 2, True), "carry3": (True, 3, True)}


def analyse(law, P, configs=("nooverlap", "branch"), first_only=False):
    """Run the criteria with every derivable root option; first passing option per criterion
    (first_only: stop at the first criterion that passes)."""
    opts = derive(law, P)
    rec = {"root_options": len(opts)}
    for name in configs:
        if first_only and any(rec.get(n) for n in configs):
            break
        br, depth, carry = CONFIGS[name]
        rec[name] = False
        for (k, m0, m1, tau) in opts:
            t0 = time.time()
            ok, st = evaluate(law, P, k, m0, m1, tau, br, depth, carry)
            st["secs"] = round(time.time() - t0, 3)
            rec[name + "_stats"] = st
            if ok:
                rec[name] = True
                rec[name + "_cert"] = (k, m0, m1, tau)
                break
    return rec


# ---------------------------------------------------------------- Lean emission
def lt(t):
    return f"(.var {t})" if is_var(t) else f"(.node {lt(t[0])} {lt(t[1])})"


def lu(s):
    if s[0] == "n":
        return f"(.node {lu(s[1])} {lu(s[2])})"
    a = s[1]
    if a[0] == "L":
        return f"(.var (.law {a[1]}))"
    if a[0] == "O":
        return f"(.var (.opq {lt(a[1])}))"
    return f"(.var (.cl {lt(a[1])} {a[2]} {a[3]}))"


def lm(m):
    if m[0] == "var":
        return f"(.var {m[1]})"
    return f"(.{m[0]} {lm(m[1])} {lm(m[2])})"


def lclause(c):
    prem = ", ".join(f"({lt(p)}, {lt(q)}, {lt(h)})" for p, q, h in c.prem)
    return f"{{ prem := [{prem}], head := ({lt(c.head[0])}, {lt(c.head[1])}, {lt(c.head[2])}) }}"


def lean_expr(t, names, f="f"):
    if is_var(t):
        return names[t]
    a, b = lean_expr(t[0], names, f), lean_expr(t[1], names, f)
    return f"{f} {_par(a)} {_par(b)}"


def _par(s):
    return s if " " not in s else f"({s})"


def lean_cfg(name):
    br, depth, carry = CONFIGS[name]
    return (f"{{ br := {str(br).lower()}, prem := {str(depth is not None).lower()}, depth := {depth or 0}, "
            f"steps := {IMP_STEPS if depth is not None else 0}, carry := {str(carry).lower()} }}")


def emit_lean(ident, entry_law_text, program_text, orientation, law_entry, law_or, ren, P, cert, mode, provenance):
    """law_entry: canonical parse of the entry text (x = var 0); law_or: the oriented law the program models
    (law_entry itself, or its canonical dual); ren: index map from law_or's variables to law_entry's
    (identity for orientation 'law').  The theorem is stated for the entry law with f = op P (law) or
    f = fun a b => op P b a (dual)."""
    k, m0, m1, tau = cert
    nv_entry = 1 + max(_pvars(law_entry[1]) | {law_entry[0]})
    names = [NAMES[i] for i in range(nv_entry)]
    tau_n = 1 + max(tau) if tau else 0
    tau_list = ", ".join(lu(tau.get(v, ("v", ("L", 0)))) for v in range(tau_n))
    nm = "Cert_" + "".join(ch if ch.isalnum() else "_" for ch in ident)
    stmt = lean_expr(law_entry[1], names)
    rho = "fun i => [" + ", ".join(names[ren[i]] for i in range(1 + max(_pvars(law_or[1]) | {law_or[0]}))) + \
          f"].getD i {names[0]}"
    fdef = "op P" if orientation == "law" else "(fun a b => op P b a)"
    lines = [
        "import ClauseReflect",
        "open ClauseReflect",
        "",
        "/-!",
        f"# {ident}: a clause model, kernel-checked by reflection (swarm role B2)",
        f"Law as stored: {entry_law_text}",
        f"Program (stored text, orientation {orientation}): {program_text}",
        f"Provenance: {provenance}",
        "Credit: the program was proposed by the machinery named in the provenance (Trace-Tree single-clause mask",
        "construction, arXiv 2609.05690, when kind = mask); this file only replays it in the Lean kernel.",
        f"Criterion: {mode} (ClauseReflect.check with cfg = {lean_cfg(mode)}).",
        "-/",
        "",
        f"namespace {nm}",
        "",
        f"def P : Program := [{lclause(P[0])}" + "".join(f",\n  {lclause(c)}" for c in P[1:]) + "]",
        f"def t : Term Nat := {lt(law_or[1])}",
        f"def m0 : MTm := {lm(m0)}",
        f"def m1 : MTm := {lm(m1)}",
        f"def τ : List (Term UV) := [{tau_list}]",
        "",
        f"def cfg : Cfg := {lean_cfg(mode)}",
        "",
        f"theorem cert : check {FUEL} cfg P {law_or[0]} t m0 m1 {k} τ = true := by decide +kernel",
        "",
        "theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧",
        f"    ∀ {' '.join(names)} : M, {names[law_entry[0]]} = {stmt} :=",
        f"  ⟨Tree, {fdef}, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun {' '.join(names)} =>",
        f"    law_holds cert ({rho})⟩",
        "",
        f"end {nm}",
        "",
        f"#print axioms {nm}.model",
        "",
    ]
    return "\n".join(lines)


def compile_lean(path, timeout=600):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(BUILD)
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, TOOLCHAIN, str(path)], capture_output=True, text=True, timeout=timeout, env=env,
                           encoding="utf-8", errors="replace")
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -1
    secs = round(time.time() - t0, 2)
    axioms_ok = ("depends on axioms: [propext, Classical.choice, Quot.sound]" in out or
                 "depends on axioms: [propext, Quot.sound]" in out or
                 "depends on axioms: [Classical.choice, propext, Quot.sound]" in out)
    bad = any(w in out for w in ("sorry", "native_decide", "error", "Lean.ofReduceBool"))
    return {"exit": code, "secs": secs, "axioms_line": [ln for ln in out.splitlines() if "axioms" in ln][:2],
            "axioms_ok": axioms_ok and not bad and code == 0, "out_head": out[:600]}


def sha256_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


# ---------------------------------------------------------------- data sets
def _orient(law_entry, orientation):
    from protected.phase5.terms5 import dual, mirror, canon
    if orientation in ("law", "L", None):
        n = 1 + max(_pvars(law_entry[1]) | {law_entry[0]})
        return law_entry, list(range(n))
    # canonical dual and the map from its variable indices to the entry's
    lhs, rhs = mirror(law_entry[0]), mirror(law_entry[1])
    order = []

    def vl(t):
        if is_var(t):
            if t not in order:
                order.append(t)
        else:
            vl(t[0])
            vl(t[1])
    vl(lhs)
    vl(rhs)
    law_or = canon(lhs, rhs)
    assert law_or == dual(law_entry)
    return law_or, order          # order[i] = entry variable that became canonical index i


def load_set(name):
    """Accepted candidates of one stored file: list of dicts {id, law, program, orientation, kind, src}."""
    rows = []
    if name == "clause":
        f = LAB / "runs8" / "sweep" / "clause.jsonl"
        for i, l in enumerate(f.read_text(encoding="utf-8").splitlines()):
            r = json.loads(l)
            if r.get("accepted"):
                rows.append({"id": r["id"], "law": r["law"], "program": r["program"],
                             "orientation": r.get("orientation", "law"), "kind": r.get("kind"),
                             "src": f"runs8/sweep/clause.jsonl:{i + 1}"})
    elif name == "budget":
        f = LAB / "runs8" / "sweep" / "budget_probe.jsonl"
        for i, l in enumerate(f.read_text(encoding="utf-8").splitlines()):
            r = json.loads(l)
            if r.get("accepted"):
                rows.append({"id": r["id"], "law": r["law"], "program": r["program"],
                             "orientation": r.get("orientation", "law"), "kind": r.get("kind"),
                             "src": f"runs8/sweep/budget_probe.jsonl:{i + 1}"})
    elif name == "open":
        f = LAB / "runs8" / "clause" / "open_probe.jsonl"
        for i, l in enumerate(f.read_text(encoding="utf-8").splitlines()):
            r = json.loads(l)
            if r.get("accepted"):
                rows.append({"id": r["id"], "law": r["law"], "program": r["program"],
                             "orientation": r.get("orientation", "law"), "kind": r.get("by"),
                             "src": f"runs8/clause/open_probe.jsonl:{i + 1}"})
    elif name == "vet":
        f = LAB / "runs8" / "clause" / "r10_s0_vet.jsonl"
        for i, l in enumerate(f.read_text(encoding="utf-8").splitlines()):
            r = json.loads(l)
            if r.get("check_law") and r["check_law"][0]:
                rows.append({"id": r["id"], "law": r["law"], "program": r["program"],
                             "orientation": "law", "kind": r.get("by"),
                             "src": f"runs8/clause/r10_s0_vet.jsonl:{i + 1}"})
    elif name == "dev":
        f = LAB / "runs8" / "clause" / "rows_clause.json"
        for i, r in enumerate(json.loads(f.read_text(encoding="utf-8"))):
            rows.append({"id": f"dev{i:04d}", "law": r["law"], "program": r["target"], "orientation": "law",
                         "kind": "archive", "src": f"runs8/clause/rows_clause.json[{i}]"})
    elif name == "austin10":
        from protected.phase5 import record5
        for k, s in record5.KNOWN_AUSTIN_10.items() if isinstance(record5.KNOWN_AUSTIN_10, dict) else []:
            rows.append({"id": k, "law": s, "program": None, "orientation": "law", "kind": "none", "src": "record5"})
    else:
        raise ValueError(name)
    return rows


def prepare(row):
    """Parse the entry, orient it, parse the program.  Returns (law_entry, law_or, ren, P) or raises."""
    from protected.phase5.terms5 import parse_law
    from protected.phase6.clausedsl6 import parse_program, nvars
    law_entry = parse_law(row["law"])
    law_or, ren = _orient(law_entry, row["orientation"])
    P = parse_program(row["program"], nvars(law_or))
    return law_entry, law_or, ren, P


def measure_rows(rows, out_path, cap_secs=None, configs=tuple(CONFIGS)):
    done = set()
    if out_path.exists():
        for l in out_path.read_text(encoding="utf-8").splitlines():
            try:
                done.add(json.loads(l)["id"])
            except Exception:
                pass
    t_start = time.time()
    with out_path.open("a", encoding="utf-8") as fo:
        for row in rows:
            if row["id"] in done:
                continue
            if cap_secs is not None and time.time() - t_start > cap_secs:
                print("cap reached", flush=True)
                break
            rec = {"id": row["id"], "src": row["src"], "kind": row["kind"], "orientation": row["orientation"]}
            t0 = time.time()
            try:
                law_entry, law_or, ren, P = prepare(row)
                rec["clauses"] = len(P)
                rec["inner_nodes"] = len(flatten(all_opq(law_or[1][0]))) + len(flatten(all_opq(law_or[1][1])))
                a = analyse(law_or, P, configs)
                for key in configs:
                    if key in a:
                        rec[key] = a[key]
                        st = a.get(key + "_stats", {})
                        rec[key + "_stats"] = {k: st.get(k) for k in ("clash_calls", "states", "closed_cases",
                                                                     "imp_calls", "free_nodes", "opaque_nodes",
                                                                     "root", "func", "capped", "fuel_out",
                                                                     "secs", "first_fail")}
                rec["root_options"] = a["root_options"]
            except Exception as e:      # recorded, never a pass
                rec["error"] = repr(e)[:300]
            rec["secs"] = round(time.time() - t0, 3)
            fo.write(json.dumps(rec) + "\n")
            fo.flush()


def summarise(path):
    rows = [json.loads(l) for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
    n = len(rows)
    s = {"rows": n,
         "errors": sum(1 for r in rows if "error" in r),
         "root_derivable": sum(1 for r in rows if r.get("root_options", 0) > 0),
         "multi_clause": sum(1 for r in rows if r.get("clauses", 1) > 1),
         "secs_total": round(sum(r.get("secs", 0) for r in rows), 1)}
    for name in CONFIGS:
        if any(name in r for r in rows):
            s[name] = sum(1 for r in rows if r.get(name))
            s[name + "_capped"] = sum(1 for r in rows if (r.get(name + "_stats") or {}).get("capped"))
    s["any"] = sum(1 for r in rows if any(r.get(name) for name in CONFIGS))
    return s


# ---------------------------------------------------------------- emission driver
EMIT_PREF = ("nooverlap", "branch", "bprem0", "bprem1", "bprem2", "carry1", "carry2")


def emit_rows(rows, set_name, mode_pref=EMIT_PREF, cap_secs=None, limit=None, outdir=None,
              ledger=None):
    """mode_pref: criteria to try, in order; the first that passes is emitted."""
    outdir = outdir or (LEANDIR / ("dev" if set_name == "dev" else "laws"))
    outdir.mkdir(parents=True, exist_ok=True)
    ledger = ledger or (OUT / f"emit_{set_name}.jsonl")
    done = set()
    if ledger.exists():
        for l in ledger.read_text(encoding="utf-8").splitlines():
            try:
                r = json.loads(l)
                if r.get("status") in ("verified", "not_eligible", "failed"):
                    done.add(r["id"])
            except Exception:
                pass
    t_start = time.time()
    n_new = 0
    with ledger.open("a", encoding="utf-8") as fo:
        for row in rows:
            if row["id"] in done:
                continue
            if cap_secs is not None and time.time() - t_start > cap_secs:
                print("cap reached", flush=True)
                break
            if limit is not None and n_new >= limit:
                break
            n_new += 1
            rec = {"id": row["id"], "src": row["src"], "time": time.strftime("%Y-%m-%d %H:%M:%S")}
            try:
                law_entry, law_or, ren, P = prepare(row)
                a = analyse(law_or, P, mode_pref, first_only=True)
                mode = next((m for m in mode_pref if a.get(m)), None)
                if mode is None:
                    rec["status"] = "not_eligible"
                    rec.update({m: a.get(m) for m in mode_pref})
                    fo.write(json.dumps(rec) + "\n")
                    fo.flush()
                    continue
                cert = a[mode + "_cert"]
                prov = f"{row['src']} (id {row['id']}, kind {row['kind']})"
                text = emit_lean(row["id"], row["law"], row["program"], row["orientation"], law_entry, law_or,
                                 ren, P, cert, mode, prov)
                fname = outdir / ("Cert_" + "".join(ch if ch.isalnum() else "_" for ch in row["id"]) + ".lean")
                fname.write_text(text, encoding="utf-8")
                res = compile_lean(fname)
                rec.update({"mode": mode, "file": str(fname.relative_to(LAB)), "sha256": sha256_file(fname),
                            "lean": res, "status": "verified" if res["axioms_ok"] else "failed"})
            except Exception as e:
                rec["status"] = "error"
                rec["error"] = repr(e)[:300]
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            print(rec["id"], rec.get("status"), rec.get("mode"), (rec.get("lean") or {}).get("secs"), flush=True)


# ================================================================ version 2: certificate-guided machine
# Mirrors ClauseReflect.lean v2 (`run`, `Task`, `Ins`).  Python searches for the instruction stream; the kernel
# replays it.  Tasks: ('walk', L, E, O) and ('ref', k, G, E); instructions: ('nobr',), ('br', flags),
# ('clash',), ('split', i, keeps).

SEARCH_NODES = 60_000      # search budget per law and root option (refute/walk calls); exceeding it = no certificate
SPLITS_MAX = 6             # iterative deepening bound on goal splits along a refutation path
KEEPS_MAX = 2              # premise expansions along a refutation path


def u_of(nd):
    return (nd[1], nd[2])


def feq_of(nd):
    u0, u1 = nd[1], nd[2]
    return (atom_of((u0, u1)), ("n", atom_of(u0), atom_of(u1)))


def ex_eqs(nd, j, c):
    u = u_of(nd)
    return [(atom_of(u), copy_in(u, j, c.head[2]))] + fire_eqs(nd[1], nd[2], j, c)


def eqs_fr(k, g, c):
    return [(g[0], fr_copy(k, c.head[0])), (g[1], fr_copy(k, c.head[1])), (g[2], fr_copy(k, c.head[2]))]


def free_ts(P, nd, E, O):
    u = u_of(nd)
    return [("ref", 0, prems_cl(u, j, c) + O, fire_eqs(nd[1], nd[2], j, c) + E) for j, c in enumerate(P)]


def case_t(L, E, O, f):
    return ("ref", 0, O, E) if f else ("walk", L, E, O)


def br_ts(P, nd, L, E, O, fl):
    u = u_of(nd)
    out = [case_t(L, [feq_of(nd)] + E, O, fl[0])]
    for j, c in enumerate(P):
        out.append(case_t(L, ex_eqs(nd, j, c) + E, prems_cl(u, j, c) + O, fl[j + 1]))
    return out


def split_ts(k, g, G, E, P, ks):
    return [("ref", k + 1, (prems_fr(k, c) if kp else []) + G, eqs_fr(k, g, c) + E) for c, kp in zip(P, ks)]


def fresh_ok(k, G, E):
    return not (any(_has_fr(k, a) or _has_fr(k, b) or _has_fr(k, c) for a, b, c in G) or
                any(_has_fr(k, a) or _has_fr(k, b) for a, b in E))


def machine(P, I, T, steps=FUEL, fuel=FUEL):
    """Mirror of Lean `run`.  Returns (ok, steps_used, clash_calls)."""
    T = list(T)
    ip, used, clashes = 0, 0, 0
    while T:
        if used >= steps:
            return False, used, clashes
        used += 1
        tk = T.pop(0)
        if tk[0] == "walk":
            L, E, O = tk[1], tk[2], tk[3]
            if not L:
                continue
            nd, L2 = L[0], L[1:]
            if nd[0]:
                T = free_ts(P, nd, E, O) + [("walk", L2, [feq_of(nd)] + E, O)] + T
                continue
            if ip >= len(I):
                return False, used, clashes
            ins = I[ip]
            ip += 1
            if ins[0] == "nobr":
                T = [("walk", L2, E, O)] + T
            elif ins[0] == "br":
                if len(ins[1]) != len(P) + 1:
                    return False, used, clashes
                T = br_ts(P, nd, L2, E, O, ins[1]) + T
            else:
                return False, used, clashes
        else:
            k, G, E = tk[1], tk[2], tk[3]
            if ip >= len(I):
                return False, used, clashes
            ins = I[ip]
            ip += 1
            if ins[0] == "clash":
                clashes += 1
                if not clash(E, fuel):
                    return False, used, clashes
            elif ins[0] == "clashSub":
                clashes += 1
                if not clash([E[i] for i in ins[1] if i < len(E)], fuel):
                    return False, used, clashes
            elif ins[0] == "split":
                i, ks = ins[1], ins[2]
                if i >= len(G) or len(ks) != len(P) or not fresh_ok(k, G, E):
                    return False, used, clashes
                g = G[i]
                G2 = G[:i] + G[i + 1:]
                T = [("ref", k, G2, [(g[2], ("n", g[0], g[1]))] + E)] + split_ts(k, g, G2, E, P, ks) + T
            else:
                return False, used, clashes
    return True, used, clashes


def mus(E):
    """Deletion-based minimal unsatisfiable sub-list (positions, in order) of equations E that clash."""
    idx = list(range(len(E)))
    i = 0
    while i < len(idx):
        trial = idx[:i] + idx[i + 1:]
        if clash([E[j] for j in trial]):
            idx = trial
        else:
            i += 1
    return idx


def shrink(P, I, T):
    """Replay I on tasks T (as `machine`) and replace each `clash` by `clashSub` on a minimal sub-list."""
    T = list(T)
    out = []
    ip = 0
    while T:
        tk = T.pop(0)
        if tk[0] == "walk":
            L, E, O = tk[1], tk[2], tk[3]
            if not L:
                continue
            nd, L2 = L[0], L[1:]
            if nd[0]:
                T = free_ts(P, nd, E, O) + [("walk", L2, [feq_of(nd)] + E, O)] + T
                continue
            ins = I[ip]
            ip += 1
            out.append(ins)
            if ins[0] == "nobr":
                T = [("walk", L2, E, O)] + T
            else:
                T = br_ts(P, nd, L2, E, O, ins[1]) + T
        else:
            k, G, E = tk[1], tk[2], tk[3]
            ins = I[ip]
            ip += 1
            if ins[0] == "clash":
                ix = mus(E)
                out.append(("clash",) if len(ix) == len(E) else ("clashSub", ix))
            elif ins[0] == "clashSub":
                out.append(ins)
            else:
                out.append(ins)
                i, ks = ins[1], ins[2]
                g = G[i]
                G2 = G[:i] + G[i + 1:]
                T = [("ref", k, G2, [(g[2], ("n", g[0], g[1]))] + E)] + split_ts(k, g, G2, E, P, ks) + T
    return out


class Budget(Exception):
    pass


GREEDY_SPLITS = 8          # splits along a path in the greedy refutation search
GREEDY_ALT = 2             # goals tried per level (best first) in the greedy search
V1_DEPTHS = (0, 1, 2)      # premise depths of the in-order fallback (the v1 `imp` strategy)
V1_STEPS = 64


class Search:
    """Finds an instruction stream for the walk of one law.

    Refutations: (1) greedy split search (goals ranked by how many of their cases close at once); (2) fallback:
    the in-order strategy of v1's `imp` (split the active goals in order, expand premises to a fixed depth).
    Walk: pass 1 never splits opaque nodes; pass 2 splits every opaque node (each case refuted if possible,
    else walked on)."""

    def __init__(self, P, nodes=SEARCH_NODES):
        self.P, self.nodes = P, nodes
        self.count = 0
        self.memo = {}

    def tick(self):
        self.count += 1
        if self.count > self.nodes:
            raise Budget()

    # ---- greedy
    def _children(self, k, G, i):
        g = G[i]
        return g, G[:i] + G[i + 1:]

    def greedy(self, k, G, E, s, d):
        self.tick()
        if clash(E):
            return [("clash",)]
        if s == 0 or not G:
            return None
        P = self.P
        scored = []
        for i, g in enumerate(G):
            G2 = G[:i] + G[i + 1:]
            E1 = [(g[2], ("n", g[0], g[1]))] + E
            closed = int(clash(E1)) + sum(int(clash(eqs_fr(k, g, c) + E)) for c in P)
            scored.append((-closed, i))
        scored.sort()
        for _, i in scored[:GREEDY_ALT]:
            g = G[i]
            G2 = G[:i] + G[i + 1:]
            E1 = [(g[2], ("n", g[0], g[1]))] + E
            raw = self.greedy(k, G2, E1, s - 1, d)
            if raw is None:
                continue
            parts, ks = [], []
            for c in P:
                E2 = eqs_fr(k, g, c) + E
                sub = self.greedy(k + 1, G2, E2, s - 1, d)
                kp = False
                if sub is None and d > 0:
                    sub = self.greedy(k + 1, prems_fr(k, c) + G2, E2, s - 1, d - 1)
                    kp = True
                if sub is None:
                    break
                parts.append(sub)
                ks.append(kp)
            else:
                return [("split", i, ks)] + raw + [x for p in parts for x in p]
        return None

    # ---- v1 in-order fallback: split goal 0 while active goals remain
    def inorder(self, n, d, k, na, G, E):
        """na = number of active goals at the front of G (the rest are carried but never split)."""
        self.tick()
        if n == 0:
            return None
        if na == 0:
            return [("clash",)] if clash(E) else None
        if clash(E):
            return [("clash",)]
        g, G2 = G[0], G[1:]
        E1 = [(g[2], ("n", g[0], g[1]))] + E
        raw = [("clash",)] if clash(E1) else self.inorder(n - 1, d, k, na - 1, G2, E1)
        if raw is None:
            return None
        parts, ks = [], []
        for c in self.P:
            E2 = eqs_fr(k, g, c) + E
            if clash(E2):
                parts.append([("clash",)])
                ks.append(False)
                continue
            pre = prems_fr(k, c) if d > 0 else []
            sub = self.inorder(n - 1, d - 1 if d > 0 else 0, k + 1, len(pre) + na - 1, pre + G2, E2)
            if sub is None:
                return None
            parts.append(sub)
            ks.append(d > 0)
        return [("split", 0, ks)] + raw + [x for p in parts for x in p]

    def refute_top(self, G, E, na):
        key = (repr(G), repr(E), na)
        if key in self.memo:
            return self.memo[key]
        r = None
        for s, d in ((0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (4, 2), (GREEDY_SPLITS, 2)):
            r = self.greedy(0, G, E, s, d)
            if r is not None:
                break
        if r is None:
            for d in V1_DEPTHS:
                r = self.inorder(V1_STEPS, d, 0, na, G, E)
                if r is not None:
                    break
        self.memo[key] = r
        return r

    # ---- walk
    def walk(self, L, E, O, branch):
        self.tick()
        if not L:
            return []
        nd, L2 = L[0], L[1:]
        P = self.P
        u = u_of(nd)
        if nd[0]:
            out = []
            for j, c in enumerate(P):
                pc = prems_cl(u, j, c)
                r = self.refute_top(pc + O, fire_eqs(nd[1], nd[2], j, c) + E, len(pc))
                if r is None:
                    return None
                out += r
            w = self.walk(L2, [feq_of(nd)] + E, O, branch)
            return None if w is None else out + w
        if not branch:
            w = self.walk(L2, E, O, branch)
            return None if w is None else [("nobr",)] + w
        fl, parts = [], []
        cases = [([feq_of(nd)] + E, O, 0)] + \
            [(ex_eqs(nd, j, c) + E, prems_cl(u, j, c) + O, len(c.prem)) for j, c in enumerate(P)]
        for E2, O2, na in cases:
            r = self.refute_top(O2, E2, na)
            if r is not None:
                fl.append(True)
                parts.append(r)
                continue
            w = self.walk(L2, E2, O2, branch)
            if w is None:
                return None
            fl.append(False)
            parts.append(w)
        return [("br", fl)] + [x for p in parts for x in p]


# ---------------------------------------------------------------- functionality certificates (ClauseReflectF)
def solve_b(E, fuel=FUEL):
    """Mirror of Lean `solve` (bindings newest first) or None."""
    E = list(E)
    B = []
    n = fuel
    while True:
        if n == 0:
            return None
        if not E:
            return B
        n -= 1
        (a, b), rest = E[0], E[1:]
        if a[0] == "n" and b[0] == "n":
            E = [(a[1], b[1]), (a[2], b[2])] + rest
        elif a[0] == "v" and b[0] == "v":
            if a[1] == b[1]:
                E = rest
            else:
                E = [(subst1(a[1], b, x), subst1(a[1], b, y)) for x, y in rest]
                B = [(a[1], b)] + B
        elif a[0] == "v":
            if occurs(a[1], b):
                return None
            E = [(subst1(a[1], b, x), subst1(a[1], b, y)) for x, y in rest]
            B = [(a[1], b)] + B
        else:
            if occurs(b[1], a):
                return None
            E = [(subst1(b[1], a, x), subst1(b[1], a, y)) for x, y in rest]
            B = [(b[1], a)] + B


def norm_b(B, s):
    for v, t in reversed(B):           # oldest first, as Lean's foldr
        s = subst1(v, t, s)
    return s


def same_b(E, s, t):
    B = solve_b(E)
    return B is not None and norm_b(B, s) == norm_b(B, t)


def pair_tasks(P):
    out = []
    for c in P:
        for c2 in P:
            out.append((2, prems_fr(0, c) + prems_fr(1, c2),
                        [(fr_copy(0, c.head[0]), fr_copy(1, c2.head[0])), (fr_copy(0, c.head[1]), fr_copy(1, c2.head[1]))],
                        fr_copy(0, c.head[2]), fr_copy(1, c2.head[2])))
    return out


def erun(P, I, T, steps=FUEL):
    """Mirror of Lean `erun`."""
    T = list(T)
    ip, used = 0, 0
    while T:
        if used >= steps or ip >= len(I):
            return False
        used += 1
        k, G, E, s, t = T.pop(0)
        ins = I[ip]
        ip += 1
        if ins[0] == "clash":
            if not clash(E):
                return False
        elif ins[0] == "same":
            if not same_b(E, s, t):
                return False
        else:
            i, ks = ins[1], ins[2]
            if i >= len(G) or len(ks) != len(P) or not fresh_ok(k, G, E) or _has_fr(k, s) or _has_fr(k, t):
                return False
            g = G[i]
            G2 = G[:i] + G[i + 1:]
            T = [(k, G2, [(g[2], ("n", g[0], g[1]))] + E, s, t)] + \
                [(k + 1, (prems_fr(k, c) if kp else []) + G2, eqs_fr(k, g, c) + E, s, t) for c, kp in zip(P, ks)] + T
    return True


class ESearch:
    def __init__(self, P, nodes=SEARCH_NODES):
        self.P, self.nodes, self.count = P, nodes, 0

    def tick(self):
        self.count += 1
        if self.count > self.nodes:
            raise Budget()

    def go(self, k, G, E, s, t, sp, d):
        self.tick()
        if clash(E):
            return [("clash",)]
        if same_b(E, s, t):
            return [("same",)]
        if sp == 0 or not G:
            return None
        P = self.P
        scored = []
        for i, g in enumerate(G):
            E1 = [(g[2], ("n", g[0], g[1]))] + E
            closed = int(clash(E1) or same_b(E1, s, t)) + \
                sum(int(clash(eqs_fr(k, g, c) + E) or same_b(eqs_fr(k, g, c) + E, s, t)) for c in P)
            scored.append((-closed, i))
        scored.sort()
        for _, i in scored[:GREEDY_ALT]:
            g = G[i]
            G2 = G[:i] + G[i + 1:]
            E1 = [(g[2], ("n", g[0], g[1]))] + E
            raw = self.go(k, G2, E1, s, t, sp - 1, d)
            if raw is None:
                continue
            parts, ks = [], []
            for c in P:
                E2 = eqs_fr(k, g, c) + E
                sub = self.go(k + 1, G2, E2, s, t, sp - 1, d)
                kp = False
                if sub is None and d > 0:
                    sub = self.go(k + 1, prems_fr(k, c) + G2, E2, s, t, sp - 1, d - 1)
                    kp = True
                if sub is None:
                    break
                parts.append(sub)
                ks.append(kp)
            else:
                return [("split", i, ks)] + raw + [x for p in parts for x in p]
        return None

    def task(self, tk):
        k, G, E, s, t = tk
        for sp, d in ((0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (4, 2), (GREEDY_SPLITS, 2)):
            r = self.go(k, G, E, s, t, sp, d)
            if r is not None:
                return r
        return None


def func_cert(P, nodes=SEARCH_NODES):
    """Instruction stream for ClauseReflectF.funcCheck2, or None."""
    S = ESearch(P, nodes)
    out = []
    try:
        for tk in pair_tasks(P):
            r = S.task(tk)
            if r is None:
                return None, S.count
            out += r
    except Budget:
        return None, S.count
    return (out if erun(P, out, pair_tasks(P)) else None), S.count


def certify(law, P, nodes=SEARCH_NODES, use_f=False):
    """Search a certificate: (k, m0, m1, tau, I) or (k, m0, m1, tau, I, IF) with use_f; or (None, stats)."""
    st = {"func": func_check(P), "root_options": 0, "search_nodes": 0, "budget_hit": False}
    IF = None
    if not st["func"]:
        if not use_f:
            return None, st
        IF, cnt = func_cert(P, nodes)
        st["func_cert"] = IF is not None
        st["func_search_nodes"] = cnt
        if IF is None:
            return None, st
    opts = derive(law, P)
    st["root_options"] = len(opts)
    for (k, m0, m1, tau) in opts:
        L = flatten(m0) + flatten(m1)
        I = None
        for branch in (False, True):
            S = Search(P, nodes)
            try:
                I = S.walk(L, [], [], branch)
            except Budget:
                I = None
                st["budget_hit"] = True
            st["search_nodes"] += S.count
            if I is not None:
                st["walk_mode"] = "branch" if branch else "nobranch"
                break
        if I is None:
            continue
        I = shrink(P, I, [("walk", L, [], [])])
        ok, used, clashes = machine(P, I, [("walk", L, [], [])])
        st.update({"replay_ok": ok, "steps": used, "clash_leaves": clashes, "instructions": len(I),
                   "free_nodes": sum(1 for n in L if n[0]), "opaque_nodes": sum(1 for n in L if not n[0]),
                   "br": sum(1 for x in I if x[0] == "br"), "splits": sum(1 for x in I if x[0] == "split")})
        if ok and root_ok(P, law[0], m0, m1, k, tau) and (erase(m0), erase(m1)) == law[1]:
            return ((k, m0, m1, tau, I) if IF is None else (k, m0, m1, tau, I, IF)), st
    return None, st


def lei(ins):
    if ins[0] in ("clash", "same"):
        return "." + ins[0]
    return f".split {ins[1]} [" + ", ".join("true" if f else "false" for f in ins[2]) + "]"


def li(ins):
    if ins[0] == "nobr":
        return ".nobr"
    if ins[0] == "clash":
        return ".clash"
    if ins[0] == "br":
        return ".br [" + ", ".join("true" if f else "false" for f in ins[1]) + "]"
    if ins[0] == "clashSub":
        return ".clashSub [" + ", ".join(str(i) for i in ins[1]) + "]"
    return f".split {ins[1]} [" + ", ".join("true" if f else "false" for f in ins[2]) + "]"


def lean_block(ident, entry_law_text, program_text, orientation, law_entry, law_or, ren, P, cert, provenance):
    """One law's namespace block (v2).  The theorem `model` is stated for the entry law in plain Lean."""
    k, m0, m1, tau, I = cert[:5]
    IF = cert[5] if len(cert) > 5 else None
    nv_entry = 1 + max(_pvars(law_entry[1]) | {law_entry[0]})
    names = [NAMES[i] for i in range(nv_entry)]
    tau_n = 1 + max(tau) if tau else 0
    tau_list = ", ".join(lu(tau.get(v, ("v", ("L", 0)))) for v in range(tau_n))
    nm = "Cert_" + "".join(ch if ch.isalnum() else "_" for ch in ident)
    stmt = lean_expr(law_entry[1], names)
    rho = "fun i => [" + ", ".join(names[ren[i]] for i in range(1 + max(_pvars(law_or[1]) | {law_or[0]}))) + \
          f"].getD i {names[0]}"
    fdef = "op P" if orientation in ("law", "L", None) else "(fun a b => op P b a)"
    ins = ", ".join(li(x) for x in I)
    if IF is not None:
        certline = (f"theorem cert : checkF {FUEL} {FUEL} P {law_or[0]} t m0 m1 {k} τ I IF = true := "
                    "by decide +kernel")
        extra = [f"def IF : List EIns := [{', '.join(lei(x) for x in IF)}]"]
        holds = "law_holdsF"
    else:
        certline = f"theorem cert : check {FUEL} {FUEL} P {law_or[0]} t m0 m1 {k} τ I = true := by decide +kernel"
        extra = []
        holds = "law_holds"
    return "\n".join([
        "/-!",
        f"## {ident}",
        f"Law as stored: {entry_law_text}",
        f"Program (stored text, orientation {orientation}): {program_text}",
        f"Provenance: {provenance}",
        "-/",
        f"namespace {nm}",
        "",
        f"def P : Program := [{lclause(P[0])}" + "".join(f",\n  {lclause(c)}" for c in P[1:]) + "]",
        f"def t : Term Nat := {lt(law_or[1])}",
        f"def m0 : MTm := {lm(m0)}",
        f"def m1 : MTm := {lm(m1)}",
        f"def τ : List (Term UV) := [{tau_list}]",
        f"def I : List Ins := [{ins}]",
        *extra,
        "",
        certline,
        "",
        "theorem model : ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧",
        f"    ∀ {' '.join(names)} : M, {names[law_entry[0]]} = {stmt} :=",
        f"  ⟨Tree, {fdef}, ⟨.atom 0, .atom 1, tree_nontrivial⟩, fun {' '.join(names)} =>",
        f"    {holds} cert ({rho})⟩",
        "",
        f"end {nm}",
        "",
    ]), nm


def lean_file(blocks, title, use_f=False):
    head = ["import ClauseReflectF" if use_f else "import ClauseReflect", "open ClauseReflect", "",
            "/-!", f"# {title}",
            "Clause models kernel-checked by reflection (swarm role B2, ClauseReflect v2).",
            "Credit: each program was proposed by the machinery named in its provenance (single-clause masks are the",
            "Trace-Tree construction, arXiv 2609.05690); this file only replays them in the Lean kernel.",
            "-/", ""]
    body = [b for b, _ in blocks]
    tail = [f"#print axioms {nm}.model" for _, nm in blocks]
    return "\n".join(head + body + tail) + "\n"


def compile_batch(path, names, timeout=900):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(BUILD)
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, TOOLCHAIN, "-j", "1", str(path)], capture_output=True, text=True,
                           timeout=timeout, env=env, encoding="utf-8", errors="replace")
        out, code = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, code = "TIMEOUT", -1
    secs = round(time.time() - t0, 2)
    good = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    per = {}
    for nm in names:
        line = next((ln for ln in out.splitlines() if ln.startswith(f"'{nm}.model' depends on axioms")), None)
        per[nm] = bool(line) and line.endswith(good)
    clean = code == 0 and not any(w in out for w in ("sorry", "native_decide", "ofReduceBool", "error"))
    return {"exit": code, "secs": secs, "clean": clean, "per": per, "out_head": out[:800]}


def measure2_rows(rows, out_path, cap_secs=None, nodes=SEARCH_NODES):
    done = set()
    if out_path.exists():
        for l in out_path.read_text(encoding="utf-8").splitlines():
            try:
                done.add(json.loads(l)["id"])
            except Exception:
                pass
    t_start = time.time()
    with out_path.open("a", encoding="utf-8") as fo:
        for row in rows:
            if row["id"] in done:
                continue
            if cap_secs is not None and time.time() - t_start > cap_secs:
                print("cap reached", flush=True)
                break
            rec = {"id": row["id"], "src": row["src"], "kind": row["kind"], "orientation": row["orientation"]}
            t0 = time.time()
            try:
                law_entry, law_or, ren, P = prepare(row)
                rec["clauses"] = len(P)
                cert, st = certify(law_or, P, nodes)
                rec["cert"] = cert is not None
                rec["stats"] = st
            except Exception as e:
                rec["error"] = repr(e)[:300]
            rec["secs"] = round(time.time() - t0, 3)
            fo.write(json.dumps(rec) + "\n")
            fo.flush()


def summarise2(path):
    rows = [json.loads(l) for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
    certs = [r for r in rows if r.get("cert")]
    leaves = sorted(r["stats"]["clash_leaves"] for r in certs)
    return {"rows": len(rows), "errors": sum(1 for r in rows if "error" in r),
            "func_fail": sum(1 for r in rows if not (r.get("stats") or {}).get("func", True)),
            "no_root": sum(1 for r in rows if (r.get("stats") or {}).get("func") and
                           (r.get("stats") or {}).get("root_options", 0) == 0),
            "certified_python": len(certs),
            "budget_hit": sum(1 for r in rows if (r.get("stats") or {}).get("budget_hit")),
            "clash_leaves_median": leaves[len(leaves) // 2] if leaves else None,
            "clash_leaves_max": leaves[-1] if leaves else None,
            "secs_total": round(sum(r.get("secs", 0) for r in rows), 1)}


TARGET_SETS = ("clause", "budget", "open", "vet")
TARGET_BUDGET_FILE = OUT / "target_cpu_budget.json"   # cumulative wall seconds of target batch runs (all sets)
TARGET_BUDGET_SECS = 25 * 60


def budget_used():
    try:
        return json.loads(TARGET_BUDGET_FILE.read_text())["secs"]
    except Exception:
        return 0.0


def budget_add(secs, note):
    d = {"secs": 0.0, "log": []}
    try:
        d = json.loads(TARGET_BUDGET_FILE.read_text())
    except Exception:
        pass
    d["secs"] = round(d["secs"] + secs, 1)
    d["log"].append({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "secs": round(secs, 1), "note": note})
    TARGET_BUDGET_FILE.write_text(json.dumps(d, indent=1))


def emit2_rows(rows, set_name, batch=20, cap_secs=None, limit=None, outdir=None, ledger=None, nodes=SEARCH_NODES,
               target=False, use_f=False, only_ids=None):
    """Search, write batched Lean files, compile, record per law.  Resumable through the ledger.
    target=True: every batch's wall time is charged to the swarm's 25-minute target budget, and the run stops
    before a batch once that budget is spent."""
    outdir = outdir or (LEANDIR / ("dev" if set_name.startswith("dev") else "laws"))
    outdir.mkdir(parents=True, exist_ok=True)
    ledger = ledger or (OUT / f"emit2_{set_name}.jsonl")
    done = set()
    if ledger.exists():
        for l in ledger.read_text(encoding="utf-8").splitlines():
            try:
                r = json.loads(l)
                if r.get("status") in ("verified", "no_certificate", "lean_failed"):
                    done.add(r["id"])
            except Exception:
                pass
    t_start = time.time()
    todo = [r for r in rows if r["id"] not in done and (only_ids is None or r["id"] in only_ids)]
    if limit is not None:
        todo = todo[:limit]
    bno = 0
    while todo:
        if cap_secs is not None and time.time() - t_start > cap_secs:
            print("cap reached", flush=True)
            break
        if target and budget_used() >= TARGET_BUDGET_SECS:
            print("target budget spent", budget_used(), flush=True)
            break
        t_batch = time.time()
        chunk, todo = todo[:batch], todo[batch:]
        blocks, recs = [], []
        for row in chunk:
            rec = {"id": row["id"], "src": row["src"], "time": time.strftime("%Y-%m-%d %H:%M:%S")}
            try:
                law_entry, law_or, ren, P = prepare(row)
                t0 = time.time()
                cert, st = certify(law_or, P, nodes, use_f=use_f)
                rec["search_secs"] = round(time.time() - t0, 3)
                rec["stats"] = st
                if cert is None:
                    rec["status"] = "no_certificate"
                    recs.append(rec)
                    continue
                prov = f"{row['src']} (id {row['id']}, kind {row['kind']})"
                blk, nm = lean_block(row["id"], row["law"], row["program"], row["orientation"], law_entry,
                                     law_or, ren, P, cert, prov)
                blocks.append((blk, nm))
                rec["theorem"] = nm + ".model"
                recs.append(rec)
            except Exception as e:
                rec["status"] = "error"
                rec["error"] = repr(e)[:300]
                recs.append(rec)
        if blocks:
            stamp = time.strftime("%Y%m%d_%H%M%S")
            fname = outdir / f"Batch_{set_name}_{stamp}_{bno:03d}.lean"
            bno += 1
            fname.write_text(lean_file(blocks, f"{set_name} batch {fname.stem}", use_f), encoding="utf-8")
            res = compile_batch(fname, [nm for _, nm in blocks])
            sha = sha256_file(fname)
            for rec in recs:
                if "theorem" not in rec:
                    continue
                nm = rec["theorem"][:-len(".model")]
                rec.update({"file": str(fname.relative_to(LAB)), "sha256": sha, "batch_exit": res["exit"],
                            "batch_secs": res["secs"], "batch_clean": res["clean"]})
                rec["status"] = "verified" if (res["per"].get(nm) and res["exit"] == 0 and res["clean"]) \
                    else "lean_failed"
                if rec["status"] != "verified":
                    rec["lean_out"] = res["out_head"]
        with ledger.open("a", encoding="utf-8") as fo:
            for rec in recs:
                fo.write(json.dumps(rec) + "\n")
        if target:
            budget_add(time.time() - t_batch, f"emit2 {set_name} batch of {len(chunk)}")
        print(time.strftime("%H:%M:%S"), "batch", bno, {s: sum(1 for r in recs if r.get("status") == s)
                                                       for s in ("verified", "no_certificate", "lean_failed",
                                                                 "error")}, flush=True)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["dev", "measure", "emit", "summary", "measure2", "emit2", "summary2",
                                    "measure_t", "emitF"])
    ap.add_argument("--batch", type=int, default=20)
    ap.add_argument("--set", default="dev")
    ap.add_argument("--cap-min", type=float, default=None)
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--configs", default=",".join(CONFIGS))
    a = ap.parse_args(argv)
    OUT.mkdir(parents=True, exist_ok=True)
    cap = None if a.cap_min is None else a.cap_min * 60
    configs = tuple(a.configs.split(","))
    if a.cmd == "dev":
        p = Path(a.out) if a.out else OUT / "measure_dev.jsonl"
        measure_rows(load_set("dev"), p, cap, configs)
        print(json.dumps(summarise(p)))
    elif a.cmd == "measure":
        p = Path(a.out) if a.out else OUT / f"measure_{a.set}.jsonl"
        measure_rows(load_set(a.set), p, cap, configs)
        print(json.dumps(summarise(p)))
    elif a.cmd == "summary":
        print(json.dumps(summarise(Path(a.out))))
    elif a.cmd == "emit":
        emit_rows(load_set(a.set), a.set, cap_secs=cap, limit=a.limit,
                  ledger=Path(a.out) if a.out else None)
    elif a.cmd == "measure2":
        p = Path(a.out) if a.out else OUT / f"measure2_{a.set}.jsonl"
        rows = load_set(a.set)
        if a.limit is not None:
            rows = rows[:a.limit]
        measure2_rows(rows, p, cap)
        print(json.dumps(summarise2(p)))
    elif a.cmd == "summary2":
        print(json.dumps(summarise2(Path(a.out))))
    elif a.cmd == "emit2":
        emit2_rows(load_set(a.set), a.set, batch=a.batch, cap_secs=cap, limit=a.limit,
                   ledger=Path(a.out) if a.out else None, target=a.set in TARGET_SETS)
    elif a.cmd == "emitF":
        # second pass with certified functionality (ClauseReflectF) on the rows that failed funcCheck
        src = Path(a.out) if a.out else OUT / f"emit2_{a.set}.jsonl"
        ids = set()
        for l in src.read_text(encoding="utf-8").splitlines():
            r = json.loads(l)
            if r.get("status") == "no_certificate" and (r.get("stats") or {}).get("func") is False:
                ids.add(r["id"])
        emit2_rows(load_set(a.set), a.set + "F", batch=a.batch, cap_secs=cap, limit=a.limit,
                   ledger=OUT / f"emitF_{a.set}.jsonl", target=a.set in TARGET_SETS, use_f=True, only_ids=ids)
    elif a.cmd == "measure_t":
        # cheap NO-OVERLAP / BRANCH measurement on a target set, charged to the target budget
        if budget_used() >= TARGET_BUDGET_SECS:
            print("target budget spent", budget_used())
            return 0
        p = Path(a.out) if a.out else OUT / f"measure_{a.set}.jsonl"
        t0 = time.time()
        measure_rows(load_set(a.set), p, cap, configs)
        budget_add(time.time() - t0, f"measure {a.set} {a.configs}")
        print(json.dumps(summarise(p)))
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
