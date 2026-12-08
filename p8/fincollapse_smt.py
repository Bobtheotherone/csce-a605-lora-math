"""p8/fincollapse_smt.py -- finite-collapse engine II (swarm role A2, 2026-11-20): SMT-guided GROUND proofs that every
finite model of a magma law  x = t  is trivial, checked by an own congruence-closure checker and certified by Lean 4 +
Mathlib.  Independent of role A1 (different algorithm: no saturation prover, no Vampire; z3 E-matching + proof
objects + ground reconstruction).

MATHEMATICS (finite-sound facts).  L is  x = t  with x a variable occurring in t.
 (F) COVER FACTS.  Let sigma identify some of the variables other than x (a set partition of them, one
     representative per block; sigma = identity included) and t' = t[sigma].  Let s != t' be a subterm of t' that
     contains x and covers x: every occurrence of x in t' lies inside an occurrence of s.  Let Phi be t' with every
     occurrence of s replaced by a hole (x does not occur in Phi).  Then for all values of the parameters p = vars(Phi)
     and every element x:   x = Phi_p( s(x, ...) ),  so the unary map Phi_p : M -> M is SURJECTIVE in every model.
     In a FINITE model it is therefore INJECTIVE (Finite.injective_iff_surjective).  With sigma = identity and one
     occurrence of s these are the prefixes of the x-spine (the common prefix of all positions of x).
 (T) STEP FACTS.  If a one-hole fact Phi factors as Phi = Outer[D] with D one product (c*hole or hole*c), then D_c is
     injective (from Phi's injectivity by congruence through Outer) and, in a finite model, surjective.
 Encoding.  Each fact F gets a function symbol gF (one argument per parameter, plus one):
     linv_F :  gF(p, Phi[u]) = u        (holds in a finite model with gF(p, -) := Function.invFun Phi_p, by injectivity)
     rinv_F :  Phi[gF(p, w)] = w        (holds by surjectivity: always for (F), in finite models for (T))
 So  L + {linv, rinv} + (a != b)  is a set of universal equations true in every finite model of L (with gF read as
 invFun).  If it is unsat, every finite model of L is trivial.

ALGORITHM.
 1. facts(law, level)        level 0: spine prefixes; 1: + step facts; 2: + all cover facts (identifications).
 2. z3 (E-matching only, MBQI off; proof objects on) on the universal equations plus  ca != cb.  The portfolio runs
    the law as written (orientation L) and its dual (D, then mirrored back: the mirror image of a ground proof for
    dual(L) is a ground proof for L).
 3. on unsat: every 'quant-inst' step of z3's proof gives a ground instance; it is matched back to the axiom schema
    it instantiates (own matcher) and RE-GENERATED from (axiom, substitution) by this module (the instance text that
    goes to the checker and to Lean never comes from z3).
 4. ground minimisation: z3 QF_UF unsat core over the instances, then greedy deletion with the own checker.
 5. OWN CHECKER (trusted part 1): congruence closure over the regenerated ground equations; it must merge ca and cb.
    It also re-derives every fact used from the law (syntactic conditions above).
 6. Lean 4 + Mathlib (trusted part 2, the acceptor): the file states
        theorem no_nontrivial_finite (M : Type) [Mul M] [Finite M] (h : forall x y .. : M, x = t) : forall a b : M, a = b
    and proves it by: surjectivity of each fact's map from h (explicit witness), injectivity via
    Finite.injective_iff_surjective, gF := invFun by `obtain`, the ground instances as `have`s, then `grind` on the
    ground equations only (all quantified hypotheses are cleared first).  Compiled by lean.exe with MDProofs' LEAN_PATH
    (import Mathlib.Data.Fintype.Card); accepted iff exit 0, no error, no sorry, and `#print axioms` lists only
    propext, Classical.choice, Quot.sound.

Human-written machinery (credit, INVARIANTS A1): the fact theory, encoding, extraction, checker and Lean schema are
written by the role-A2 agent; they are general (any law x = t) and were developed on non-target laws only
(KNOWN_AUSTIN_10, ALPS TRIVIAL / HAS_FINITE_MODEL laws off the open list, p8.common.dev_laws()).  Settings for target
runs are frozen in runs8/swarm/A2/frozen_settings.json before any target is touched.

CLI (from lab/, PYTHONPATH = compat;lab):
  python -m p8.fincollapse_smt one --law "x = y*(x*(x*(y*(z*z))))" [--lean]
  python -m p8.fincollapse_smt dev --set austin10|trivial|hfm|devlaws [--n N] [--lean]
  python -m p8.fincollapse_smt freeze                 write frozen settings + target list (pre-registration)
  python -m p8.fincollapse_smt targets --part open|hsample [--cpu-cap S]   frozen run, resumable
  python -m p8.fincollapse_smt lean --rows FILE        compile certificates of stored proofs (bundles)
  python -m p8.fincollapse_smt table                   tables from stored files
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
from pathlib import Path

import z3

from protected.phase5.terms5 import NAMES, class_key, dual, mirror, parse_law, show_law, var_list, variables

def _find_lab():
    for q in Path(__file__).resolve().parents:
        if (q / "protected").is_dir() and (q / "p8").is_dir():
            return q
    return Path(r"D:\Claude\Project_LoRA\lab")


LAB = _find_lab()          # also right for the frozen copy runs8/swarm/A2/frozen_code_v*.py
OUT = LAB / "runs8" / "swarm" / "A2"
PROOFS = LAB / "proofs" / "phase8" / "fincollapse_smt"
HOLE = -1
U_HOLE = 1000          # schema variable: the argument of a fact map (linv)
U_TGT = 1001           # schema variable: the target of a fact map (rinv)

LEAN_EXE = r"C:\Users\dimen\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe"
_MD = r"C:\Users\dimen\mdtools\lean\MDProofs"
LEAN_PATH = ";".join([_MD + r"\.lake\packages\%s\.lake\build\lib\lean" % p for p in
                      ("Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient",
                       "plausible", "mathlib")]
                     + [_MD + r"\.lake\build\lib\lean",
                        r"c:\Users\dimen\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean"])
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


# ============================================================== terms
# terms5 terms: variable = int, product = 2-tuple.  The hole is the variable HOLE = -1.
# FO terms (schemas and ground terms): variable = int, constant = str, application = (symbol, arg, ...) with
# symbol 'm' for the product and 'g<F>' for the function of fact F.

def positions(t, p=()):
    out = [(p, t)]
    if not isinstance(t, int):
        out += positions(t[0], p + (0,))
        out += positions(t[1], p + (1,))
    return out


def at(t, p):
    for i in p:
        t = t[i]
    return t


def replace_at(t, p, s):
    if not p:
        return s
    if p[0] == 0:
        return (replace_at(t[0], p[1:], s), t[1])
    return (t[0], replace_at(t[1], p[1:], s))


def rename5(t, m):
    return m.get(t, t) if isinstance(t, int) else (rename5(t[0], m), rename5(t[1], m))


def replace_all(t, s, new):
    """t with every occurrence of the subterm s replaced by new (occurrences of s are disjoint)."""
    if t == s:
        return new
    if isinstance(t, int):
        return t
    return (replace_all(t[0], s, new), replace_all(t[1], s, new))


def fo(t, hole=None):
    """terms5 term -> FO term; the hole (if any) becomes `hole`."""
    if isinstance(t, int):
        if t == HOLE:
            assert hole is not None
            return hole
        return t
    return ("m", fo(t[0], hole), fo(t[1], hole))


def fsubst(t, s):
    if isinstance(t, int):
        return s[t]
    if isinstance(t, str):
        return t
    return (t[0],) + tuple(fsubst(a, s) for a in t[1:])


def fmatch(p, t, s):
    """extend substitution s so that p.s == t (p a schema with int variables), or return None."""
    if isinstance(p, int):
        if p in s:
            return s if s[p] == t else None
        s = dict(s)
        s[p] = t
        return s
    if isinstance(p, str):
        return s if p == t else None
    if isinstance(t, (int, str)) or t[0] != p[0] or len(t) != len(p):
        return None
    for a, b in zip(p[1:], t[1:]):
        s = fmatch(a, b, s)
        if s is None:
            return None
    return s


def fmirror(t, fmap=None):
    if isinstance(t, (int, str)):
        return t
    if t[0] == "m":
        return ("m", fmirror(t[2], fmap), fmirror(t[1], fmap))
    return ((fmap or {}).get(t[0], t[0]),) + tuple(fmirror(a, fmap) for a in t[1:])


def fjson(t):
    if isinstance(t, (int, str)):
        return t
    return [t[0]] + [fjson(a) for a in t[1:]]


def funjson(j):
    if isinstance(j, (int, str)):
        return j
    return (j[0],) + tuple(funjson(a) for a in j[1:])


def fdepth(t):
    if isinstance(t, (int, str)):
        return 0
    return 1 + max(fdepth(a) for a in t[1:])


def fsize(t):
    if isinstance(t, (int, str)):
        return 1
    return 1 + sum(fsize(a) for a in t[1:])


# ============================================================== facts
def spine(t):
    """common prefix of all positions of x (= 0) in t"""
    xs = [p for p, s in positions(t) if s == 0]
    cp = xs[0]
    for q in xs[1:]:
        k = 0
        while k < min(len(cp), len(q)) and cp[k] == q[k]:
            k += 1
        cp = cp[:k]
    return cp


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


def identifications(nonx):
    """identity first, then the other partitions (fewest merges first); sigma maps each var to its block minimum"""
    parts = list(set_partitions(sorted(nonx)))
    parts.sort(key=lambda p: (-len(p), [sorted(b) for b in sorted(p)]))
    out = []
    for p in parts:
        sg = {}
        for b in p:
            r = min(b)
            for v in b:
                sg[v] = r
        out.append(sg)
    return out


def canon_ctx(phi):
    """key of a context up to renaming of its parameters (the hole stays the hole)"""
    m, k = {}, 0
    for v in var_list(phi):
        if v == HOLE:
            continue
        m[v] = 100 + k
        k += 1
    return str(rename5(phi, m))


def ctx_instance_of(gen, spec):
    """True iff spec = gen.rho for a renaming/identification rho of gen's parameters (hole fixed)"""
    s = fmatch(fo(gen, hole="HOLE"), fo(spec, hole="HOLE"), {})
    return s is not None


def compute_facts(law, level=2, max_cover=12, max_sigma=64):
    """finite-sound facts of the law (canonical terms5 law with lhs = x = 0).  Returns a list of fact dicts."""
    lhs, t = law
    assert lhs == 0 and 0 in variables(t), "law must be x = t with x in t"
    facts, keys = [], []
    # (F) cover facts.  level 0/1: sigma = identity, s = the spine subterms only.
    sigmas = [None] if level < 2 else identifications(sorted(variables(t) - {0}))[:max_sigma]
    cands = []
    for sg in sigmas:
        tt = t if sg is None else rename5(t, sg)
        xs = [p for p, s in positions(tt) if s == 0]
        if level < 2:
            sp = spine(tt)
            subs = [(sp[:k], at(tt, sp[:k])) for k in range(len(sp), 0, -1)]   # deepest first
        else:
            seen, subs = set(), []
            for p, s in sorted(positions(tt), key=lambda ps: -len(ps[0])):
                if p == () or isinstance(s, int) and s != 0 or s in seen:
                    continue
                if 0 not in variables(s):
                    continue
                seen.add(s)
                subs.append((p, s))
        for p, s in subs:
            if s == tt or s == 0:          # s = x gives Phi = the law's own map, the identity: vacuous
                continue
            occ = [q for q, u in positions(tt) if u == s]
            if not all(any(xp[:len(q)] == q for q in occ) for xp in xs):
                continue
            phi = replace_all(tt, s, HOLE)
            if 0 in variables(phi) or phi == HOLE:
                continue
            cands.append((phi, sg or {v: v for v in variables(t) if v != 0}, s))
    # most general first: drop contexts that are instances (or renamings) of an earlier one
    kept = []
    for phi, sg, s in cands:
        k = canon_ctx(phi)
        if k in keys:
            continue
        if any(ctx_instance_of(g[0], phi) for g in kept):
            continue
        keys.append(k)
        kept.append((phi, sg, s))
        if len(kept) >= max_cover:
            break
    for i, (phi, sg, s) in enumerate(kept):
        facts.append({"name": f"F{i + 1}", "kind": "cover", "phi": phi,
                      "params": sorted(variables(phi) - {HOLE}),
                      "holes": sum(1 for _, u in positions(phi) if u == HOLE),
                      "sigma": {str(v): w for v, w in sorted(sg.items())}, "s": s})
    # (T) step facts of one-hole facts
    if level >= 1:
        tkeys = []
        for f in list(facts):
            if f["holes"] != 1:
                continue
            hp = [q for q, u in positions(f["phi"]) if u == HOLE][0]
            if len(hp) < 2:
                continue
            q = hp[:-1]
            inner = at(f["phi"], q)             # one product: (hole, c) or (c, hole)
            outer = replace_at(f["phi"], q, HOLE)
            k = canon_ctx(inner)
            if k in tkeys:
                continue
            tkeys.append(k)
            facts.append({"name": f"T{len(tkeys)}", "kind": "step", "phi": inner,
                          "params": sorted(variables(inner) - {HOLE}), "holes": 1,
                          "parent": f["name"], "outer": outer})
    return facts


def check_fact(law, f, byname):
    """OWN CHECK that a fact is finite-sound for the law (syntactic conditions of the docstring)."""
    lhs, t = law
    phi = f["phi"]
    if 0 in variables(phi) or phi == HOLE or HOLE not in variables(phi):
        return False
    if sorted(variables(phi) - {HOLE}) != sorted(f["params"]):
        return False
    if f["kind"] == "cover":
        sg = {int(k): v for k, v in f["sigma"].items()}
        if sg.get(0, 0) != 0 or any(v == 0 for k, v in sg.items() if k != 0):
            return False
        tt = rename5(t, sg)
        s = f["s"]
        if 0 not in variables(s):
            return False
        return replace_all(phi, HOLE, s) == tt and replace_all(tt, s, HOLE) == phi
    if f["kind"] == "step":
        par = byname.get(f["parent"])
        if par is None or par["kind"] != "cover" or par["holes"] != 1 or not check_fact(law, par, byname):
            return False
        if not (isinstance(phi, tuple) and HOLE in (phi[0], phi[1])):
            return False
        outer = f["outer"]
        if sum(1 for _, u in positions(outer) if u == HOLE) != 1:
            return False
        return replace_all(outer, HOLE, phi) == par["phi"]
    return False


# ============================================================== axioms
def lemma_axiom(lem):
    vs = sorted(variables(lem["s"]) | variables(lem["t"]))
    return {"name": "lem:" + lem["name"], "kind": "lemma", "fact": None, "vars": vs, "lhs": fo(lem["s"]),
            "rhs": fo(lem["t"])}


def axioms_for(law, facts, rinv=True, lemmas=None):
    """FO schemas: list of dicts {name, vars, lhs, rhs, fact, kind}"""
    lhs, t = law
    n = len(variables(t) | {0})
    axs = [{"name": "law", "kind": "law", "fact": None, "vars": list(range(n)), "lhs": 0, "rhs": fo(t)}]
    for lem in lemmas or []:
        axs.append(lemma_axiom(lem))
    for f in facts:
        g = "g" + f["name"]
        ps = list(f["params"])
        axs.append({"name": "linv:" + f["name"], "kind": "linv", "fact": f["name"], "vars": ps + [U_HOLE],
                    "lhs": (g,) + tuple(ps) + (fo(f["phi"], hole=U_HOLE),), "rhs": U_HOLE})
        if rinv:
            axs.append({"name": "rinv:" + f["name"], "kind": "rinv", "fact": f["name"], "vars": ps + [U_TGT],
                        "lhs": fo(f["phi"], hole=(g,) + tuple(ps) + (U_TGT,)), "rhs": U_TGT})
    return axs


def instance_eq(ax, args):
    s = dict(zip(ax["vars"], args))
    return fsubst(ax["lhs"], s), fsubst(ax["rhs"], s)


# ============================================================== z3 search + extraction
class _Enc:
    def __init__(self, ctx, facts):
        self.ctx = ctx
        self.U = z3.DeclareSort("U", ctx)
        self.fn = {"m": z3.Function("m", self.U, self.U, self.U)}
        for f in facts:
            self.fn["g" + f["name"]] = z3.Function("g" + f["name"], *([self.U] * (len(f["params"]) + 2)))
        self.consts = {}

    def const(self, name):
        if name not in self.consts:
            self.consts[name] = z3.Const(name, self.U)
        return self.consts[name]

    def enc(self, t, env):
        if isinstance(t, int):
            return env[t]
        if isinstance(t, str):
            return self.const(t)
        return self.fn[t[0]](*[self.enc(a, env) for a in t[1:]])


def _decode(e, memo, fnames):
    k = e.get_id()
    if k in memo:
        return memo[k]
    if not z3.is_app(e):
        raise ValueError("non-application in an instance")
    name = e.decl().name()
    if e.num_args() == 0:
        if name in ("ca", "cb"):
            r = name
        elif re.fullmatch(r"elem!\d+", name):
            # z3's name for an arbitrary element of the sort.  Every axiom is universal, so replacing it by ca in
            # all instances keeps them instances and keeps the congruence-closure derivation valid (the own
            # checker re-verifies the substituted proof anyway).
            r = "ca"
        else:
            raise ValueError(f"unknown constant {name}")
    else:
        if name != "m" and name not in fnames:
            raise ValueError(f"unknown function {name}")
        r = (name,) + tuple(_decode(e.arg(i), memo, fnames) for i in range(e.num_args()))
    memo[k] = r
    return r


def _quant_insts(pr):
    """conclusions of the quant-inst steps of a z3 proof (iterative DAG walk)"""
    out, seen, stack = [], set(), [pr]
    while stack:
        p = stack.pop()
        if not z3.is_app(p):
            continue
        k = p.get_id()
        if k in seen:
            continue
        seen.add(k)
        if p.decl().name() == "quant-inst":
            out.append(p.arg(p.num_args() - 1))
            continue
        for i in range(p.num_args()):
            stack.append(p.arg(i))
    return out


def recognise(eq, axs):
    """(axiom name, args) such that the ground equation eq = (l, r) is an instance of the axiom (either orientation)"""
    l, r = eq
    for ax in axs:
        for a, b in ((l, r), (r, l)):
            s = fmatch(ax["lhs"], a, {})
            if s is None:
                continue
            s = fmatch(ax["rhs"], b, s)
            if s is None:
                continue
            if all(v in s for v in ax["vars"]):
                return ax["name"], [s[v] for v in ax["vars"]]
    return None


def z3_search(law, facts, axs, timeout_s=5.0, rlimit=0, seed=0, qi_eager=None, goal=None):
    """run z3 on the axioms + (goal[0] != goal[1]) (default: ca != cb; goal terms are ground FO terms over ca, cb).
    Returns dict(status, secs, rlimit_count, instances=[(axname, args)])"""
    ctx = z3.Context(proof=True)
    E = _Enc(ctx, facts)
    s = z3.Solver(ctx=ctx)
    s.set("mbqi", False)
    s.set("random_seed", int(seed))
    s.set("timeout", int(timeout_s * 1000))
    if rlimit:
        s.set("rlimit", int(rlimit))
    if qi_eager is not None:
        s.set("smt.qi.eager_threshold", float(qi_eager))
    for ax in axs:
        env = {v: z3.Const(f"q{v if v >= 0 else 'h'}_{i}", E.U) for i, v in enumerate(ax["vars"])}
        body = E.enc(ax["lhs"], env) == E.enc(ax["rhs"], env)
        s.add(z3.ForAll([env[v] for v in ax["vars"]], body))
    g0, g1 = goal or ("ca", "cb")
    s.add(E.enc(g0, {}) != E.enc(g1, {}))
    t0 = time.time()
    r = s.check()
    secs = time.time() - t0
    st = s.statistics()
    rl = None
    for k in st.keys():
        if k == "rlimit count":
            rl = st.get_key_value(k)
    res = {"status": str(r), "secs": round(secs, 3), "rlimit_count": rl}
    if r != z3.unsat:
        return res
    t1 = time.time()
    fnames = set(E.fn)
    memo, insts, bad, examples = {}, [], 0, []
    proof = s.proof()
    for c in _quant_insts(proof):
        ds = [c.arg(i) for i in range(c.num_args())] if z3.is_or(c) else [c]
        body = [d for d in ds if not z3.is_not(d)]
        why = None
        if len(body) != 1 or not z3.is_eq(body[0]):
            why = f"shape ({len(body)} positive disjuncts)"
        else:
            try:
                eq = (_decode(body[0].arg(0), memo, fnames), _decode(body[0].arg(1), memo, fnames))
                rec = recognise(eq, axs)
                if rec is None:
                    why = "no axiom matches"
            except ValueError as e:
                why = f"decode: {e}"
        if why:
            bad += 1
            if len(examples) < 3:
                examples.append(why + " :: " + str(c)[:300])
            continue
        insts.append(rec)
    res["unrecognised_examples"] = examples
    uniq, seen = [], set()
    for a, args in insts:
        k = (a, repr(args))
        if k not in seen:
            seen.add(k)
            uniq.append((a, args))
    res.update(extract_secs=round(time.time() - t1, 3), raw_instances=len(insts), unrecognised=bad,
               instances=uniq)
    return res


# ============================================================== own checker: ground congruence closure
class CC:
    """union-find congruence closure over hash-consed ground FO terms (written for this module; shares no code
    with z3 or Lean)."""

    def __init__(self):
        self.ids, self.nodes, self.par = {}, [], []

    def intern(self, t):
        if t in self.ids:
            return self.ids[t]
        if isinstance(t, str):
            node = ("#", t)
        elif isinstance(t, int):
            raise ValueError("variable in a ground term")
        else:
            node = (t[0],) + tuple(self.intern(a) for a in t[1:])
        i = len(self.nodes)
        self.ids[t] = i
        self.nodes.append(node)
        self.par.append(i)
        return i

    def find(self, i):
        while self.par[i] != i:
            self.par[i] = self.par[self.par[i]]
            i = self.par[i]
        return i

    def union(self, i, j):
        a, b = self.find(i), self.find(j)
        if a != b:
            self.par[max(a, b)] = min(a, b)
            return True
        return False

    def close(self):
        while True:
            sig, changed = {}, False
            for i, nd in enumerate(self.nodes):
                if nd[0] == "#":
                    continue
                key = (nd[0],) + tuple(self.find(a) for a in nd[1:])
                j = sig.get(key)
                if j is None:
                    sig[key] = i
                elif self.union(i, j):
                    changed = True
            if not changed:
                return


def cc_proves(eqs, goal=("ca", "cb")):
    cc = CC()
    for l, r in eqs:
        cc.union(cc.intern(l), cc.intern(r))
    ga, gb = cc.intern(goal[0]), cc.intern(goal[1])
    cc.close()
    return cc.find(ga) == cc.find(gb)


def check_proof(law, facts, insts, rinv=True, goal=("ca", "cb"), lemmas=None):
    """the trusted check: facts re-derived from the law, instances regenerated from (axiom, args), CC closes.
    lemmas: identities usable as axioms; their own proofs are checked by check_lemmas (in order)."""
    byname = {f["name"]: f for f in facts}
    for f in facts:
        if not check_fact(law, f, byname):
            return False, f"fact {f['name']} fails the own check"
    axs = {a["name"]: a for a in axioms_for(law, facts, rinv=rinv, lemmas=lemmas)}
    eqs = []
    for a, args in insts:
        if a not in axs:
            return False, f"unknown axiom {a}"
        if len(args) != len(axs[a]["vars"]):
            return False, f"arity of {a}"
        for g in args:
            try:
                CC().intern(g)
            except ValueError:
                return False, "non-ground argument"
        eqs.append(instance_eq(axs[a], args))
    if not cc_proves(eqs, goal):
        return False, "congruence closure does not merge the goal"
    return True, "ok"


def lemma_goal(lem):
    sub = {0: "ca", 1: "cb"}
    return fsubst(fo(lem["s"]), sub), fsubst(fo(lem["t"]), sub)


def check_lemmas(law, facts, lemmas, rinv=False):
    """each lemma's ground proof, in order, may use the facts and the EARLIER lemmas.  A ground proof of
    s(ca, cb) = t(ca, cb) in which ca, cb are constants that occur in no axiom proves the identity for all values."""
    for k, lem in enumerate(lemmas):
        if not (set(variables(lem["s"]) | variables(lem["t"])) <= {0, 1}):
            return False, f"lemma {lem['name']} has variables beyond two"
        insts = [(a, [funjson(x) if isinstance(x, list) else x for x in args]) for a, args in lem["instances"]]
        ok, why = check_proof(law, facts, insts, rinv=rinv, goal=lemma_goal(lem), lemmas=lemmas[:k])
        if not ok:
            return False, f"lemma {lem['name']}: {why}"
    return True, "ok"


def minimise(law, facts, insts, budget_s=20.0, goal=("ca", "cb"), lemmas=None, rinv=True):
    """z3 unsat core over the ground instances, then greedy deletion with the own checker."""
    axs = {a["name"]: a for a in axioms_for(law, facts, rinv=rinv, lemmas=lemmas)}
    eqs = [instance_eq(axs[a], args) for a, args in insts]
    ctx = z3.Context()
    E = _Enc(ctx, facts)
    s = z3.Solver(ctx=ctx)
    s.set("core.minimize", True)
    s.set("timeout", int(budget_s * 1000))
    tags = []
    for i, (l, r) in enumerate(eqs):
        b = z3.Bool(f"p{i}", ctx)
        tags.append(b)
        s.add(z3.Implies(b, E.enc(l, {}) == E.enc(r, {})))
    s.add(E.enc(goal[0], {}) != E.enc(goal[1], {}))
    core = list(range(len(insts)))
    if s.check(*tags) == z3.unsat:
        names = {str(c) for c in s.unsat_core()}
        core = [i for i in range(len(insts)) if f"p{i}" in names]
    keep = list(core)
    if not cc_proves([eqs[i] for i in keep], goal):
        keep = list(range(len(insts)))
    t0 = time.time()
    if len(keep) <= 400:
        i = 0
        while i < len(keep) and time.time() - t0 < budget_s:
            trial = keep[:i] + keep[i + 1:]
            if cc_proves([eqs[j] for j in trial], goal):
                keep = trial
            else:
                i += 1
    return [insts[i] for i in keep], len(core)


# ============================================================== orientation D -> L
def dual_map(law):
    """rho: L-var -> D-var with dual(law) = rename(mirror(law), rho)"""
    lhs, rhs = law
    order_ = var_list(mirror(rhs), var_list(mirror(lhs)))
    rho = {v: i for i, v in enumerate(order_)}
    d = dual(law)
    assert d == (rename5(mirror(lhs), rho), rename5(mirror(rhs), rho))
    return rho


def facts_to_L(law, dfacts):
    """the mirror images of the dual law's facts, as facts of the law (same names, same parameter order)"""
    rho = dual_map(law)
    inv = {d: l for l, d in rho.items()}
    inv[HOLE] = HOLE
    out = []
    for f in dfacts:
        g = {"name": f["name"], "kind": f["kind"], "phi": rename5(mirror(f["phi"]), inv),
             "params": [inv[p] for p in f["params"]], "holes": f["holes"]}
        if f["kind"] == "cover":
            sgd = {int(k): v for k, v in f["sigma"].items()}
            g["sigma"] = {str(v): inv[sgd[rho[v]]] for v in sorted(rho) if v != 0}
            g["s"] = rename5(mirror(f["s"]), inv)
        else:
            g["parent"] = f["parent"]
            g["outer"] = rename5(mirror(f["outer"]), inv)
        out.append(g)
    return out


def insts_to_L(law, dinsts):
    """mirror a ground proof of dual(law) into a ground proof of law (instance args in the same order)"""
    rho = dual_map(law)
    n = len(rho)
    out = []
    for a, args in dinsts:
        margs = [fmirror(x) for x in args]
        if a == "law":
            out.append((a, [margs[rho[v]] for v in range(n)]))
        else:
            out.append((a, margs))
    return out


# ============================================================== one law, the portfolio
# budget per attempt: z3's deterministic resource limit (about 200k units per second on this laptop under the
# swarm's load on 2026-11-20); the wall-clock timeout is only a safety cap.
DEFAULT_PORTFOLIO = [
    {"orient": "L", "level": 0, "rinv": False, "rlimit": 1000000, "timeout": 30.0},
    {"orient": "D", "level": 0, "rinv": False, "rlimit": 1000000, "timeout": 30.0},
    {"orient": "L", "level": 1, "rinv": True, "rlimit": 1000000, "timeout": 30.0},
    {"orient": "D", "level": 1, "rinv": True, "rlimit": 1000000, "timeout": 30.0},
    {"orient": "L", "level": 2, "rinv": True, "rlimit": 1000000, "timeout": 30.0},
    {"orient": "D", "level": 2, "rinv": True, "rlimit": 1000000, "timeout": 30.0},
]


# Frozen target portfolios (decided before the clock-stamped freeze in frozen_settings.json, from the development runs: every development proof so far came
# from a level-0 attempt (KNOWN_AUSTIN_10: 8 of 8, ALPS NO_FINITE_MODEL off-list: 1 of 1); a failing law costs about
# 22 CPU-s with the six-attempt portfolio and about 7 CPU-s with the two level-0 attempts).  The 11 ALPS-OPEN laws
# get the full portfolio; the 100-law H sample gets the two level-0 attempts, to fit the 25 CPU-minute target cap.
OPEN_PORTFOLIO = DEFAULT_PORTFOLIO
H_PORTFOLIO = DEFAULT_PORTFOLIO[:2]

# v2 (decided on 2026-11-20 from the development experiment runs8/swarm/A2/v2_seeds.jsonl and v2_variants.jsonl):
# z3's E-matching search is strongly seed-dependent (dev law Z004c0f1b: seed 0 fails at 1M rlimit in both
# orientations, seeds 1, 2, 3 succeed at 62k-185k).  With a fixed seed and rlimit, z3 is deterministic and a run with
# a smaller rlimit is a prefix of a run with a larger one, so seed 0 is skipped (every v1 target already had it).
# Portfolio: seeds 1..8 x {L, D} at level 0, then seeds 1..4 x {L, D} at level 1, 250k rlimit each (6M in all).
V2_PORTFOLIO = ([{"orient": o, "level": 0, "rinv": False, "rlimit": 250000, "timeout": 60.0, "seed": s}
                 for s in range(1, 9) for o in ("L", "D")]
                + [{"orient": o, "level": 1, "rinv": True, "rlimit": 250000, "timeout": 60.0, "seed": s}
                   for s in range(1, 5) for o in ("L", "D")])

# v3 (decided before the clock-stamped freeze in frozen_settings_v3.json, from runs8/swarm/A2/v2_lemmas.jsonl): the LEMMA LAYER proved KNOWN_AUSTIN_10 law 15535
# (unproved by every other configuration, up to 10M rlimit) and dev law Z004c0f1b, each in round 0 (2 of 4 dev
# laws tried).  One attempt: orientation L, level-0 facts, the 40 generic candidates at 150k rlimit each, then the
# main goal at 1M; at most 2 rounds.
V3_PORTFOLIO = [{"orient": "L", "level": 0, "rinv": False, "lemmas": True, "rlimit_lem": 150000, "rounds": 2,
                 "rlimit": 1000000, "timeout": 60.0, "seed": 0}]
PORTFOLIOS = {"v1": DEFAULT_PORTFOLIO, "v2": V2_PORTFOLIO, "v3": V3_PORTFOLIO}


# ============================================================== lemma layer (v3)
def _terms_upto(nvars, maxops):
    by = {0: list(range(nvars))}
    for k in range(1, maxops + 1):
        by[k] = [(l, r) for a in range(k) for l in by[a] for r in by[k - 1 - a]]
    return by


def lemma_candidates():
    """GENERIC candidate identities (law-independent, fixed before the v3 freeze; 40 in all):
    constant  s(x) = s(y)  for one-variable s with 1..2 products;  identity  s(x) = x  for 1..3 products;
    projection  s(x, y) = x | y  for two-variable s with 1..2 products using both variables;  x*y = y*x."""
    out = []
    t1 = _terms_upto(1, 3)
    for k in (1, 2):
        for s in t1[k]:
            out.append(("constant", s, rename5(s, {0: 1})))
    for k in (1, 2, 3):
        for s in t1[k]:
            out.append(("identity", s, 0))
    t2 = _terms_upto(2, 2)
    for k in (1, 2):
        for s in t2[k]:
            if variables(s) == {0, 1}:
                out.append(("proj", s, 0))
                out.append(("proj", s, 1))
    out.append(("commute", (0, 1), (1, 0)))
    return out


def prove_lemmas(law, cfg, minimise_s=10.0):
    """lemma layer: round by round, every candidate identity not yet proved is tried (goal s(ca,cb) != t(ca,cb)) with
    the facts and the lemmas proved so far; the proved ones (each with its own checked ground proof) become axioms;
    after each round the main goal ca != cb is tried.  Returns (lemmas_kept, main_insts, stats) or (None, None, stats)."""
    facts = compute_facts(law, level=cfg["level"])
    rinv = cfg["rinv"]
    lemmas, tried, stats = [], set(), {"lemma_calls": 0, "lemma_rlimit": 0, "rounds": 0, "main": []}
    for rd in range(cfg["rounds"]):
        stats["rounds"] = rd + 1
        new = 0
        for kind, s, t in lemma_candidates():
            key = (str(s), str(t))
            if key in tried:
                continue
            lem = {"name": f"lem{len(lemmas)}", "kind": kind, "s": s, "t": t}
            goal = lemma_goal(lem)
            axs = axioms_for(law, facts, rinv=rinv, lemmas=lemmas)
            r = z3_search(law, facts, axs, timeout_s=cfg["timeout"], rlimit=cfg["rlimit_lem"],
                          seed=cfg.get("seed", 0), goal=goal)
            stats["lemma_calls"] += 1
            stats["lemma_rlimit"] += r.get("rlimit_count") or 0
            if r["status"] != "unsat":
                continue
            ok, _ = check_proof(law, facts, r["instances"], rinv=rinv, goal=goal, lemmas=lemmas)
            if not ok:
                continue
            small, _ = minimise(law, facts, r["instances"], budget_s=minimise_s, goal=goal, lemmas=lemmas, rinv=rinv)
            if not check_proof(law, facts, small, rinv=rinv, goal=goal, lemmas=lemmas)[0]:
                continue
            lem["instances"] = small
            lemmas.append(lem)
            tried.add(key)
            new += 1
        axs = axioms_for(law, facts, rinv=rinv, lemmas=lemmas)
        r = z3_search(law, facts, axs, timeout_s=cfg["timeout"], rlimit=cfg["rlimit"], seed=cfg.get("seed", 0))
        stats["main"].append({"round": rd, "lemmas": len(lemmas), "status": r["status"],
                              "rlimit_count": r.get("rlimit_count")})
        if r["status"] == "unsat":
            ok, _ = check_proof(law, facts, r["instances"], rinv=rinv, lemmas=lemmas)
            if ok:
                small, _ = minimise(law, facts, r["instances"], budget_s=minimise_s, lemmas=lemmas, rinv=rinv)
                if check_proof(law, facts, small, rinv=rinv, lemmas=lemmas)[0]:
                    # keep only the lemmas the main proof needs, transitively
                    need, stack = set(), [a.split(":", 1)[1] for a, _ in small if a.startswith("lem:")]
                    byn = {l["name"]: l for l in lemmas}
                    while stack:
                        n_ = stack.pop()
                        if n_ in need:
                            continue
                        need.add(n_)
                        stack += [a.split(":", 1)[1] for a, _ in byn[n_]["instances"] if a.startswith("lem:")]
                    kept = [l for l in lemmas if l["name"] in need]
                    return facts, kept, small, stats
        if new == 0:
            break
    return facts, None, None, stats


def prove(law_text, portfolio=None, seed=0, rlimit=0, minimise_s=20.0, stop_first=True):
    """run the portfolio on one law.  Returns a JSON-able record with the ground proof (if any)."""
    law = parse_law(law_text)
    rec = {"law": law_text, "canon": show_law(law), "attempts": [], "proved": False}
    if law[0] != 0 or 0 not in variables(law[1]):
        rec["why"] = "shape (needs x = t with x in t)"
        return rec
    portfolio = portfolio or DEFAULT_PORTFOLIO
    t_all = time.time()
    for cfg in portfolio:
        if cfg.get("lemmas"):
            t0 = time.time()
            facts, kept, small, st = prove_lemmas(law, cfg)
            att = {"cfg": cfg, "facts": len(facts), "secs": round(time.time() - t0, 3), **st,
                   "status": "unsat" if small else "unknown"}
            rec["attempts"].append(att)
            if small is None:
                continue
            ok, why = check_lemmas(law, facts, kept, rinv=cfg["rinv"])
            ok2, why2 = check_proof(law, facts, small, rinv=cfg["rinv"], lemmas=kept)
            att["check"] = why if not ok else why2
            if not (ok and ok2):
                continue
            used = {a.split(":", 1)[1] for lem in kept for a, _ in lem["instances"] if a.split(":")[0] in ("linv", "rinv")}
            used |= {a.split(":", 1)[1] for a, _ in small if a.split(":")[0] in ("linv", "rinv")}
            byname = {f["name"]: f for f in facts}
            for f in list(used):
                if byname[f]["kind"] == "step":
                    used.add(byname[f]["parent"])
            rec.update(proved=True, cfg=cfg, facts=[_fact_json(f) for f in facts if f["name"] in used],
                       lemmas=[{"name": l["name"], "kind": l["kind"], "s": _t5json(l["s"]), "t": _t5json(l["t"]),
                                "instances": [[a, [fjson(x) for x in args]] for a, args in l["instances"]]}
                               for l in kept],
                       instances=[[a, [fjson(x) for x in args]] for a, args in small],
                       max_depth=max([fdepth(x) for _, args in small for x in args] + [0]),
                       total_size=sum(fsize(x) for _, args in small for x in args))
            if stop_first:
                break
            continue
        work = law if cfg["orient"] == "L" else dual(law)
        facts = compute_facts(work, level=cfg["level"])
        axs = axioms_for(work, facts, rinv=cfg["rinv"])
        att = {"cfg": cfg, "facts": len(facts)}
        try:
            r = z3_search(work, facts, axs, timeout_s=cfg["timeout"], rlimit=cfg.get("rlimit", rlimit),
                          seed=cfg.get("seed", seed))
        except z3.Z3Exception as e:
            att.update(status="z3 error", why=str(e)[:200])
            rec["attempts"].append(att)
            continue
        att.update({k: v for k, v in r.items() if k != "instances"})
        if r["status"] != "unsat":
            rec["attempts"].append(att)
            continue
        insts = r["instances"]
        lfacts = facts if cfg["orient"] == "L" else facts_to_L(law, facts)
        linsts = insts if cfg["orient"] == "L" else insts_to_L(law, insts)
        ok, why = check_proof(law, lfacts, linsts)
        att["check_raw"] = why
        if not ok:
            rec["attempts"].append(att)
            continue
        t0 = time.time()
        small, ncore = minimise(law, lfacts, linsts, budget_s=minimise_s)
        ok2, why2 = check_proof(law, lfacts, small)
        att.update(core=ncore, minimal=len(small), minimise_secs=round(time.time() - t0, 3), check=why2)
        rec["attempts"].append(att)
        if not ok2:
            continue
        used = {a.split(":", 1)[1] for a, _ in small if a != "law"}
        byname = {f["name"]: f for f in lfacts}
        for f in list(used):
            if byname[f]["kind"] == "step":
                used.add(byname[f]["parent"])
        rec.update(proved=True, cfg=cfg, facts=[_fact_json(f) for f in lfacts if f["name"] in used],
                   instances=[[a, [fjson(x) for x in args]] for a, args in small],
                   max_depth=max([fdepth(x) for _, args in small for x in args] + [0]),
                   total_size=sum(fsize(x) for _, args in small for x in args))
        if stop_first:
            break
    rec["secs"] = round(time.time() - t_all, 3)
    return rec


def _fact_json(f):
    g = dict(f)
    for k in ("phi", "s", "outer"):
        if k in g:
            g[k] = _t5json(g[k])
    return g


def _t5json(t):
    return t if isinstance(t, int) else [_t5json(t[0]), _t5json(t[1])]


def _t5unjson(j):
    return j if isinstance(j, int) else (_t5unjson(j[0]), _t5unjson(j[1]))


def facts_from_json(fs):
    out = []
    for f in fs:
        g = dict(f)
        for k in ("phi", "s", "outer"):
            if k in g:
                g[k] = _t5unjson(g[k])
        out.append(g)
    return out


def lemmas_from_json(ls):
    return [{"name": l["name"], "kind": l.get("kind"), "s": _t5unjson(l["s"]), "t": _t5unjson(l["t"]),
             "instances": [(a, [funjson(x) for x in args]) for a, args in l["instances"]]} for l in ls or []]


def recheck(rec):
    """re-run the own checker on a stored record (facts, lemmas and instances from the JSON)."""
    law = parse_law(rec["law"])
    facts = facts_from_json(rec["facts"])
    lemmas = lemmas_from_json(rec.get("lemmas"))
    ok, why = check_lemmas(law, facts, lemmas, rinv=True)
    if not ok:
        return ok, why
    insts = [(a, [funjson(x) for x in args]) for a, args in rec["instances"]]
    return check_proof(law, facts, insts, lemmas=lemmas)


# ============================================================== Lean emission
def vname(v):
    return NAMES[v] if v < len(NAMES) else f"v{v}"


def lean5(t, val, hole=None):
    """terms5 term -> Lean text; variables through val(v), the hole as `hole`"""
    if isinstance(t, int):
        return hole if t == HOLE else val(t)
    return f"({lean5(t[0], val, hole)} * {lean5(t[1], val, hole)})"


def leanfo(t):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        raise ValueError("variable in a ground term")
    if t[0] == "m":
        return f"({leanfo(t[1])} * {leanfo(t[2])})"
    return "(" + " ".join([t[0]] + [leanfo(a) for a in t[1:]]) + ")"


def _strip(s):
    return s[1:-1] if s.startswith("(") and s.endswith(")") else s


def _binders(params):
    return " ".join(vname(p) for p in params)


def _forall(params, body):
    return f"∀ {_binders(params)} : M, {body}" if params else body


def _fun(params, body):
    return f"fun {_binders(params)} => {body}" if params else body


def _app(head, params, extra=""):
    parts = [head] + [vname(p) for p in params] + ([extra] if extra else [])
    return " ".join(parts)


class ExplicitCC:
    """Proof-producing congruence closure for the Lean step (no grind).  Every distinct ground term is named (an
    opaque constant introduced by `obtain ... : exists c, c = f args := <_, rfl>`); instance equations are turned into
    equations between names; a union-find with a proof forest (Nieuwenhuis-Oliveras) records why classes merged;
    `explain` writes `have` steps built from Eq.trans / Eq.symm / congr / congrArg only, so the kernel checks a
    linear-size term and nothing is searched in Lean."""

    def __init__(self, prefix, indent):
        self.prefix, self.ind = prefix, indent
        self.name, self.defs, self.order = {}, {}, []
        self.lines, self.memo, self.nh = [], {}, 0
        self.uf, self.pf = {}, {}            # union-find parent; proof forest: node -> (parent, proof of node = parent)

    # ---- naming
    def nm(self, t):
        if isinstance(t, str):
            self._node(t)
            return t
        if t in self.name:
            return self.name[t]
        kids = [self.nm(a) for a in t[1:]]
        n = f"{self.prefix}{len(self.order)}"
        self.name[t] = n
        self.defs[n] = (t[0], kids)
        self.order.append(n)
        self._node(n)
        rhs = f"{kids[0]} * {kids[1]}" if t[0] == "m" else " ".join([t[0]] + kids)
        self.lines.append(f"{self.ind}obtain ⟨{n}, {n}d⟩ : ∃ c : M, c = {rhs} := ⟨_, rfl⟩")
        return n

    def _node(self, n):
        if n not in self.uf:
            self.uf[n] = n
            self.pf[n] = None

    @staticmethod
    def congr_text(sym, proofs):
        if sym == "m":
            return f"(congr (congrArg (@HMul.hMul M M M _) ({proofs[0]})) ({proofs[1]}))"
        s = f"(congrArg {sym} ({proofs[0]}))"
        for p in proofs[1:]:
            s = f"(congr {s} ({p}))"
        return s

    def expr_proof(self, schema, sub, ground):
        """proof text of  schema[sub-names] = name(ground), or None when the two are syntactically equal"""
        if isinstance(schema, int):
            return None
        if isinstance(schema, str):
            return None
        kids = [self.expr_proof(c, sub, g) for c, g in zip(schema[1:], ground[1:])]
        n = self.name[ground]
        if all(k is None for k in kids):
            return f"{n}d.symm"
        ps = [k if k is not None else f"(Eq.refl {self.nm(g)})" for k, g in zip(kids, ground[1:])]
        return f"({self.congr_text(schema[0], ps)}).trans {n}d.symm"

    # ---- union-find with proof forest
    def find(self, a):
        while self.uf[a] != a:
            self.uf[a] = self.uf[self.uf[a]]
            a = self.uf[a]
        return a

    def _reroot(self, a):
        prev, prf = None, None
        cur = a
        while cur is not None:
            nxt = self.pf[cur]
            self.pf[cur] = (prev, prf) if prev is not None else None
            if nxt is None:
                break
            par, p = nxt                 # p : cur = par
            rev = ("cong", p[2], p[1]) if isinstance(p, tuple) else f"({p}).symm"
            prev, prf, cur = cur, rev, par    # new edge par -> cur with proof par = cur
        return a

    def merge(self, a, b, proof):
        """proof : a = b"""
        if self.find(a) == self.find(b):
            return False
        self._reroot(a)
        self.pf[a] = (b, proof)
        ra, rb = self.find(a), self.find(b)
        self.uf[ra] = rb
        return True

    def close(self, eqs):
        """eqs: [(a, b, proof of a = b)] between names"""
        for a, b, p in eqs:
            self.merge(a, b, p)
        while True:
            sig, changed = {}, False
            for n in self.order:
                f, kids = self.defs[n]
                key = (f,) + tuple(self.find(k) for k in kids)
                m = sig.get(key)
                if m is None:
                    sig[key] = n
                elif self.find(m) != self.find(n):
                    self.merge(n, m, ("cong", n, m))
                    changed = True
            if not changed:
                return

    def _edge_text(self, p):
        if isinstance(p, tuple) and p and p[0] == "cong":
            _, n, m = p
            fn, kn = self.defs[n]
            _, km = self.defs[m]
            ps = [self.explain(x, y) for x, y in zip(kn, km)]
            ps = [q if q is not None else f"(Eq.refl {x})" for q, x in zip(ps, kn)]
            return f"{n}d.trans (({self.congr_text(fn, ps)}).trans {m}d.symm)"
        return p

    def _path(self, a):
        out = [a]
        while self.pf[out[-1]] is not None:
            out.append(self.pf[out[-1]][0])
        return out

    def explain(self, a, b):
        """name of a `have` proving a = b (emitted on demand), or None if a and b are the same name"""
        if a == b:
            return None
        if (a, b) in self.memo:
            return self.memo[(a, b)]
        pa, pb = self._path(a), self._path(b)
        sb = set(pb)
        c = next(x for x in pa if x in sb)
        steps = []                       # proofs of consecutive equalities from a to b
        x = a
        while x != c:
            par, p = self.pf[x]
            steps.append(self._edge_text_cached(x, par, p))
            x = par
        back = []
        y = b
        while y != c:
            par, p = self.pf[y]
            back.append(f"({self._edge_text_cached(y, par, p)}).symm")
            y = par
        steps += list(reversed(back))
        prf = steps[0]
        for s in steps[1:]:
            prf = f"({prf}).trans ({s})"
        self.nh += 1
        h = f"{self.prefix}x{self.nh}"
        self.lines.append(f"{self.ind}have {h} : {a} = {b} := {prf}")
        self.memo[(a, b)] = h
        return h

    def _edge_text_cached(self, x, par, p):
        key = ("edge", x, par, str(p))
        if key in self.memo:
            return self.memo[key]
        t = self._edge_text(p)
        if isinstance(p, tuple):               # name congruence steps (they can be long)
            self.nh += 1
            h = f"{self.prefix}x{self.nh}"
            self.lines.append(f"{self.ind}have {h} : {x} = {par} := {t}")
            t = h
        self.memo[key] = t
        return t


def explicit_block(axs, inst_list, head_of, prefix, indent, goal_terms, goal_exprs=None):
    """Lean lines closing the goal from the instances without grind.  goal_terms: (s, t) ground FO terms; the goal
    as Lean sees it is s, t written over the constants (goal_exprs gives the schemas, for lemma goals)."""
    E = ExplicitCC(prefix, indent)
    eqs = []
    ins_lines = []
    for j, (a, args) in enumerate(inst_list):
        ax = axs[a]
        sub = dict(zip(ax["vars"], args))
        l, r = fsubst(ax["lhs"], sub), fsubst(ax["rhs"], sub)
        argn = [E.nm(x) for x in args]
        ln_, rn_ = E.nm(l), E.nm(r)
        subn = dict(zip(ax["vars"], argn))
        pl = E.expr_proof(ax["lhs"], subn, l)
        pr = E.expr_proof(ax["rhs"], subn, r)
        base = f"({head_of(a)} {' '.join(argn)})"
        prf = base if pr is None else f"{base}.trans ({pr})"
        if pl is not None:
            prf = f"({pl}).symm.trans ({prf})"
        h = f"{prefix}e{j + 1}"
        ins_lines.append(f"{indent}have {h} : {ln_} = {rn_} := {prf}")
        eqs.append((ln_, rn_, h))
    gs, gt = goal_terms
    gsn, gtn = E.nm(gs), E.nm(gt)
    head = list(E.lines)
    E.lines = []
    E.close(eqs)
    x = E.explain(gsn, gtn)
    body = E.lines
    tail = []
    core = x if x is not None else "rfl"
    if goal_exprs is not None:
        ps = E.expr_proof(fo(goal_exprs[0]), {0: "ca", 1: "cb"}, gs) if not isinstance(goal_exprs[0], int) else None
        pt = E.expr_proof(fo(goal_exprs[1]), {0: "ca", 1: "cb"}, gt) if not isinstance(goal_exprs[1], int) else None
        prf = core
        if ps is not None:
            prf = f"({ps}).trans ({prf})"
        if pt is not None:
            prf = f"({prf}).trans ({pt}).symm"
        tail.append(f"{indent}exact {prf}")
    else:
        tail.append(f"{indent}exact {core}")
    return head + ins_lines + body + tail


def lean_file(law_text, rec, ns=None, mode="explicit"):
    """Lean 4 + Mathlib text proving that every finite model of the law is trivial, from a proved record."""
    law = parse_law(law_text)
    lhs, t = law
    n = len(variables(t) | {0})
    facts = facts_from_json(rec["facts"])
    byname = {f["name"]: f for f in facts}
    insts = [(a, [funjson(x) for x in args]) for a, args in rec["instances"]]
    law_lean = _strip(lean5(t, vname))
    allv = " ".join(vname(v) for v in range(n))
    L = []
    if ns:
        L.append(f"namespace {ns}\n")
    L.append(f"/-- Every finite model of the law  {law_text}  is trivial.\n"
             f"Generated by p8/fincollapse_smt.py (swarm role A2, z3-guided ground proof, {len(insts)} ground instances).\n"
             f"Checked by the Lean kernel; the generator is untrusted. -/")
    L.append("theorem no_nontrivial_finite (M : Type) [Mul M] [Finite M]")
    L.append(f"    (h : ∀ {allv} : M, x = {law_lean}) : ∀ a b : M, a = b := by")
    L.append("  intro ca cb")
    L.append("  have hne : Nonempty M := ⟨ca⟩")
    lemmas = lemmas_from_json(rec.get("lemmas"))
    used = []
    for a, _ in [x for lem in lemmas for x in lem["instances"]] + insts:
        if a.split(":")[0] in ("linv", "rinv"):
            f = a.split(":", 1)[1]
            if f not in used:
                used.append(f)
    order = []
    for f in used:
        if byname[f]["kind"] == "step" and byname[f]["parent"] not in order:
            order.append(byname[f]["parent"])
        if f not in order:
            order.append(f)
    clear = ["h"]
    for name in order:
        f = byname[name]
        ps = f["params"]
        phi = _strip(lean5(f["phi"], vname, "hole"))
        if f["kind"] == "cover":
            sg = {int(k): v for k, v in f["sigma"].items()}
            sg[0] = 0
            pset = set(ps)

            def val(v, pset=pset):
                return vname(v) if v in pset else "tgt"
            wit = _strip(lean5(f["s"], val))
            hargs = " ".join(val(sg[v]) if v in sg else "tgt" for v in range(n))
            # the witness must not contain the hole
            L.append(f"  have S_{name} : {_forall(ps, f'Function.Surjective (fun hole : M => {phi})')} := by")
            L.append(f"    intro {_binders(ps) + ' ' if ps else ''}tgt")
            L.append(f"    exact ⟨{wit}, (h {hargs}).symm⟩")
            L.append(f"  have {name} : {_forall(ps, f'Function.Injective (fun hole : M => {phi})')} :=")
            L.append(f"    {_fun(ps, 'Finite.injective_iff_surjective.mpr (' + _app('S_' + name, ps) + ')')}")
            clear += [f"S_{name}", name]
        else:
            par = byname[f["parent"]]
            mine = set(ps)

            def pv(v, mine=mine):
                return vname(v) if v in mine else "lhsArg"
            pargs = " ".join(pv(v) for v in par["params"])
            outer = _strip(lean5(f["outer"], pv, "hole"))
            L.append(f"  have {name} : {_forall(ps, f'Function.Injective (fun hole : M => {phi})')} := by")
            L.append(f"    intro {_binders(ps) + ' ' if ps else ''}lhsArg rhsArg heq")
            L.append(f"    exact {f['parent']} {pargs} (congrArg (fun hole : M => {outer}) heq)")
            L.append(f"  have S_{name} : {_forall(ps, f'Function.Surjective (fun hole : M => {phi})')} :=")
            L.append(f"    {_fun(ps, 'Finite.injective_iff_surjective.mp (' + _app(name, ps) + ')')}")
            clear += [name, f"S_{name}"]
    for name in used:
        f = byname[name]
        ps = f["params"]
        g = "g" + name
        phi = _strip(lean5(f["phi"], vname, "hole"))
        phig = _strip(lean5(f["phi"], vname, "(" + _app("g", ps, "tgt") + ")"))
        gty = " → ".join(["M"] * (len(ps) + 2))
        L.append(f"  obtain ⟨{g}, {g}l, {g}r⟩ : ∃ g : {gty},")
        L.append(f"      (∀ {_binders(ps)} hole : M, {_app('g', ps, '(' + phi + ')')} = hole) ∧"
                 f" (∀ {_binders(ps)} tgt : M, {phig} = tgt) :=")
        L.append(f"    ⟨fun {_binders(ps)} tgt => Function.invFun (fun hole : M => {phi}) tgt,")
        L.append(f"     fun {_binders(ps)} hole => Function.leftInverse_invFun ({_app(name, ps)}) hole,")
        L.append(f"     fun {_binders(ps)} tgt => Function.rightInverse_invFun ({_app('S_' + name, ps)}) tgt⟩")
        clear += [f"{g}l", f"{g}r"]

    def head_of(a):
        if a == "law":
            return "h"
        if a.startswith("lem:"):
            return a.split(":", 1)[1]
        return "g" + a.split(":", 1)[1] + ("l" if a.startswith("linv") else "r")

    def flat_block(inst_list, prefix, indent, iname):
        """FLATTENED ground part: every distinct compound ground term gets a name k with a defining equation
        (obtain from an existential, so k is opaque), children first; the instances are stated over the names.
        The text stays linear in the number of distinct subterms (a 131k-node proof tree of run v1 shrinks to a
        few hundred definitions), and grind only does congruence closure over small equations."""
        name_of, out = {}, []

        def visit(t):
            if isinstance(t, str):
                return t
            if t in name_of:
                return name_of[t]
            args = [visit(a) for a in t[1:]]
            rhs = f"{args[0]} * {args[1]}" if t[0] == "m" else " ".join([t[0]] + args)
            nm = f"{prefix}{len(name_of)}"
            name_of[t] = nm
            out.append(f"{indent}obtain ⟨{nm}, {nm}d⟩ : ∃ c : M, c = {rhs} := ⟨_, rfl⟩")
            return nm
        lines = []
        for j, (a, args) in enumerate(inst_list):
            lines.append(f"{indent}have {iname}{j + 1} := {head_of(a)} " + " ".join(visit(x) for x in args))
        return out + lines
    axd = {a["name"]: a for a in axioms_for(law, facts, rinv=True, lemmas=lemmas)}
    for lem in lemmas:
        vs = sorted(variables(lem["s"]) | variables(lem["t"]))
        stmt = f"{_strip(lean5(lem['s'], vname))} = {_strip(lean5(lem['t'], vname))}"
        L.append(f"  have {lem['name']} : {_forall(vs, stmt)} := by")
        L.append("    intro " + " ".join(["ca", "cb"][:len(vs)]))
        if mode == "explicit":
            L += explicit_block(axd, lem["instances"], head_of, f"{lem['name']}k", "    ", lemma_goal(lem),
                                goal_exprs=(lem["s"], lem["t"]))
        else:
            L += flat_block(lem["instances"], f"{lem['name']}k", "    ", "j")
            L.append("    clear " + " ".join(clear))
            L.append("    grind")
        clear.append(lem["name"])
    if mode == "explicit":
        L += explicit_block(axd, insts, head_of, "k", "  ", ("ca", "cb"))
    else:
        L += flat_block(insts, "k", "  ", "i")
        L.append("  clear " + " ".join(clear))
        L.append("  grind")
    if ns:
        L.append(f"\nend {ns}")
    return "\n".join(L) + "\n"


HEADER = "import Mathlib.Data.Fintype.Card\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 20000\n\n"


def single_file(law_text, rec):
    return HEADER + lean_file(law_text, rec) + "\n#print axioms no_nontrivial_finite\n"


def bundle_file(items):
    """items: [(namespace, law_text, rec)]"""
    body = HEADER + "\n".join(lean_file(lt, r, ns=ns) for ns, lt, r in items)
    body += "\n" + "\n".join(f"#print axioms {ns}.no_nontrivial_finite" for ns, _, _ in items) + "\n"
    return body


_AX = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NOAX = re.compile(r"'([^']+)' does not depend on any axioms")


def lean_compile(path, timeout=900):
    """lean.exe on the file with MDProofs' LEAN_PATH; wall seconds and the child's CPU seconds (psutil polling)."""
    import psutil
    import tempfile
    env = dict(os.environ)
    env["LEAN_PATH"] = LEAN_PATH
    t0 = time.time()
    with tempfile.TemporaryFile() as fo_, tempfile.TemporaryFile() as fe_:
        p = subprocess.Popen([LEAN_EXE, str(path)], stdout=fo_, stderr=fe_, env=env, cwd=_MD)
        cpu, timed_out = 0.0, False
        try:
            pp = psutil.Process(p.pid)
        except psutil.Error:
            pp = None
        while p.poll() is None:
            if pp is not None:
                try:
                    ct = pp.cpu_times()
                    cpu = ct.user + ct.system
                except psutil.Error:
                    pass
            if time.time() - t0 > timeout:
                p.kill()
                p.wait()
                timed_out = True
                break
            time.sleep(0.2)
        fo_.seek(0)
        fe_.seek(0)
        out = fo_.read().decode("utf-8", "replace") + fe_.read().decode("utf-8", "replace")
    if timed_out:
        return {"exit": None, "seconds": round(time.time() - t0, 2), "cpu": round(cpu, 2), "timeout": True,
                "output": out, "axioms": {}}
    ax = {m.group(1): sorted(a.strip() for a in m.group(2).split(",") if a.strip()) for m in _AX.finditer(out)}
    for m in _NOAX.finditer(out):
        ax[m.group(1)] = []
    return {"exit": p.returncode, "seconds": round(time.time() - t0, 2), "cpu": round(cpu, 2), "timeout": False,
            "output": out, "axioms": ax}


def verdicts(res, names):
    """per theorem: ok iff no error anywhere for it, no sorry, axioms printed and within the allowlist"""
    out = res["output"]
    errs = [ln for ln in out.splitlines() if ": error" in ln or "error:" in ln]
    v = {}
    for nm in names:
        ax = res["axioms"].get(nm)
        why = None
        if res.get("timeout"):
            why = "timeout"
        elif ax is None:
            why = "no axiom footprint (declaration failed?)"
        elif "sorryAx" in ax:
            why = "sorry"
        elif set(ax) - ALLOWED_AXIOMS:
            why = "axioms outside the allowlist"
        v[nm] = {"ok": why is None, "why": why or "ok", "axioms": ax}
    return v, errs


def certify_bundle(items, path, timeout=1800):
    """items: [(id, law_text, rec)].  One Lean file, one namespace A2_<id> per law (the import is paid once: a single
    certificate costs 16-24 CPU-s, mostly the import, measured on 2026-11-20).  A theorem is accepted iff no
    error line falls in its namespace, its '#print axioms' line is present and lists only allowed axioms.  If any
    theorem fails, the bundle is rewritten without the failures and compiled again, so that every accepted theorem
    comes from a bundle that compiles without any error.  Returns {id: result}."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    pending = list(items)
    results = {}
    for _round in range(3):
        if not pending:
            break
        blocks, spans, line = [], {}, HEADER.count("\n") + 1
        for i, lt, rec in pending:
            b = lean_file(lt, rec, ns=f"A2_{i}") + "\n"
            spans[i] = (line, line + b.count("\n"))
            line += b.count("\n")
            blocks.append(b)
        src = HEADER + "".join(blocks) + "\n".join(f"#print axioms A2_{i}.no_nontrivial_finite"
                                                   for i, _, _ in pending) + "\n"
        path.write_text(src, encoding="utf-8", newline="\n")
        res = lean_compile(path, timeout)
        sha = sha256_text(src)
        errs = []
        for ln in res["output"].splitlines():
            m = re.match(r".*?:(\d+):(\d+): error", ln)
            if m:
                errs.append(int(m.group(1)))
        failed = []
        for i, lt, rec in pending:
            a, b = spans[i]
            ax = res["axioms"].get(f"A2_{i}.no_nontrivial_finite")
            mine = [e for e in errs if a <= e < b]
            why = None
            if res.get("timeout"):
                why = "timeout"
            elif mine:
                why = f"error at line {mine[0]}"
            elif ax is None:
                why = "no axiom footprint"
            elif "sorryAx" in ax or set(ax) - ALLOWED_AXIOMS:
                why = "axioms outside the allowlist"
            if why:
                failed.append(i)
            results[i] = {"lean_ok": why is None, "why": why or "ok", "axioms": ax, "bundle": str(path.relative_to(LAB)),
                          "bundle_sha256": sha, "bundle_round": _round, "lean_secs": res["seconds"],
                          "lean_cpu": res.get("cpu"), "bundle_size": len(pending),
                          "block_sha256": sha256_text(blocks[[p[0] for p in pending].index(i)]),
                          "errors": [l for l in res["output"].splitlines() if ": error" in l][:3] if why else []}
        clean = not failed and res["exit"] == 0 and not errs
        if clean:
            break
        if not failed:          # errors outside every namespace (header?): nothing is accepted
            for i, _, _ in pending:
                results[i].update(lean_ok=False, why="bundle error outside the theorems")
            break
        keep = [p for p in pending if p[0] not in failed]
        for i in [p[0] for p in keep]:
            results[i]["lean_ok"] = False       # re-decided in the next round on a clean bundle
            results[i]["why"] = "pending recompile without the failures"
        pending = keep
        path = path.with_name(path.stem + f"_r{_round + 1}" + path.suffix)
    return results


def certify_single(law_text, rec, path, timeout=900):
    src = single_file(law_text, rec)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src, encoding="utf-8", newline="\n")
    res = lean_compile(path, timeout)
    v, errs = verdicts(res, ["no_nontrivial_finite"])
    ok = v["no_nontrivial_finite"]["ok"] and res["exit"] == 0 and not errs and "sorry" not in res["output"]
    return {"file": str(path.relative_to(LAB)), "sha256": sha256_text(src), "bytes": len(src.encode("utf-8")),
            "lean_ok": ok, "lean_secs": res["seconds"], "lean_cpu": res.get("cpu"),
            "axioms": v["no_nontrivial_finite"]["axioms"],
            "why": v["no_nontrivial_finite"]["why"] if not ok else "ok",
            "errors": errs[:5], "output_head": res["output"][:600] if not ok else ""}


# ============================================================== data sets (non-target development material)
def _held_out(law_text):
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def alps_rows():
    d = json.loads((LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))
    return d["rows"]


def target_class_keys():
    """class keys that are never development material here: the firewall (open list H/E entries, listed order-five
    laws, ladder units), every ALPS-OPEN class (O entries), every hard-tier class, every ALPS AUSTIN_PROVEN law."""
    from p8 import common as K
    bad = set(K.firewall_keys())
    for f in ("runs8/sets/open_all.json", "runs8/sets/hard_all.json"):
        laws = json.loads((LAB / f).read_text(encoding="utf-8"))["laws"]
        for v in (laws.values() if isinstance(laws, dict) else laws):
            lt = v if isinstance(v, str) else v.get("law")
            bad.add(str(class_key(parse_law(lt))))
    for r in alps_rows():
        if r["status"] in ("AUSTIN_PROVEN", "OPEN"):
            bad.add(str(class_key(parse_law(r["law"]))))
    return bad


def dev_set(name, n=None):
    """[(id, law_text)] of a development set; every law is checked against target_class_keys()."""
    from p8 import common as K
    from protected.phase5 import record5
    bad = target_class_keys()
    if name == "austin10":
        items = [(f"A{k}", s) for k, s in record5.KNOWN_AUSTIN_10.items()]
    elif name in ("trivial", "hfm", "nfm"):
        want = {"trivial": "TRIVIAL", "hfm": "HAS_FINITE_MODEL", "nfm": "NO_FINITE_MODEL"}[name]
        rows = [r for r in alps_rows() if r["status"] == want]
        seen, items = set(), []
        for r in rows:
            lt = r["law"].replace("\u25c7", "*")
            k = str(class_key(parse_law(lt)))
            if k in bad or k in seen:
                continue
            seen.add(k)
            items.append(({"trivial": "T", "hfm": "N", "nfm": "Z"}[name] + hashlib.sha256(k.encode()).hexdigest()[:8],
                          lt))
        items.sort(key=lambda it: it[0])
    elif name == "devlaws":
        items = []
        for pool, lt in K.dev_laws():
            items.append(("V" + hashlib.sha256(str(class_key(parse_law(lt))).encode()).hexdigest()[:8], lt))
        items.sort(key=lambda it: it[0])
    else:
        raise ValueError(name)
    out = []
    for i, lt in items:
        k = str(class_key(parse_law(lt)))
        if name != "austin10" and k in bad:
            continue
        law = parse_law(lt)
        if law[0] != 0 or 0 not in variables(law[1]):
            continue
        out.append((i, lt))
    return out[:n] if n else out


# ============================================================== drivers
def _done_ids(path):
    if not path.exists():
        return set()
    return {json.loads(ln)["id"] for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()}


def _power_ok():
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-Command",
                            "(Get-CimInstance -Namespace root\\wmi -ClassName BatteryStatus).PowerOnline"],
                           capture_output=True, text=True, timeout=60)
        return "True" in r.stdout
    except Exception:
        return False


def run_set(items, out_path, portfolio, seed=0, lean=False, cpu_cap=None, tag=""):
    out_path.parent.mkdir(parents=True, exist_ok=True)
    done = _done_ids(out_path)
    spent = 0.0
    if out_path.exists():
        for ln in out_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                spent += json.loads(ln).get("cpu_secs", 0.0)
    for i, lt in items:
        if i in done:
            continue
        if cpu_cap is not None and spent >= cpu_cap:
            print(now(), f"CPU cap reached ({spent:.0f} s >= {cpu_cap} s); stop (resumable)", flush=True)
            return
        c0 = time.process_time()
        rec = prove(lt, portfolio=portfolio, seed=seed)
        rec["cpu_secs"] = round(time.process_time() - c0, 3)
        rec.update(id=i, set=tag, when=now(), held_out=_held_out(lt))
        if lean and rec["proved"]:
            rec["lean"] = certify_single(lt, rec, PROOFS / tag / f"{i}.lean")
            rec["cpu_secs"] += rec["lean"].get("lean_cpu") or rec["lean"]["lean_secs"]
        spent += rec["cpu_secs"]
        with out_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec) + "\n")
        att = rec["attempts"][-1] if rec["attempts"] else {}
        print(now(), i, "PROVED" if rec["proved"] else "-", lt, f"{rec['secs']}s",
              (f"inst={len(rec['instances'])} cfg={rec['cfg']['orient']}{rec['cfg']['level']}" if rec["proved"] else ""),
              (f"lean={rec['lean']['lean_ok']} {rec['lean']['lean_secs']}s" if rec.get("lean") else ""), flush=True)


# ============================================================== frozen target run (pre-registration)
FROZEN = OUT / "frozen_settings.json"


def frozen_path(version):
    return FROZEN if version == "v1" else OUT / f"frozen_settings_{version}.json"


def targets_path(version, part):
    return OUT / (f"targets_{part}.jsonl" if version == "v1" else f"targets_{version}_{part}.jsonl")


def _jsonl(path):
    p = LAB / path
    return [json.loads(ln) for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]


def target_lists():
    """the frozen target lists, computed from the stored candidate files by fixed rules (no law is inspected):
    open    = accepted rows of runs8/clause/open_probe.jsonl, plus the O1593 row of runs8/clause/r10_s0_vet.jsonl;
    hsample = the H entries accepted in runs8/sweep/clause.jsonl or runs8/sweep/budget_probe.jsonl, ordered by
              sha256('A2-hsample|' + id), first 100."""
    op = {}
    for r in _jsonl("runs8/clause/open_probe.jsonl"):          # ids look like 'open_all:O0798'
        if r.get("accepted") is True:
            op[r["id"].split(":")[-1]] = r["law"]
    for r in _jsonl("runs8/clause/r10_s0_vet.jsonl"):
        if r["id"].split(":")[-1] == "O1593":
            op["O1593"] = r["law"]
    hs = {}
    for f in ("runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl"):
        for r in _jsonl(f):
            i = r["id"].split(":")[-1]
            if r.get("accepted") is True and i.startswith("H"):
                hs.setdefault(i, r["law"])
    order = sorted(hs, key=lambda i: hashlib.sha256(("A2-hsample|" + i).encode()).hexdigest())
    return ({"open": sorted(op.items()), "hsample": [(i, hs[i]) for i in order[:100]]},
            {"open_candidates": len(op), "h_candidates": len(hs)})


def freeze(portfolios, version="v1", only=None):
    """portfolios: {part: portfolio}.  Writes the settings, the target lists and a copy of this module's source.
    only: {part: [ids]} restricts a part to those ids (fixed before the run, e.g. the laws a previous version left
    unproved)."""
    fz = frozen_path(version)
    if fz.exists():
        raise SystemExit(f"{fz} exists: settings are frozen already")
    lists, counts = target_lists()
    lists = {k: v for k, v in lists.items() if k in portfolios}
    if only:
        lists = {k: [(i, lt) for i, lt in v if k not in only or i in set(only[k])] for k, v in lists.items()}
    code = Path(__file__).read_bytes()
    copy = OUT / f"frozen_code_{version}.py"
    copy.write_bytes(code)
    d = {"frozen_at": now(), "role": "A2", "version": version, "portfolios": portfolios, "seed": 0,
         "code_sha256": hashlib.sha256(code).hexdigest(), "code_copy": str(copy.relative_to(LAB)),
         "lean": {"header": HEADER, "exe": LEAN_EXE, "allowed_axioms": sorted(ALLOWED_AXIOMS)},
         "counts": counts, "lists": {k: [[i, lt] for i, lt in v] for k, v in lists.items()},
         "lists_sha256": hashlib.sha256(json.dumps(lists, sort_keys=True).encode()).hexdigest(),
         "cpu_cap_total_s": 1500,
         "rule": "settings fixed before any target is run; the target run only reads this file"}
    fz.write_text(json.dumps(d, indent=1), encoding="utf-8")
    print("frozen:", fz, d["frozen_at"], {k: len(v) for k, v in d["lists"].items()}, counts)


def target_cpu_spent(exclude=None):
    """CPU seconds charged so far to every target file of this role (all versions, search and Lean)"""
    tot = 0.0
    for p in OUT.glob("targets_*.jsonl"):
        if exclude is not None and p.resolve() == Path(exclude).resolve():
            continue
        for ln in p.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                x = json.loads(ln)
                tot += x.get("cpu_secs", 0.0) if not p.name.endswith("_lean.jsonl") else 0.0
        if p.name.endswith("_lean.jsonl"):
            seen = {}
            for ln in p.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    x = json.loads(ln)
                    seen[x.get("bundle_sha256")] = x.get("lean_cpu") or 0.0
            tot += sum(seen.values())
    return tot


def run_targets(part, cpu_cap, version="v1"):
    d = json.loads(frozen_path(version).read_text(encoding="utf-8"))
    mine = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if mine != d["code_sha256"]:
        raise SystemExit(f"code sha256 {mine[:16]} differs from the frozen {d['code_sha256'][:16]}: run the frozen copy "
                         f"{d['code_copy']} instead")
    items = [tuple(x) for x in d["lists"][part]]
    out = targets_path(version, part)
    spent_other = target_cpu_spent(exclude=out)
    cap = None if cpu_cap is None else max(0.0, cpu_cap - spent_other)
    print(now(), f"target run {version} {part}: {len(items)} laws; CPU budget left for this part {cap} s", flush=True)
    run_set(items, out, d["portfolios"][part], seed=d["seed"], lean=False, cpu_cap=cap,
            tag=f"targets_{part}" if version == "v1" else f"targets_{version}_{part}")


def lean_rows(rows_path, tag, cpu_cap=None, bundle_size=25):
    """compile certificates (bundles of up to bundle_size laws) for every proved row of a stored jsonl
    (resumable: results in <rows>_lean.jsonl, one line per law)"""
    rows = [json.loads(ln) for ln in Path(rows_path).read_text(encoding="utf-8").splitlines() if ln.strip()]
    outp = Path(str(rows_path).replace(".jsonl", "_lean.jsonl"))
    done = _done_ids(outp)
    spent = 0.0
    if outp.exists():
        spent = sum(json.loads(ln).get("lean_cpu") or 0.0 for ln in outp.read_text(encoding="utf-8").splitlines()
                    if ln.strip())
    todo = [r for r in rows if r.get("proved") and r["id"] not in done]
    k = 0
    while todo:
        if cpu_cap is not None and spent >= cpu_cap:
            print(now(), "Lean CPU cap reached; stop (resumable)", flush=True)
            return
        chunk, todo = todo[:bundle_size], todo[bundle_size:]
        items, out = [], []
        for r in chunk:
            ok, why = recheck(r)
            if ok:
                items.append((r["id"], r["law"], r))
            else:
                out.append({"id": r["id"], "lean_ok": False, "why": "own recheck failed: " + why})
        nb = len(list(PROOFS.joinpath(tag).glob("bundle_*.lean"))) if PROOFS.joinpath(tag).exists() else 0
        res = certify_bundle(items, PROOFS / tag / f"bundle_{nb:03d}.lean") if items else {}
        for i, v in res.items():
            out.append({"id": i, **v})
        cpus = {v.get("bundle_sha256"): v.get("lean_cpu") or 0.0 for v in res.values()}
        spent += sum(cpus.values())
        with outp.open("a", encoding="utf-8") as fh:
            for x in out:
                x["when"] = now()
                fh.write(json.dumps(x) + "\n")
        for x in out:
            print(now(), x["id"], "lean", x["lean_ok"], x.get("why"), x.get("bundle", ""), flush=True)
        k += 1


def table(paths):
    for p in paths:
        p = Path(p)
        if not p.exists():
            continue
        rows = [json.loads(ln) for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]
        lp = Path(str(p).replace(".jsonl", "_lean.jsonl"))
        lean = {}
        if lp.exists():
            for ln in lp.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    x = json.loads(ln)
                    lean[x["id"]] = x
        for r in rows:
            if r.get("lean"):
                lean.setdefault(r["id"], r["lean"])
        n = len(rows)
        pr = [r for r in rows if r.get("proved")]
        lok = [r for r in pr if lean.get(r["id"], {}).get("lean_ok")]
        ho = [r for r in rows if r.get("held_out")]
        print(f"\n== {p.name}: {n} laws, proved {len(pr)}, Lean-accepted {len(lok)}, "
              f"Lean attempted {sum(1 for r in pr if r['id'] in lean)}; held-out {len(ho)} "
              f"(proved {sum(1 for r in ho if r.get('proved'))}); CPU s {sum(r.get('cpu_secs', 0) for r in rows):.1f}")
        for r in rows:
            L = lean.get(r["id"], {})
            cfg = r.get("cfg") or {}
            print(f"  {r['id']:<12} {'PROVED' if r.get('proved') else '-':<6} {r['law']:<46} "
                  f"secs={r.get('secs')} cpu={r.get('cpu_secs')} "
                  + (f"cfg={cfg.get('orient')}{cfg.get('level')} inst={len(r.get('instances', []))} "
                     f"depth={r.get('max_depth')} " if r.get("proved") else "")
                  + (f"lean={'OK' if L.get('lean_ok') else 'FAIL'} {L.get('lean_secs')}s "
                     f"sha={(L.get('sha256') or L.get('bundle_sha256') or '')[:16]}" if L else ""))


def main(argv=None):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("freeze")
    c = sub.add_parser("targets")
    c.add_argument("--part", required=True, choices=["open", "hsample"])
    c.add_argument("--cpu-cap", type=float, default=None)
    d_ = sub.add_parser("lean")
    d_.add_argument("--rows", required=True)
    d_.add_argument("--tag", required=True)
    d_.add_argument("--cpu-cap", type=float, default=None)
    e_ = sub.add_parser("table")
    e_.add_argument("paths", nargs="*")
    a = sub.add_parser("one")
    a.add_argument("--law", required=True)
    a.add_argument("--lean", action="store_true")
    a.add_argument("--out", default=None)
    a.add_argument("--portfolio", default="v1", choices=list(PORTFOLIOS))
    b = sub.add_parser("dev")
    b.add_argument("--set", required=True)
    b.add_argument("--n", type=int, default=None)
    b.add_argument("--lean", action="store_true")
    b.add_argument("--tag", default=None)
    b.add_argument("--portfolio", default="v1", choices=list(PORTFOLIOS))
    b.add_argument("--ids", default=None, help="comma-separated ids of the set to run (others skipped)")
    f_ = sub.add_parser("freeze3")
    f_.add_argument("--only-unproved", action="store_true")
    for p_ in (c,):
        p_.add_argument("--version", default="v1")
    args = ap.parse_args(argv)
    if args.cmd == "one":
        rec = prove(args.law, portfolio=PORTFOLIOS[args.portfolio])
        print(json.dumps({k: v for k, v in rec.items() if k not in ("instances", "lemmas")}, indent=1))
        if args.lean and rec["proved"]:
            out = Path(args.out) if args.out else OUT / "one.lean"
            print(json.dumps(certify_single(args.law, rec, out), indent=1))
    elif args.cmd == "dev":
        if not _power_ok():
            print("not on AC power: stop")
            return 2
        items = dev_set(args.set, args.n)
        if args.ids:
            keep = set(args.ids.split(","))
            items = [it for it in items if it[0] in keep]
        tag = args.tag or f"dev_{args.set}"
        run_set(items, OUT / f"{tag}.jsonl", PORTFOLIOS[args.portfolio], lean=args.lean, tag=tag)
    elif args.cmd == "freeze":
        freeze({"open": OPEN_PORTFOLIO, "hsample": H_PORTFOLIO})
    elif args.cmd == "freeze3":
        # v3: the lemma layer on the open part (all 11) and on the H-sample laws that v1 left unproved
        only = None
        if args.only_unproved:
            v1 = [json.loads(ln) for ln in (OUT / "targets_hsample.jsonl").read_text(encoding="utf-8").splitlines()
                  if ln.strip()]
            only = {"hsample": [r["id"] for r in v1 if not r.get("proved")]}
        freeze({"open": V3_PORTFOLIO, "hsample": V3_PORTFOLIO}, version="v3", only=only)
    elif args.cmd == "targets":
        if not _power_ok():
            print("not on AC power: stop")
            return 2
        run_targets(args.part, args.cpu_cap, version=args.version)
    elif args.cmd == "lean":
        if not _power_ok():
            print("not on AC power: stop")
            return 2
        lean_rows(args.rows, args.tag, args.cpu_cap)
    elif args.cmd == "table":
        table(args.paths or sorted(str(p) for p in OUT.glob("*.jsonl") if not p.name.endswith("_lean.jsonl")))
    else:
        ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
