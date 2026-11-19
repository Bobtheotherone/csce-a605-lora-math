"""Phase 8: Lean term models written by a program, from a completed rewrite system (2026-11-17).

Input: a law G whose exact completion (p8.kb9) ends with rules  l_i -> v_i  whose right sides are variables.
Output: a core Lean 4 file (no imports) with
    the carrier Tr (all binary trees over generators), destructors l, r, the size sz;
    for every rule the decidable condition  c_i a b  ("the pair (a, b) is an instance of the left side");
    op a b := the value of the first rule whose condition holds, else  node a b;
    theorem law : the law G holds for op, for all trees.
The proof of `law` is found here by symbolic evaluation of the law's right side, innermost product first: for a
product  op A B  and a rule, either (yes) the pair is an instance of the left side, or (no) the two do not unify,
or an earlier case assumption forbids it, or (maybe) they unify only after refining variables: then the proof splits
with `by_cases`, the positive branch substitutes the refinement.  Every step is checked by the Lean kernel; the
refutations are closed by `grind` from size equations.  If a branch does not end in the law's left side, or Lean
rejects the file, the system gets NO kernel certificate (it stays exact-checked): nothing is assumed.
The program writes no rule: the rules come from the completion of a law written by a proposer (grammar, random
edits or adapter).  A1 is not touched: this is the replay of a certificate, not a construction for a target.
  python -m p8.leanmodel9 one "x = (((y*y)*y)*x)*((y*y)*z)"
  python -m p8.leanmodel9 ledger          every system that settles an open entry (runs8/tm/open_ledger.json)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import kb9

PROOFS = K.LAB / "proofs" / "phase8" / "auto"
LEAN = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0"]
REG = PROOFS / "registry.json"


class Unsupported(Exception):
    pass


ORDER = {"name": "given"}
THEOREM_ONLY = {"on": False}


def is_op(t) -> bool:
    return isinstance(t, tuple) and len(t) == 3


def vname(v: int) -> str:
    return f"v{v}" if v < 1000 else f"p{v}"


def show(t) -> str:
    if isinstance(t, int):
        return vname(t)
    if is_op(t):
        return f"(op {show(t[1])} {show(t[2])})"
    return f"(node {show(t[0])} {show(t[1])})"


def to_op(t):
    return t if isinstance(t, int) else ("op", to_op(t[0]), to_op(t[1]))


def subst_e(t, s: dict):
    if isinstance(t, int):
        return s.get(t, t)
    if is_op(t):
        return ("op", subst_e(t[1], s), subst_e(t[2], s))
    return (subst_e(t[0], s), subst_e(t[1], s))


def innermost(t):
    """an unevaluated product whose two arguments are values, or None"""
    if isinstance(t, int):
        return None
    for c in (t[1:] if is_op(t) else t):
        r = innermost(c)
        if r is not None:
            return r
    return t if is_op(t) else None


def replace_all(t, target, value):
    if t == target:
        return value
    if isinstance(t, int):
        return t
    if is_op(t):
        return ("op", replace_all(t[1], target, value), replace_all(t[2], target, value))
    return (replace_all(t[0], target, value), replace_all(t[1], target, value))


def dexpr(base: str, path) -> str:
    e = base
    for step in path:
        e = f"({'l' if step == 0 else 'r'} {e})"
    return e


def prep_rules(rules) -> list:
    out = []
    for i, (lhs, rhs) in enumerate(rules, 1):
        # 06:50: a right side that is not a variable is allowed: the value is then the tree built from the matched
        # pieces.  Nothing is assumed about it: the kernel accepts the file only if the law holds for this product.
        if kb9.is_var(lhs):
            raise Unsupported("a rule whose left side is a variable")
        P, Q = lhs
        if kb9.is_var(P) and kb9.is_var(Q):
            raise Unsupported("a rule x*y -> x")
        order, paths = [], {}

        def walk(t, base, path):
            if kb9.is_var(t):
                if t not in paths:
                    paths[t] = (base, path)
                    order.append(t)
            else:
                walk(t[0], base, path + (0,))
                walk(t[1], base, path + (1,))
        walk(P, "a", ())
        walk(Q, "b", ())
        if any(v not in paths for v in kb9.occ(rhs)):
            raise Unsupported("a variable of the right side does not occur on the left")
        out.append({"i": i, "P": P, "Q": Q, "v": rhs, "order": order, "paths": paths})
    return out


def pat(t, f) -> str:
    return f(t) if kb9.is_var(t) else f"(node {pat(t[0], f)} {pat(t[1], f)})"


def header(R: list, ns: str, title: str) -> str:
    L = [f"/-!\n# {title}\n\nWritten by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;\n"
         "product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.\n-/\n",
         f"namespace {ns}\n",
         "inductive Tr where\n  | leaf : Nat → Tr\n  | node : Tr → Tr → Tr\n  deriving DecidableEq\n\nopen Tr\n",
         "def sz : Tr → Nat\n  | leaf _ => 1\n  | node a b => sz a + sz b + 1\n",
         "def l : Tr → Tr\n  | node a _ => a\n  | t => t\n",
         "def r : Tr → Tr\n  | node _ b => b\n  | t => t\n"]
    for r_ in R:
        i = r_["i"]
        d = lambda v: dexpr(*r_["paths"][v])
        n = lambda v: f"X{r_['order'].index(v)}"
        ca = None if kb9.is_var(r_["P"]) else f"a = {pat(r_['P'], d)}"
        # a variable right factor needs a conjunct exactly when the variable already occurs in the left factor
        cb = None if (kb9.is_var(r_["Q"]) and r_["paths"][r_["Q"]] == ("b", ())) else f"b = {pat(r_['Q'], d)}"
        conj = [c for c in (ca, cb) if c]
        L.append(f"/-- rule {i}:  {pat(r_['P'], n)} * {pat(r_['Q'], n)}  ->  {pat(r_['v'], n)} -/\n"
                 f"def c{i} (a b : Tr) : Prop := {' ∧ '.join(conj)}\n")
        L.append(f"instance (a b : Tr) : Decidable (c{i} a b) := by unfold c{i}; exact inferInstance\n")
        xs = " ".join(n(v) for v in r_["order"])
        wit = ", ".join(d(v) for v in r_["order"])
        if ca and cb:
            pa, pb = "h.1", "h.2"
        elif cb:
            pa, pb = "rfl", "h"
        elif ca:
            pa, pb = "h", "rfl"
        else:
            raise Unsupported("a rule without a condition")
        L.append(f"theorem c{i}_elim {{a b : Tr}} (h : c{i} a b) : ∃ {xs}, a = {pat(r_['P'], n)} ∧ b = {pat(r_['Q'], n)} :=\n"
                 f"  ⟨{wit}, {pa}, {pb}⟩\n")
        L.append(f"theorem c{i}_intro ({xs} : Tr) : c{i} {pat(r_['P'], n)} {pat(r_['Q'], n)} := by\n  simp [c{i}, l, r]\n")
    val = lambda r_: pat(r_["v"], lambda v: dexpr(*r_["paths"][v]))
    body = "node a b"
    for r_ in reversed(R):
        body = f"if c{r_['i']} a b then {val(r_)} else {body}"
    L.append(f"def op (a b : Tr) : Tr := {body}\n")
    allneg = " ".join(f"(h{r_['i']} : ¬ c{r_['i']} a b)" for r_ in R)
    L.append(f"theorem op_free {{a b : Tr}} {allneg} : op a b = node a b := by\n  simp [op, {', '.join('h' + str(r_['i']) for r_ in R)}]\n")
    for r_ in R:
        i = r_["i"]
        hyps = " ".join(f"(h{j} : ¬ c{j} a b)" for j in range(1, i)) + f" (h{i} : c{i} a b)"
        L.append(f"theorem op_c{i} {{a b : Tr}} {hyps.strip()} : op a b = {val(r_)} := by\n"
                 f"  simp [op, {', '.join('h' + str(j) for j in range(1, i + 1))}]\n")
    return "\n".join(L)


class Gen:
    def __init__(self, R):
        self.R = R
        self.n = 0
        self.base = 1000
        self.splits = 0

    def fresh(self) -> int:
        self.n += 1
        return self.n

    def rename(self, r_):
        ren = {v: self.base + k for k, v in enumerate(r_["order"])}
        self.base += len(r_["order"])
        return ren, kb9.subst((r_["P"], r_["Q"]), ren)

    def classify(self, r_, A, B, negs):
        ren, lp = self.rename(r_)
        m = {}
        if kb9.match(lp, (A, B), m):
            return "yes", {v: m[ren[v]] for v in r_["order"]}
        s = kb9.unify(lp, (A, B), {})
        if s is None:
            return "no", (ren, None)
        for j, Aj, Bj, _h in negs:                         # an earlier case assumption forbids this refinement
            rj = self.R[j - 1]
            renj, lpj = self.rename(rj)
            mj = {}
            if kb9.match(lpj, (kb9.resolve(Aj, s), kb9.resolve(Bj, s)), mj):
                return "no", (ren, (j, [mj[renj[v]] for v in rj["order"]]))
        return "maybe", (ren, {v: kb9.resolve(v, s) for v in s})

    def refute(self, r_, A, B, data, out) -> str:
        ren, kill = data
        k = self.fresh()
        names = ", ".join(vname(ren[v]) for v in r_["order"])
        out.append(f"have hn{k} : ¬ c{r_['i']} {show(A)} {show(B)} := by")
        out.append("  intro h")
        out.append(f"  obtain ⟨{names}, ea, eb⟩ := c{r_['i']}_elim h")
        out.append("  have s1 := congrArg sz ea")
        out.append("  have s2 := congrArg sz eb")
        if kill is not None:
            out.append(f"  have w := c{kill[0]}_intro {' '.join(show(t) for t in kill[1])}")
        # a direct cycle (v = t with v inside t) is closed by unfolding the sizes; everything else by grind
        out.append("  first")
        out.append("    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)")
        out.append("    | grind [sz]")
        return f"hn{k}"

    def run(self, lhs, expr, negs, out):
        node = innermost(expr)
        if node is None:
            if expr != lhs:
                raise Unsupported(f"a branch ends in {show(expr)}, not in {show(lhs)}")
            out.append("rfl")
            return
        self.proc(lhs, expr, node, 0, [], negs, out)

    def proc(self, lhs, expr, node, ri, hyps, negs, out):
        _, A, B = node
        if ri == len(self.R):
            expr2 = replace_all(expr, node, (A, B))
            out.append(f"rw [op_free {' '.join(hyps)}]")
            out.append(f"show {show(lhs)} = {show(expr2)}")
            return self.run(lhs, expr2, negs, out)
        r_ = self.R[ri]
        kind, data = self.classify(r_, A, B, negs)
        if kind == "no":
            h = self.refute(r_, A, B, data, out)
            return self.proc(lhs, expr, node, ri + 1, hyps + [h], negs, out)
        if kind == "yes":
            k = self.fresh()
            out.append(f"have hy{k} : c{r_['i']} {show(A)} {show(B)} := c{r_['i']}_intro {' '.join(show(data[v]) for v in r_['order'])}")
            expr2 = replace_all(expr, node, kb9.subst(r_["v"], data))
            out.append(f"rw [op_c{r_['i']} {' '.join(hyps + ['hy' + str(k)])}]")
            out.append(f"show {show(lhs)} = {show(expr2)}")
            return self.run(lhs, expr2, negs, out)
        self.splits += 1
        if self.splits > 150:
            raise Unsupported("more than 150 case splits")
        ren, theta = data
        k = self.fresh()
        out.append(f"by_cases hm{k} : c{r_['i']} {show(A)} {show(B)}")
        pos = [f"obtain ⟨{', '.join(vname(ren[v]) for v in r_['order'])}, ea{k}, eb{k}⟩ := c{r_['i']}_elim hm{k}"]
        for n, (var, term) in enumerate(sorted(theta.items())):
            pos.append(f"have e{k}_{n} : {show(term)} = {vname(var)} := by grind")
            pos.append(f"subst e{k}_{n}")
        lhs2, expr2, node2 = subst_e(lhs, theta), subst_e(expr, theta), subst_e(node, theta)
        negs2 = [(j, subst_e(Aj, theta), subst_e(Bj, theta), h) for j, Aj, Bj, h in negs]
        m = {}
        ren2, lp2 = self.rename(r_)
        if not kb9.match(lp2, (node2[1], node2[2]), m):
            raise Unsupported("the refined pair is not an instance of the rule")
        expr3 = replace_all(expr2, node2, kb9.subst(kb9.subst(r_["v"], ren2), m))
        pos.append(f"rw [op_c{r_['i']} {' '.join(hyps + ['hm' + str(k)])}]")
        pos.append(f"show {show(lhs2)} = {show(expr3)}")
        self.run(lhs2, expr3, negs2, pos)
        neg = []
        self.proc(lhs, expr, node, ri + 1, hyps + [f"hm{k}"], negs + [(r_["i"], A, B, f"hm{k}")], neg)
        for branch in (pos, neg):
            out.append("· " + branch[0])
            out.extend("  " + x for x in branch[1:])


def emit(law_text: str, ns: str, extra=()):
    """(lean text, info) or raises Unsupported.  extra: further equations of the system (texts); the theorem is the law"""
    G = parse_law(law_text)
    if THEOREM_ONLY["on"]:
        # 2026-11-19 (Level-3 entries of p8.repair9): the system is the completion of the extra equations alone; the
        # law is only the theorem.  (With the law among the inputs, basic completion can stop on an intermediate
        # equation although the law already holds in the system by normal forms.)
        c = kb9.complete([parse_law(e) for e in extra], max_rules=12, max_steps=400, time_limit=10.0)
    else:
        c = kb9.complete([(G[1], G[0])] + [parse_law(e) for e in extra], max_rules=10, max_steps=400, time_limit=10.0)
    if not (c["ok"] and c["rules"]):
        raise Unsupported("the completion does not end: " + c["why"])
    rules = list(c["rules"])
    if ORDER["name"] == "rev":                              # the priority of the rules in the product is a free choice
        rules.reverse()
    elif ORDER["name"] == "big":
        rules.sort(key=lambda lr: -kb9.size(lr[0]))
    elif ORDER["name"] == "small":
        rules.sort(key=lambda lr: kb9.size(lr[0]))
    R = prep_rules(rules)
    g = Gen(R)
    out = []
    g.run(G[0], to_op(G[1]), [], out)
    nv = 1 + max([G[0]] + list(kb9.occ(G[1])))
    binders = " ".join(f"v{i}" for i in range(nv))
    text = header(R, ns, f"A term model for  {law_text}  ({len(R)} rules)")
    text += f"\ntheorem law ({binders} : Tr) : {show(G[0])} = {show(to_op(G[1]))} := by\n" + "\n".join("  " + x for x in out) + "\n"
    text += f"\nend {ns}\n\n#print axioms {ns}.law\n"
    return text, {"rules": len(R), "splits": g.splits, "steps": g.n, "vars": nv}


def check(law_text: str, timeout: int = 300, extra=()) -> dict:
    PROOFS.mkdir(parents=True, exist_ok=True)
    tag = hashlib.sha256((law_text + "|" + "|".join(extra) + ("|theorem-only" if THEOREM_ONLY["on"] else "")).encode()).hexdigest()[:10] if extra else \
        hashlib.sha256(law_text.encode()).hexdigest()[:10]
    ns = f"MDLab.TermModel.A{tag}"
    rec = {"law": law_text, "ns": ns, "file": f"TM_{tag}.lean", "ok": False, "extra": list(extra)}
    try:
        text, info = emit(law_text, ns, extra)
    except Unsupported as e:
        rec["why"] = f"unsupported: {e}"
        return rec
    except RecursionError:
        rec["why"] = "unsupported: recursion"
        return rec
    rec.update(info)
    f = PROOFS / rec["file"]
    f.write_text(text, encoding="utf-8")
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + [str(f)], capture_output=True, text=True, timeout=timeout, encoding="utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        rec["why"] = "lean timeout"
        return rec
    out = (r.stdout or "") + (r.stderr or "")
    rec["secs"] = round(time.time() - t0, 1)
    rec["exit"] = r.returncode
    ax = [x for x in out.splitlines() if "depends on axioms" in x or "does not depend on any axioms" in x]
    rec["axioms"] = sorted({a.strip() for x in ax if "[" in x for a in x.split("[", 1)[1].rstrip("]").split(",")})
    bad = [x for x in out.splitlines() if "error" in x.lower() or "sorry" in x.lower()]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    rec["ok"] = r.returncode == 0 and not bad and len(ax) == 1 and set(rec["axioms"]) <= allowed
    if not rec["ok"]:
        rec["why"] = (bad[0][:300] if bad else "no axiom report")
    else:
        rec["sha256"] = K.sha_file(f)
    return rec


def register(rec: dict):
    reg = json.loads(REG.read_text()) if REG.exists() else {}
    reg[rec["law"]] = {"file": "auto/" + rec["file"], "ns": rec["ns"], "sha256": rec["sha256"], "axioms": rec["axioms"],
                       "rules": rec["rules"], "splits": rec["splits"], "written": K.now()}
    REG.write_text(json.dumps(reg, indent=1))


def cmd_one(a):
    ORDER["name"] = a.order
    rec = check(a.law, extra=tuple(x for x in a.extra.split(";") if x.strip()))
    rec["order"] = a.order
    print(json.dumps(rec, indent=1))
    if rec["ok"]:
        register(rec)
    return 0 if rec["ok"] else 1


def mirror(t):
    return t if isinstance(t, int) else (mirror(t[1]), mirror(t[0]))


def cmd_ledger(a):
    """for every open entry with an exact system and no kernel proof yet: try the systems of which the entry is an
    instance (directly or as a mirror image), smallest law first, until one gets a kernel certificate"""
    from p8 import cone9
    rows = json.loads((K.LAB / "runs8" / "tm" / "open_ledger.json").read_text())["rows"]
    lf = K.LAB / "runs8" / "cone" / "ledger_lean_settled.json"
    have = set(json.loads(lf.read_text())["entries"]) if lf.exists() else set()
    hits = {}
    hf = K.LAB / "runs8" / "obgram" / "hits_confirmed.json"
    if hf.exists():
        for r in json.loads(hf.read_text())["rows"]:
            if r["kind"] == "law":
                hits.setdefault(r["id"].split(":")[1], []).append(r["g"])
    log = PROOFS / "attempts.jsonl"
    PROOFS.mkdir(parents=True, exist_ok=True)
    tried = {json.loads(x)["law"]: json.loads(x)["ok"] for x in log.read_text().splitlines()} if log.exists() else {}
    for r in rows:
        if r["open_id"] in have:
            continue
        B = parse_law(r["law"])
        Bm = (B[0], mirror(B[1]))
        cands = []
        for g in hits.get(r["open_id"], []) + [h["G"] for h in r["systems"]]:
            G = parse_law(g)
            if g not in cands and (cone9.instance_of(B, G) or cone9.instance_of(Bm, G)):
                cands.append(g)
        cands.sort(key=lambda g: (len(g), g))
        reg = json.loads(REG.read_text()) if REG.exists() else {}
        if any(g in reg for g in cands):
            print(f"{r['open_id']}: a certified system is in the registry", flush=True)
            continue
        done = False
        for g in cands[:a.tries]:
            if g in tried:
                continue
            rec = check(g)
            tried[g] = rec["ok"]
            with log.open("a") as fh:
                fh.write(json.dumps(rec) + "\n")
            print(f"{r['open_id']}: " + ("OK   " if rec["ok"] else "no   ") + g + ("" if rec["ok"] else "   " + str(rec.get("why"))[:140])
                  + (f"   [{rec.get('rules')} rules, {rec.get('splits')} splits, {rec.get('secs')} s]" if "secs" in rec else ""), flush=True)
            if rec["ok"]:
                register(rec)
                done = True
                break
        if not done and not cands:
            print(f"{r['open_id']}: not an instance of any of its systems (settled through a derived rule)", flush=True)
    reg = json.loads(REG.read_text()) if REG.exists() else {}
    print(f"kernel certificates in the registry: {len(reg)}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["one", "ledger"])
    ap.add_argument("law", nargs="?", default="")
    ap.add_argument("--tries", type=int, default=4)
    ap.add_argument("--extra", default="", help="one: further equations of the system, separated by ';'")
    ap.add_argument("--order", default="given", choices=["given", "rev", "big", "small"], help="priority of the rules in the product")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
