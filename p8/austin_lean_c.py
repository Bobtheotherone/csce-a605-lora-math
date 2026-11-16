"""p8/austin_lean_c.py -- replay a clause-checker trace (p8.clause6_trace.check_law_trace) as a core-Lean proof of
ALPS's Problem.AustinGoal.  Agent austin-lean-c, 2026-11-13.  Human/agent-written general machinery (INVARIANTS A1):
it certifies a clause program that some proposer produced; it proposes nothing.

SUPPORTED CLASS (v1): one clause, no premises.  Everything else raises Unsupported with the reason.

Lean model:  T = binary trees with one leaf;  C a b o := exists q.., a = pL and b = pR and o = pO  (the clause);
op a b := the o with C a b o if there is one (Classical.choose; unique by C_fun), else T.nd a b.
Replay: one lemma per branch of the trace.  Its hypotheses are the branch facts  op A_j B_j = V_j  of the nodes
already evaluated, its conclusion the law instance under the branch substitution.
  fire/root node -> have h_i : op A B = out := op_fire <matcher>
  split node     -> rcases op_cases A B: the clause alternative is closed by `cases` on the head equations
                    (occurs check: Lean's acyclicity) or, when the unifier exists, by the child lemma of the branch;
                    the free alternative continues in the same lemma.
  after the root -> the law term is rebuilt positionally with `step` (congruence), no rewriting.

CLI (from lab/, PYTHONPATH as usual):
  python -m p8.austin_lean_c verdicts   # check_law_trace vs protected check_law on non-target pairs
  python -m p8.austin_lean_c certs      # generate + compile certificates for premise-free single clauses
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time

from protected.phase5.terms5 import parse_law, show_law, dual, NAMES
from protected.phase5.rewrite5 import subst
from protected.phase6.clausedsl6 import parse_program, show_program, nvars
from p8.clause6_trace import check_law_trace, trace_stats, _norm, tvars, is_var, mask_clause

LEAN = "C:/Users/dimen/.elan/bin/lean.exe"
TOOLCHAIN = "+leanprover/lean4:v4.35.0"
OUT = "runs8/agents/austin-lean-c"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


class Unsupported(Exception):
    pass


HEADER = '''/-
  Problem statement. GENERATED — do not edit, do not redefine in a submission.

    law:  {law}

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


def law_binders(law):
    x, t = law
    vs = [x]

    def walk(u):
        if is_var(u):
            if u not in vs:
                vs.append(u)
        else:
            walk(u[0])
            walk(u[1])
    walk(t)
    return vs


def problem_header(law) -> str:
    """Same text as external/ALPS/judge/answer_spec.py problem_header (copied format; binders first-seen)."""
    def lt(u):
        return NAMES[u] if is_var(u) else f"(op {lt(u[0])} {lt(u[1])})"
    return HEADER.format(law=show_law(law).replace("*", " ◇ "), binders=" ".join(NAMES[v] for v in law_binders(law)),
                         body=f"{NAMES[law[0]]} = {lt(law[1])}")


def _lt(u, nm):
    return nm[u] if is_var(u) else f"(T.nd {_lt(u[0], nm)} {_lt(u[1], nm)})"


class Replay:
    def __init__(self, law, clauses):
        self.law = law
        self.x, self.t = law
        cs = _norm(clauses)
        if len(cs) != 1:
            raise Unsupported(f"{len(cs)} clauses (v1 handles one)")
        self.c = cs[0]
        if not tvars(self.c.head[2]) <= (tvars(self.c.head[0]) | tvars(self.c.head[1])):
            raise Unsupported("output variable not in the head inputs (functionality would need the premises)")
        self.cvars = sorted(self.c.all_vars())
        self.nv = 1 + max(tvars(self.t) | {self.x})
        self.nodes = []
        self._post(self.t)
        self.kid = []
        for i, n in enumerate(self.nodes):
            self.kid.append(tuple(None if is_var(ch) else max(j for j in range(i) if self.nodes[j] is ch)
                                  for ch in (n[0], n[1])))
        self.lemmas = []
        self.count = 0

    def _post(self, u):
        if is_var(u):
            return
        self._post(u[0])
        self._post(u[1])
        self.nodes.append(u)

    def _naming(self, terms):
        vs = set()
        for u in terms:
            tvars(u, vs)
        nm = {}
        for v in sorted(vs):
            nm[v] = NAMES[v] if v < self.nv else f"t{len(nm)}"
        return nm

    def _rhs(self, u, sig, nm):
        if is_var(u):
            return _lt(sig[u], nm)
        return f"(op {self._rhs(u[0], sig, nm)} {self._rhs(u[1], sig, nm)})"

    def _inputs(self, i, facts, sig):
        n = self.nodes[i]
        return tuple(sig[ch] if is_var(ch) else facts[self.kid[i][s]][2] for s, ch in enumerate((n[0], n[1])))

    def emit(self, node, facts, sig):
        """Emit the lemma of the branch that starts at `node`; returns (name, number of variable binders)."""
        facts = list(facts)
        i0 = len(facts)
        nm = self._naming([sig[v] for v in sorted(sig)] + [u for f in facts for u in f])
        order = sorted(nm)
        qn = [f"q{j}" for j in range(len(self.cvars))]
        lines = []
        while True:
            i = len(facts)
            if node is None or node["kind"] == "fail":
                raise Unsupported("trace has a failing node")
            A, B = self._inputs(i, facts, sig)
            if node["i"] != i or (A, B) != (node["A"], node["B"]):
                raise AssertionError("replay state differs from the trace")
            a, b = _lt(A, nm), _lt(B, nm)
            if node["kind"] in ("fire", "root"):
                th = node["theta"]
                try:
                    wit = [_lt(th[v], nm) for v in self.cvars]
                except KeyError:
                    raise Unsupported("clause variable not bound by the head inputs")
                tail = ["rfl", "rfl", "rfl"] + ["(S.raw _ _)" if jst[0] == "raw" else f"(S_fact h{jst[2]})"
                                                for jst in node["prem"]]
                pr = tail[-1]
                for t_ in reversed(tail[:-1]):
                    pr = f"And.intro {t_} ({pr})"
                for w in reversed(wit):
                    pr = f"Exists.intro {w} ({pr})"
                lines.append(f"  have h{i} : op {a} {b} = {_lt(node['out'], nm)} := op_fire ({pr})")
                facts.append((A, B, node["out"]))
                if node["kind"] == "root":
                    break
                node = node["next"]
                continue
            e = node["exc"][0]
            lines.append(f"  rcases op_cases {a} {b} with ⟨oo, ⟨{', '.join(qn)}, ha, hb, ho"
                         f"{', -' * len(self.c.prem)}⟩, h{i}⟩ | h{i}")
            if e["closed"] == "unify":
                lines.append("  · cases ha <;> cases hb")
            elif e["closed"] == "premises":
                raise Unsupported("branch closed by premises")
            else:
                mu = e["mu"]
                f2 = [tuple(subst(u, mu) for u in f) for f in facts] + [(subst(A, mu), subst(B, mu), e["out"])]
                sig2 = {v: subst(u, mu) for v, u in sig.items()}
                child, nb = self.emit(e["next"], f2, sig2)
                args = " ".join(["_"] * nb + [f"h{j}" for j in range(i + 1)])
                lines.append(f"  · cases ha; cases hb; cases ho; exact {child} {args}")
            facts.append((A, B, (A, B)))
            node = node["free"]
        for j, n in enumerate(self.nodes):
            el, er = ("rfl" if k is None else f"e{k}" for k in self.kid[j])
            lines.append(f"  have e{j} : {self._rhs(n, sig, nm)} = {_lt(facts[j][2], nm)} := step {el} {er} h{j}")
        lines.append(f"  exact e{len(self.nodes) - 1}.symm")
        name = f"L{self.count}"
        self.count += 1
        hyps = "".join(f" (h{j} : op {_lt(f[0], nm)} {_lt(f[1], nm)} = {_lt(f[2], nm)})"
                       for j, f in enumerate(facts[:i0]))
        stmt = f"theorem {name} ({' '.join(nm[v] for v in order)} : T){hyps} :\n    " \
               f"{_lt(sig[self.x], nm)} = {self._rhs(self.t, sig, nm)} := by"
        self.lemmas.append(stmt + "\n" + "\n".join(lines) + "\n")
        return name, len(order)

    def submission(self, trace, target=None) -> str:
        """target: the law whose AustinGoal is proved (default self.law; or the law whose dual is self.law)."""
        from p8.austin_lean_a import orientation_wrapper
        opt, binders, args = orientation_wrapper(self.law if target is None else target, self.law, "AM.op")
        top, _ = self.emit(trace, [], {v: v for v in sorted(tvars(self.t) | {self.x})})
        k = len(self.cvars)
        cn = {v: f"q{j}" for j, v in enumerate(self.cvars)}
        rn = {v: f"r{j}" for j, v in enumerate(self.cvars)}
        pL, pR, pO = self.c.head
        qs, rs = " ".join(cn[v] for v in self.cvars), ", ".join(rn[v] for v in self.cvars)
        lawvars = sorted(tvars(self.t) | {self.x})
        m = len(self.c.prem)
        pts = [f"S {_lt(p, cn)} {_lt(q, cn)} {_lt(h, cn)}" for p, q, h in self.c.prem]
        cbody = " ∧ ".join([f"a = {_lt(pL, cn)}", f"b = {_lt(pR, cn)}", f"o = {_lt(pO, cn)}"] + pts)
        qc = ", ".join(cn[v] for v in self.cvars)
        sn = [f"s{j}" for j in range(m)]
        return f'''inductive T where
  | lf : T
  | nd : T → T → T

namespace AM

/-- S a b o: "a.b = o" in the least fixed point (raw pair, or the clause with its premises). -/
inductive S : T → T → T → Prop
  | raw (a b : T) : S a b (T.nd a b)
  | cl ({qs} : T) : {"".join(p + " → " for p in pts)}S {_lt(pL, cn)} {_lt(pR, cn)} {_lt(pO, cn)}

/-- The clause relation. -/
def C (a b o : T) : Prop := ∃ {qs} : T, {cbody}

theorem C_fun {{a b o o' : T}} (h : C a b o) (h' : C a b o') : o = o' := by
  obtain ⟨{qc}, ha, hb, ho{", -" * m}⟩ := h
  obtain ⟨{rs}, ha', hb', ho'{", -" * m}⟩ := h'
  subst ha hb ho ho'
  cases ha'
  cases hb'
  rfl

theorem C_S {{a b o : T}} (h : C a b o) : S a b o := by
  obtain ⟨{qc}, ha, hb, ho{"".join(", " + s for s in sn)}⟩ := h
  subst ha hb ho
  exact S.cl {" ".join("_" for _ in self.cvars)}{"".join(" " + s for s in sn)}

open Classical in
noncomputable def op (a b : T) : T :=
  if h : ∃ o, C a b o then Classical.choose h else T.nd a b

theorem op_fire {{a b o : T}} (h : C a b o) : op a b = o := by
  have hex : ∃ o, C a b o := Exists.intro o h
  unfold op
  rw [dif_pos hex]
  exact C_fun (Classical.choose_spec hex) h

theorem op_cases (a b : T) : (∃ o, C a b o ∧ op a b = o) ∨ op a b = T.nd a b := by
  rcases Classical.em (∃ o, C a b o) with hex | hex
  · obtain ⟨o, h⟩ := hex
    exact Or.inl (Exists.intro o (And.intro h (op_fire h)))
  · refine Or.inr ?_
    unfold op
    rw [dif_neg hex]

theorem S_fact {{a b v : T}} (h : op a b = v) : S a b v := by
  subst h
  rcases op_cases a b with ⟨o, hc, ho⟩ | ho
  · rw [ho]; exact C_S hc
  · rw [ho]; exact S.raw a b

theorem step {{a a' b b' v : T}} (ea : a = a') (eb : b = b') (h : op a' b' = v) : op a b = v := by
  subst ea
  subst eb
  exact h

{chr(10).join(self.lemmas)}
end AM

theorem solution : Problem.AustinGoal :=
  Exists.intro T (Exists.intro {opt} (And.intro
    (Exists.intro T.lf (Exists.intro (T.nd T.lf T.lf) (by intro h; cases h)))
    (fun {binders} => AM.{top} {args})))
'''


def lean_certificate(law, clauses, max_branches: int = 5000, target=None):
    """Returns dict(submission, full, stats, lemmas) or raises Unsupported.  law: the law the clauses are a model of;
    target: the law whose AustinGoal is proved (default law; or the law whose dual is `law`)."""
    target = law if target is None else target
    rp = Replay(law, clauses)
    ok, why, tr = check_law_trace(law, clauses, max_branches)
    if not ok:
        raise Unsupported(f"checker rejects: {why}")
    sub = rp.submission(tr, target)
    return {"submission": sub, "full": problem_header(target) + "\n" + sub + FOOTER, "stats": trace_stats(tr),
            "lemmas": rp.count}


def compile_lean(path: str, timeout: int = 60):
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, TOOLCHAIN, path], capture_output=True, text=True, encoding="utf-8",
                           errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"ok": False, "exit": None, "why": "timeout", "sec": round(time.time() - t0, 2)}
    out = (r.stdout or "") + (r.stderr or "")
    axioms = None
    for line in out.splitlines():
        if "'solution'" in line and "axioms" in line:
            axioms = sorted(a.strip() for a in line.split("[", 1)[1].rstrip("]").split(",")) if "[" in line else []
    src = open(path, encoding="utf-8").read()
    ok = (r.returncode == 0 and "error" not in out and "sorry" not in out and "sorry" not in src
          and axioms is not None and set(axioms) <= ALLOWED)
    return {"ok": ok, "exit": r.returncode, "axioms": axioms, "sec": round(time.time() - t0, 2),
            "out": out[:1500] if not ok else "", "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest()}


# ---------------------------------------------------------------- non-target data and drivers
def nontarget_pairs():
    """(law, clauses, source) from the certified NON-TARGET rows; the law is the orientation the program is for."""
    rows = json.load(open("D:/Claude/Project_LoRA/handoff/data/clause_rows.json", encoding="utf-8"))
    masks = json.load(open("runs8/probe/triv_masks.json", encoding="utf-8"))
    items = [(r["law"], r["program"], r.get("orientation", "law"), "clause_rows") for r in rows]
    items += [(k, v["program"], v.get("orientation", "law"), "triv_masks") for k, v in masks.items() if v]
    seen, out = set(), []
    for text, prog, ori, src in items:
        try:
            law = parse_law(text)          # clause_rows: the row's law text is already the program's orientation;
            if src == "triv_masks" and ori == "dual":   # triv_masks: the key is the law, the program is for its
                law = dual(law)                         # dual (takeover fix 2026-11-16: was paired with the law)
            cl = parse_program(prog, nvars(law))
        except Exception:
            continue
        key = (show_law(law), prog)
        if key in seen or _firewalled(show_law(law)):      # takeover 2026-11-16: firewall classes dropped
            continue
        seen.add(key)
        out.append((law, cl, src))
    return out


def _firewalled(law_text: str) -> bool:
    """Key comparison with p8.common.firewall_keys() (handoff/data/clause_rows*.json hold 9 such classes)."""
    from p8.clause_check2 import firewalled
    return firewalled(law_text)


def cmd_verdicts(limit=200, budget=95.0):
    from protected.phase6.clause6 import check_law
    pairs = nontarget_pairs()
    t0 = time.time()
    rows = []
    # 3 of every 4 pairs as certified; every 4th pairs the law with the NEXT row's program (expected: mostly rejected)
    for i, (law, cl, src) in enumerate(pairs):
        if len(rows) >= limit or time.time() - t0 > budget:
            break
        if i % 4 == 3:
            cl = pairs[(i + 1) % len(pairs)][1]
        a = check_law(law, cl, 3000)
        b = check_law_trace(law, cl, 3000)
        rows.append({"law": show_law(law), "program": show_program(cl, nvars(law)), "src": src,
                     "mismatched_program": i % 4 == 3, "orig": [a[0], a[1]], "trace": [b[0], b[1]],
                     "same": (a[0], a[1]) == (b[0], b[1]), "stats": trace_stats(b[2]) if b[2] else None})
    res = {"n": len(rows), "same_verdict_and_message": sum(r["same"] for r in rows),
           "orig_true": sum(r["orig"][0] for r in rows), "orig_false": sum(not r["orig"][0] for r in rows),
           "pairs_available": len(pairs), "sec": round(time.time() - t0, 1), "rows": rows}
    json.dump(res, open(f"{OUT}/verdicts.json", "w", encoding="utf-8"), indent=1)
    print({k: v for k, v in res.items() if k != "rows"})


def cmd_certs(limit=40, start=0, step=1, budget=100.0):
    os.makedirs(f"{OUT}/lean", exist_ok=True)
    pairs = nontarget_pairs()
    cand = sorted(pairs, key=lambda p: (len(p[1]), len(p[1][0].prem), show_law(p[0])))
    t0 = time.time()
    rows = []
    n_class = {"data_pairs": len(pairs), "premise_free_in_data": sum(len(c) == 1 and not c[0].prem for _, c, _ in pairs),
               "single_clause_in_data": sum(len(c) == 1 for _, c, _ in pairs), "start": start, "step": step}
    for law, cl, src in cand[start::step]:
        if len(rows) >= limit or time.time() - t0 > budget:
            break
        row = {"law": show_law(law), "program": show_program(cl, nvars(law)), "src": src,
               "clauses": len(cl), "premises": len(cl[0].prem)}
        try:
            c = lean_certificate(law, cl, 3000)
        except Unsupported as e:
            row.update(status="unsupported", why=str(e))
            rows.append(row)
            print("unsupported", row["law"], "|", row["program"], "|", str(e), flush=True)
            continue
        hid = hashlib.sha1(row["law"].encode()).hexdigest()[:12]
        path = f"{OUT}/lean/A_{hid}.lean"
        open(path, "w", encoding="utf-8").write(c["full"])
        r = compile_lean(path)
        row.update(status="compiled" if r["ok"] else "lean_failed", file=path, lean=r, stats=c["stats"],
                   lemmas=c["lemmas"])
        rows.append(row)
        print(row["status"], row["law"], "|", row["program"], r.get("sec"), flush=True)
    res = {"counts": n_class, "n": len(rows), "compiled": sum(r["status"] == "compiled" for r in rows),
           "lean_failed": sum(r["status"] == "lean_failed" for r in rows),
           "unsupported": sum(r["status"] == "unsupported" for r in rows), "sec": round(time.time() - t0, 1),
           "rows": rows}
    json.dump(res, open(f"{OUT}/certs_{start}_{step}.json", "w", encoding="utf-8"), indent=1)
    print({k: v for k, v in res.items() if k != "rows"})


# ================================================================ consolidated router (takeover reviewer, 2026-11-16)
# One entry point for the three Lean routes of the bundle 'austin-certificates':
#   A  p8.austin_lean_a  premise-free single clause: a DECIDABLE operation (if a = pL /\ b = pR then pO else <a,b>),
#                        the law by the checker's case analysis with explicit unification; axioms propext, Quot.sound
#   B  p8.austin_lean_b  single clause with premises: mutual inductive S/C (least fixed point), C_inv, C_fun by
#                        unifying two inversions, op by Classical.choice, the law by a `<;>` chain of inversions
#   C  this file         replay of the trace of the instrumented checker (p8.clause6_trace); premise-free single
#                        clauses only (branches closed by the checker's premise reasoning are not replayed)
# Route per class (measured on non-target examples, runs8/agents/austin-lean-c/route_*.jsonl, see REPORT.md):
#   one premise-free clause -> A, then C;  one clause with premises -> B;  several clauses -> none yet.
# Every route ends in core Lean; a certificate COUNTS only if lean exits 0 without error or sorry and `solution`
# depends on axioms within propext / Classical.choice / Quot.sound.  The router itself is untrusted.
def program_class(clauses) -> str:
    if len(clauses) != 1:
        return "multi"
    return "free1" if not clauses[0].prem else "prem1"


def prem_shape(clause) -> str:
    """Sub-class of a single clause with premises: number of premises, whether a premise uses another premise's
    output (nested), and whether the output variable occurs in the head inputs."""
    hs = [h for _, _, h in clause.prem]
    nested = any(is_var(h) and h in (tvars(p) | tvars(q)) for p, q, _ in clause.prem for h in hs)
    out_in = tvars(clause.head[2]) <= (tvars(clause.head[0]) | tvars(clause.head[1]))
    return f"p{len(clause.prem)}{'-nested' if nested else ''}{'' if out_in else '-out-in-premise'}"


def orient(law, clauses, max_branches: int = 20000):
    """'law' if clause6.check_law accepts the program for the law, else 'dual' if for its dual, else None."""
    from protected.phase6.clause6 import check_law
    if check_law(law, clauses, max_branches)[0]:
        return "law"
    d = dual(law)
    if nvars(d) == nvars(law) and check_law(d, clauses, max_branches)[0]:
        return "dual"
    return None


ROUTE_ORDER = {"free1": ("A", "C"), "prem1": ("B",), "multi": ()}


def certify_any(law_text: str, program_text: str, out_dir: str, orientation: str = "auto", routes=None,
                timeout: int = 60, b_depths=(1, 2)) -> dict:
    """Certificate of Problem.AustinGoal for the law `law_text` from a clause program, by the best route for the
    program's class.  orientation: 'law' (the program is a clause model of the law), 'dual' (of its dual; the
    certificate then uses the opposite operation), or 'auto' (decided by clause6.check_law).  Returns a record; the
    certificate counts only if rec['ok'] (Lean exit 0, no error / sorry, axioms within the allowlist)."""
    from p8 import austin_lean_a as A
    from p8 import austin_lean_b as B
    target = parse_law(law_text)
    rec = {"law": show_law(target), "program": program_text, "ok": False, "tries": []}
    try:
        cl0 = parse_program(program_text, nvars(target))
    except Exception as e:                                       # noqa: BLE001
        rec.update(why=f"parse: {e}")
        return rec
    ori = orient(target, cl0) if orientation == "auto" else orientation
    if ori not in ("law", "dual"):
        rec.update(why="clause6.check_law accepts the program neither for the law nor for its dual")
        return rec
    lm = target if ori == "law" else dual(target)
    cl = parse_program(program_text, nvars(lm))
    cls = program_class(cl)
    rec.update(orientation=ori, cls=cls, shape=(prem_shape(cl[0]) if cls == "prem1" else cls))
    tag = hashlib.sha1((rec["law"] + "|" + program_text + "|" + ori).encode("utf-8")).hexdigest()[:12]
    os.makedirs(out_dir, exist_ok=True)
    for route in (routes or ROUTE_ORDER[cls]):
        t0 = time.time()
        path = os.path.join(out_dir, f"{route}{tag}.lean")
        try:
            if route == "A":
                r = A.certify(rec["law"], program_text, path, orientation=ori, timeout=timeout)
                res = {"ok": bool(r.get("ok")), "axioms": r.get("axioms"), "why": r.get("why"),
                       "sha256": r.get("sha256"), "lean_s": r.get("seconds")}
            elif route == "B":
                if cls != "prem1":
                    raise Unsupported("route B handles one clause with premises")
                res = {"ok": False, "why": "no depth tried"}
                for d in b_depths:
                    bad = B.scan(B.certificate(target, cl[0], ori, d))
                    text = B.full_file(target, cl[0], ori, d)
                    if bad:
                        res = {"ok": False, "why": f"banned tokens {bad}"}
                        break
                    r = B.compile_lean(text, path, timeout)
                    res = {"ok": r["ok"], "axioms": r["axioms"], "why": "ok" if r["ok"] else
                           ("; ".join(r["errors"]) or r["output_head"][:200]), "sha256": r["sha256"],
                           "lean_s": r["seconds"], "depth": d}
                    if r["ok"]:
                        break
            elif route == "C":
                c = lean_certificate(lm, cl, 5000, target)
                with open(path, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(c["full"])
                r = compile_lean(path, timeout)
                res = {"ok": r["ok"], "axioms": r["axioms"], "why": "ok" if r["ok"] else (r.get("out") or "")[:200],
                       "sha256": r.get("sha256"), "lean_s": r.get("sec")}
            else:
                raise Unsupported(f"unknown route {route}")
        except Exception as e:                                   # noqa: BLE001 -- recorded, never counted
            res = {"ok": False, "why": f"{type(e).__name__}: {str(e)[:200]}"}
        res.update(route=route, file=path.replace("\\", "/"), secs=round(time.time() - t0, 2))
        rec["tries"].append(res)
        if res["ok"] and res.get("axioms") is not None and set(res["axioms"]) <= ALLOWED:
            rec.update(ok=True, route=route, file=res["file"], sha256=res.get("sha256"), axioms=res["axioms"])
            break
    if not rec["ok"]:
        rec["why"] = "; ".join(f"{t['route']}: {str(t.get('why'))[:120]}" for t in rec["tries"]) or \
            f"no route for class {cls}"
    return rec


def route_examples(max_dev_id: int = 300):
    """Non-target (law text, program text, orientation, source) for the router: every row of
    handoff/data/clause_rows.json and clause_rows_patch.json (the certificate is for the STORED-FROM law: the row's
    law field is already in the program's orientation, so a 'dual' row certifies dual(field) through the opposite
    operation), the non-null entries of runs8/probe/triv_masks.json (none of them is a runs8/sets/dev.json law), and
    the builder's synthetic premise-free examples runs8/agents/austin-lean-a/examples.json."""
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    hand = os.path.join(os.path.dirname(here), "handoff", "data")
    out, seen = [], set()

    def add(law_text, prog, ori, src):
        key = (law_text, prog, ori)
        if key not in seen and not _firewalled(law_text):  # firewall classes are never certified here
            seen.add(key)
            out.append({"law": law_text, "program": prog, "orientation": ori, "src": src})
    for fn in ("clause_rows.json", "clause_rows_patch.json"):
        for r in json.load(open(os.path.join(hand, fn), encoding="utf-8")):
            L = parse_law(r["law"])
            if r.get("orientation") == "dual":
                add(show_law(dual(L)), r["program"], "dual", f"{fn}:{r.get('src')}")
            else:
                add(show_law(L), r["program"], "law", f"{fn}:{r.get('src')}")
    dev = json.load(open(os.path.join(here, "runs8", "sets", "dev.json"), encoding="utf-8"))["laws"]
    dev_texts = {show_law(parse_law(t)) for t in dev.values()}
    for k, v in json.load(open(os.path.join(here, "runs8", "probe", "triv_masks.json"), encoding="utf-8")).items():
        if v and show_law(parse_law(k)) not in dev_texts:
            add(show_law(parse_law(k)), v["program"], v.get("orientation", "law"), "triv_masks.json")
    exf = os.path.join(here, "runs8", "agents", "austin-lean-a", "examples.json")
    if os.path.exists(exf):
        for e in json.load(open(exf, encoding="utf-8")):
            add(e["law"], e["program"], "law", "austin-lean-a/examples.json:" + e["source"].split(":")[0])
    return out


def cmd_route(out_file: str, budget: float = 270.0, every: int = 1, offset: int = 0, timeout: int = 30,
              only_cls=None, per_shape: int = 0, shapes=None, b_depths=(1, 2), routes=None):
    """Resumable batch of certify_any over route_examples() (every k-th from offset); 2 Lean processes.
    only_cls / shapes restrict to program classes / prem_shape values; per_shape > 0 takes at most that many
    examples of each shape (first in file order)."""
    from concurrent.futures import ThreadPoolExecutor
    t0 = time.time()
    items = route_examples()[offset::every]
    done = set()
    if os.path.exists(out_file):
        for line in open(out_file, encoding="utf-8"):
            if line.strip():
                r = json.loads(line)
                done.add((r["law"], r["program"], r.get("req_orientation")))
    todo = [e for e in items if (e["law"], e["program"], e["orientation"]) not in done]
    if only_cls or per_shape or shapes:
        keep, count = [], {}
        for e in todo:
            law = parse_law(e["law"])
            lm = law if e["orientation"] == "law" else dual(law)
            try:
                cl = parse_program(e["program"], nvars(lm))
            except Exception:                                       # noqa: BLE001
                continue
            c = program_class(cl)
            sh = prem_shape(cl[0]) if c == "prem1" else c
            if only_cls and c not in only_cls:
                continue
            if shapes and sh not in shapes:
                continue
            if per_shape and count.get(sh, 0) >= per_shape:
                continue
            count[sh] = count.get(sh, 0) + 1
            keep.append(e)
        todo = keep
    lean_dir = os.path.join(os.path.dirname(out_file), "route_lean")

    def one(e):
        if time.time() - t0 > budget:
            return None
        r = certify_any(e["law"], e["program"], lean_dir, orientation=e["orientation"], timeout=timeout,
                        b_depths=b_depths, routes=routes)
        r.update(req_orientation=e["orientation"], src=e["src"], timeout=timeout, b_depths=list(b_depths),
                 forced_routes=list(routes) if routes else None)
        return r
    n = 0
    with ThreadPoolExecutor(max_workers=2) as ex, open(out_file, "a", encoding="utf-8") as fh:
        for r in ex.map(one, todo):
            if r is None:
                continue
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
            fh.flush()
            n += 1
    print(json.dumps({"items": len(items), "todo": len(todo), "written": n, "secs": round(time.time() - t0, 1)}))


def route_table(files) -> dict:
    """Counts per class / shape / route / source from route_*.jsonl files (last record per key wins); records of
    firewall classes (p8.common.firewall_keys, key comparison) are excluded and only counted."""
    last = {}
    for f in files:
        for line in open(f, encoding="utf-8"):
            if line.strip():
                r = json.loads(line)
                last[(r["law"], r["program"], r.get("req_orientation"))] = r
    allrows = list(last.values())
    rows = [r for r in allrows if not _firewalled(r["law"])]
    tab = {"n": len(rows), "ok": sum(r["ok"] for r in rows), "excluded_firewall_records": len(allrows) - len(rows),
           "by_shape": {}, "by_route": {}, "by_src": {}, "by_orientation": {}, "axioms": {}}
    for r in rows:
        for key, val in (("by_shape", r.get("shape", r.get("cls", "?"))), ("by_src", r.get("src", "?").split(":")[0]),
                         ("by_orientation", r.get("orientation", "?"))):
            d = tab[key].setdefault(val, {"n": 0, "ok": 0})
            d["n"] += 1
            d["ok"] += 1 if r["ok"] else 0
        if r["ok"]:
            tab["by_route"][r["route"]] = tab["by_route"].get(r["route"], 0) + 1
            ax = ",".join(r.get("axioms") or [])
            tab["axioms"][ax] = tab["axioms"].get(ax, 0) + 1
    return tab


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "verdicts":
        cmd_verdicts()
    elif cmd == "certs":
        a = [int(v) for v in sys.argv[2:]] + [40, 0, 1][len(sys.argv) - 2:]
        cmd_certs(a[0], a[1], a[2])
    elif cmd == "route":
        import argparse
        ap = argparse.ArgumentParser()
        ap.add_argument("cmd")
        ap.add_argument("--out", default=f"{OUT}/route_all.jsonl")
        ap.add_argument("--budget", type=float, default=270.0)
        ap.add_argument("--every", type=int, default=1)
        ap.add_argument("--offset", type=int, default=0)
        ap.add_argument("--timeout", type=int, default=30)
        ap.add_argument("--cls", nargs="*", default=None)
        ap.add_argument("--shapes", nargs="*", default=None)
        ap.add_argument("--per-shape", type=int, default=0)
        ap.add_argument("--b-depths", type=int, nargs="*", default=[1, 2])
        ap.add_argument("--routes", nargs="*", default=None, help="force these routes (comparison runs)")
        a = ap.parse_args()
        cmd_route(a.out, min(a.budget, 280.0), a.every, a.offset, a.timeout, a.cls, a.per_shape, a.shapes,
                  tuple(a.b_depths), tuple(a.routes) if a.routes else None)
    elif cmd == "table":
        import glob
        files = sorted(glob.glob(f"{OUT}/route_*.jsonl"))
        tab = route_table([f for f in files if "compare" not in f])
        tab["files"] = [f.replace("\\", "/") for f in files if "compare" not in f]
        tab["comparison_runs"] = {os.path.basename(f): route_table([f]) for f in files if "compare" in f}
        json.dump(tab, open(f"{OUT}/route_summary.json", "w", encoding="utf-8"), indent=1)
        print(json.dumps(tab, indent=1))
    else:
        print(__doc__)
