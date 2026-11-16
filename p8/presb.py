"""p8/presb.py -- Presburger magmas: piecewise-linear operations on the integers (Austin side).

A model is  M = Int  with an operation given by a first-match list of pieces

    op(x, y) = R1 if G1 else R2 if G2 else ... else Rk

  guard  G = conjunction of atoms
      ('mod', a, b, c, m, r)   (a*x + b*y + c) % m == r      (m >= 2, 0 <= r < m)
      ('le',  a, b, c)         a*x + b*y + c <= 0
      ('eq',  a, b, c)         a*x + b*y + c == 0
  result R = (a, b, c, d)      (a*x + b*y + c) // d          (d >= 1, floor division)

With positive constant divisors Python's // and %, z3's div and mod on Int and Lean's Int / and %
(Int.ediv, Int.emod) agree, so the same op is evaluated three ways:
  * pretest:  exact Python integers on a box (BOUNDED: never an entailment, rule A2/I5),
  * z3_check: the universally quantified law over unbounded Ints ('unknown' counts as failure),
  * lean_cert: a core-only Lean 4 file proving ALPS's Problem.AustinGoal with `unfold; omega`.
Every structure of Z has two distinct elements, so nontriviality is free (0 != 1).

Human-written machinery (credit, rule A1): the family, the templates and the search are general and
were fixed without looking at any target law.  Nothing in this file was run on a target.

    python -m p8.presb --laws control --families digit2 --out runs8/agents/presburger/x.json
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import subprocess
import sys
import time

from protected.phase5 import terms5 as T

LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
OPNAME = "presbOp"


# ------------------------------------------------------------------ text emitters (Python / Lean) ---
def _n(k: int) -> str:
    return str(k) if k >= 0 else f"({k})"


def lin_txt(a: int, b: int, c: int, X: str = "x", Y: str = "y") -> str:
    parts = []
    if a:
        parts.append(X if a == 1 else f"{_n(a)} * {X}")
    if b:
        parts.append(Y if b == 1 else f"{_n(b)} * {Y}")
    if c or not parts:
        parts.append(_n(c))
    return " + ".join(parts)


def res_txt(res, lean: bool) -> str:
    a, b, c, d = res
    if d == 1:
        return lin_txt(a, b, c)
    return f"({lin_txt(a, b, c)}) {'/' if lean else '//'} {d}"


def atom_txt(at, lean: bool) -> str:
    eq = "=" if lean else "=="
    if at[0] == "mod":
        _, a, b, c, m, r = at
        return f"({lin_txt(a, b, c)}) % {m} {eq} {r}"
    if at[0] == "le":
        return f"{lin_txt(*at[1:])} {'≤' if lean else '<='} 0"
    if at[0] == "eq":
        return f"{lin_txt(*at[1:])} {eq} 0"
    raise ValueError(f"unknown atom {at!r}")


def guard_txt(g, lean: bool) -> str:
    return (" ∧ " if lean else " and ").join(atom_txt(a, lean) for a in g)


def check_op(op) -> None:
    """Shape check; raises ValueError.  The last piece must be the unguarded default."""
    if not op or op[-1][0] is not None:
        raise ValueError("last piece must have guard None")
    for g, res in op:
        if g is not None:
            if not g:
                raise ValueError("empty guard")
            for at in g:
                if at[0] == "mod" and not (at[4] >= 2 and 0 <= at[5] < at[4]):
                    raise ValueError(f"bad mod atom {at!r}")
                atom_txt(at, False)
        if len(res) != 4 or res[3] < 1:
            raise ValueError(f"bad result {res!r}")


def op_py_src(op) -> str:
    s = res_txt(op[-1][1], False)
    for g, res in reversed(op[:-1]):
        s = f"({res_txt(res, False)} if {guard_txt(g, False)} else {s})"
    return "lambda x, y: " + s


def op_fn(op):
    return eval(op_py_src(op), {"__builtins__": {}})


def op_lean(op, name: str = OPNAME) -> str:
    s = res_txt(op[-1][1], True)
    for g, res in reversed(op[:-1]):
        s = f"if {guard_txt(g, True)} then {res_txt(res, True)} else {s}"
    return f"def {name} (x y : Int) : Int :=\n  {s}\n"


def op_show(op) -> str:
    return op_py_src(op)[len("lambda x, y: "):]


# ----------------------------------------------------------------------------------------- laws ---
def law_vars(law) -> list:
    vs = T.var_list(law[0])
    return T.var_list(law[1], vs)


def _term_src(t) -> str:
    return f"v{t}" if T.is_var(t) else f"f({_term_src(t[0])}, {_term_src(t[1])})"


def law_fn(law):
    """Compiled  (f, *values in law_vars order) -> bool."""
    vs = law_vars(law)
    src = f"lambda f, {', '.join(f'v{v}' for v in vs)}: {_term_src(law[0])} == {_term_src(law[1])}"
    return eval(src, {"__builtins__": {}})


def box_points(k: int, seed: int = 0, n_rand: int = 24, radius: int = 12, cube=(-1, 0, 1, 2),
               nat: bool = False) -> list:
    """Random points of [-radius, radius]^k first (they refute fastest), then a small cube."""
    rng = random.Random(seed)
    lo = 0 if nat else -radius
    pts = [tuple(rng.randint(lo, radius) for _ in range(k)) for _ in range(n_rand)]
    cb = [c for c in cube if c >= 0] if nat else list(cube)
    pts += list(itertools.product(cb, repeat=k))
    return pts


def pretest(f, lf, pts) -> bool:
    """BOUNDED check: the law holds at every point of pts."""
    for p in pts:
        if not lf(f, *p):
            return False
    return True


# ------------------------------------------------------------------------------------------- z3 ---
def _z3_lin(a, b, c, X, Y):
    return a * X + b * Y + c


def op_z3(op):
    import z3

    def atom(at, X, Y):
        if at[0] == "mod":
            return _z3_lin(at[1], at[2], at[3], X, Y) % at[4] == at[5]
        if at[0] == "le":
            return _z3_lin(at[1], at[2], at[3], X, Y) <= 0
        return _z3_lin(at[1], at[2], at[3], X, Y) == 0

    def res(r, X, Y):
        e = _z3_lin(r[0], r[1], r[2], X, Y)
        return e if r[3] == 1 else e / r[3]          # Int '/' is z3's div (floor for d > 0)

    def f(X, Y):
        e = res(op[-1][1], X, Y)
        for g, r in reversed(op[:-1]):
            cond = z3.And(*[atom(a, X, Y) for a in g]) if len(g) > 1 else atom(g[0], X, Y)
            e = z3.If(cond, res(r, X, Y), e)
        return e
    return f


def z3_check(op, law, timeout_ms: int = 5000, embed=None) -> dict:
    """Decide  forall vars in Int: law[op].  status: 'valid' | 'invalid' | 'unknown'.
    embed=(m, r): the RELATIVISED law, variables ranging over m*Z + r only (not a model check)."""
    import z3
    vs = law_vars(law)
    V = {v: z3.Int(f"v{v}") for v in vs}
    W = {v: (V[v] if embed is None else embed[0] * V[v] + embed[1]) for v in vs}
    f = op_z3(op)

    def ev(t):
        return W[t] if T.is_var(t) else f(ev(t[0]), ev(t[1]))

    s = z3.Solver()
    s.set("timeout", int(timeout_ms))
    s.add(ev(law[0]) != ev(law[1]))
    t0 = time.time()
    r = str(s.check())
    out = {"status": {"unsat": "valid", "sat": "invalid"}.get(r, "unknown"),
           "seconds": round(time.time() - t0, 3)}
    if r == "sat":
        m = s.model()
        out["counterexample"] = [m.eval(V[v], model_completion=True).as_long() for v in vs]
    return out


# ----------------------------------------------------------------------------------------- Lean ---
def alps_text(law) -> str:
    return T.show_law(law).replace("*", " ◇ ")


def _lean_term(t) -> str:
    return T.NAMES[t] if T.is_var(t) else f"(op {_lean_term(t[0])} {_lean_term(t[1])})"


def problem_header(law) -> tuple:
    """(header text, source).  ALPS's own generator when it imports, else a local copy of it."""
    try:
        p = os.path.join(LAB, "external", "ALPS", "judge")
        if p not in sys.path:
            sys.path.insert(0, p)
        import answer_spec                                       # noqa: E402
        return answer_spec.problem_header(alps_text(law)), "ALPS answer_spec.problem_header"
    except Exception as e:                                        # pragma: no cover
        vs = " ".join(T.NAMES[v] for v in law_vars(law))
        body = f"{_lean_term(law[0])} = {_lean_term(law[1])}"
        return (f"namespace Problem\n\ndef Law {{M : Type}} (op : M → M → M) : Prop :=\n"
                f"  ∀ {vs} : M, {body}\n\ndef AustinGoal : Prop :=\n"
                f"  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op\n\n"
                f"def TrivialGoal : Prop :=\n"
                f"  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b\n\nend Problem\n",
                f"local copy ({type(e).__name__})")


FOOTER = ("\n-- GENERATED. Forces `solution` to have exactly the type we asked for.\n"
          "example : Problem.AustinGoal := solution\n\n#print axioms solution\n")


def lean_body(op, law, variant: str = "direct") -> str:
    """The submission body (what ALPS's judge receives).  variant 'direct': unfold + omega on the
    nested if-then-else; 'split': case split first, then omega on each branch."""
    vs = " ".join(T.NAMES[v] for v in law_vars(law))
    tac = {"direct": f"    unfold {OPNAME}\n    omega",
           "split": f"    unfold {OPNAME}\n    repeat' split\n    all_goals omega"}[variant]
    return (f"-- Presburger magma on Int, generated by p8/presb.py (variant {variant})\n"
            f"-- op(x, y) = {op_show(op)}\n"
            + op_lean(op)
            + f"\ntheorem solution : Problem.AustinGoal :=\n"
              f"  ⟨Int, {OPNAME}, ⟨0, 1, by decide⟩, by\n"
              f"    unfold Problem.Law\n    intro {vs}\n{tac}⟩\n")


def lean_file(op, law, variant: str = "direct") -> str:
    return problem_header(law)[0] + "\n" + lean_body(op, law, variant) + FOOTER


STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean_compile(path: str, timeout: int = 100) -> dict:
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + [path], capture_output=True, text=True, timeout=timeout,
                           encoding="utf-8", errors="replace")
        out = (r.stdout or "") + (r.stderr or "")
        rc = r.returncode
    except subprocess.TimeoutExpired:
        return {"ok": False, "why": f"timeout {timeout}s", "seconds": round(time.time() - t0, 1)}
    axioms = None
    for ln in out.splitlines():
        if "'solution' depends on axioms:" in ln:
            axioms = sorted(a.strip() for a in ln.split("[", 1)[1].rstrip("] ").split(",") if a.strip())
        elif "'solution' does not depend on any axioms" in ln:
            axioms = []
    ok = (rc == 0 and "error" not in out and "sorry" not in out and axioms is not None
          and set(axioms) <= STD_AXIOMS)
    src = open(path, encoding="utf-8").read()
    return {"ok": ok, "returncode": rc, "axioms": axioms, "seconds": round(time.time() - t0, 1),
            "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
            "output_head": out[:600]}


def certify(op, law, out_dir: str, name: str, variants=("direct", "split")) -> dict:
    """Write and compile the Lean certificate; first variant that the kernel accepts wins."""
    os.makedirs(out_dir, exist_ok=True)
    last = {}
    for v in variants:
        path = os.path.join(out_dir, f"{name}_{v}.lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(lean_file(op, law, v))
        last = lean_compile(path)
        last.update({"path": path.replace("\\", "/"), "variant": v})
        if last["ok"]:
            return last
    return last


# ------------------------------------------------------------------------------------ templates ---
def digit_actions(m: int) -> list:
    """Push one base-m digit, pop one, or keep: on x or on y."""
    acts = []
    for a, b in ((1, 0), (0, 1)):
        acts += [(m * a, m * b, d, 1) for d in range(m)]      # push digit d
        acts.append((a, b, 0, m))                              # pop
        acts.append((a, b, 0, 1))                              # keep
    return acts


def digit_op(m: int, table: dict) -> tuple:
    """table: (r, s) -> result for x % m == r and y % m == s (all m*m cells)."""
    cells = [(r, s) for r in range(m) for s in range(m)]
    pieces = [((("mod", 1, 0, 0, m, r), ("mod", 0, 1, 0, m, s)), table[(r, s)]) for r, s in cells[:-1]]
    pieces.append((None, table[cells[-1]]))
    return tuple(pieces)


def one_residue_op(m: int, on_y: bool, results) -> tuple:
    at = (lambda r: ("mod", 0, 1, 0, m, r)) if on_y else (lambda r: ("mod", 1, 0, 0, m, r))
    pieces = [((at(r),), results[r]) for r in range(m - 1)]
    pieces.append((None, results[m - 1]))
    return tuple(pieces)


GUARDS = [("mod", 1, 0, 0, 2, 0), ("mod", 0, 1, 0, 2, 0), ("mod", 1, 1, 0, 2, 0),
          ("mod", 1, 0, 0, 3, 0), ("mod", 0, 1, 0, 3, 0),
          ("le", 1, 0, 0), ("le", 0, 1, 0), ("le", 1, -1, 0), ("le", -1, 1, 0), ("le", 1, 1, 0),
          ("eq", 1, -1, 0), ("eq", 1, 0, 0), ("eq", 0, 1, 0)]
RESULTS = ([(a, b, c, 1) for a in (-1, 0, 1, 2) for b in (-1, 0, 1, 2) for c in (-1, 0, 1)]
           + [(1, 0, 0, 2), (0, 1, 0, 2), (1, 1, 0, 2), (1, 0, 0, 3), (0, 1, 0, 3)])

WIDE2 = (digit_actions(2)
         + [(1, 0, 1, 1), (1, 0, -1, 1), (0, 1, 1, 1), (0, 1, -1, 1), (0, 0, 0, 1), (0, 0, 1, 1),
            (1, 1, 0, 1), (1, -1, 0, 1), (-1, 1, 0, 1), (1, 1, 0, 2), (-1, 0, 0, 1), (0, -1, 0, 1)])

FAMILIES = ("digit2", "digit3x", "digit3y", "digit3", "two", "three", "digit2w", "digit4x", "digit4y")


def family(name: str, seed: int = 0, n_rand: int = 20000):
    """Iterator of ops.  digit2 / digit3x / digit3y / two are exhaustive; digit3 / three are
    seeded random samples of size n_rand."""
    rng = random.Random(f"{name}|{seed}")
    if name == "digit2":
        acts = digit_actions(2)
        cells = [(r, s) for r in range(2) for s in range(2)]
        for ch in itertools.product(acts, repeat=4):
            yield digit_op(2, dict(zip(cells, ch)))
    elif name == "digit2w":                       # 2 x 2 residue table, 20 results per cell
        cells = [(r, s) for r in range(2) for s in range(2)]
        for ch in itertools.product(WIDE2, repeat=4):
            yield digit_op(2, dict(zip(cells, ch)))
    elif name in ("digit3x", "digit3y", "digit4x", "digit4y"):
        m = int(name[5])
        acts = digit_actions(m)
        for ch in itertools.product(acts, repeat=m):
            yield one_residue_op(m, name.endswith("y"), ch)
    elif name == "digit3":
        acts = digit_actions(3)
        cells = [(r, s) for r in range(3) for s in range(3)]
        for _ in range(n_rand):
            yield digit_op(3, {c: rng.choice(acts) for c in cells})
    elif name == "two":
        for g in GUARDS:
            for r1 in RESULTS:
                for r2 in RESULTS:
                    if r1 != r2:
                        yield (((g,), r1), (None, r2))
    elif name == "three":
        for _ in range(n_rand):
            g1, g2 = rng.sample(GUARDS, 2)
            yield (((g1,), rng.choice(RESULTS)), ((g2,), rng.choice(RESULTS)), (None, rng.choice(RESULTS)))
    else:
        raise ValueError(f"unknown family {name!r}")


def has_pop_or_order(op) -> bool:
    """False = every guard is a congruence and no result divides.  Such an op is compatible with
    reduction modulo N (any multiple of its moduli), so Z/N is a finite model of every law it
    satisfies: it can never be a model of a law without nontrivial finite models."""
    for g, res in op:
        if res[3] != 1:
            return True
        if g is not None and any(a[0] != "mod" for a in g):
            return True
    return False


# --------------------------------------------------------------------------------------- search ---
def search(laws: dict, families, out_dir: str, seed: int = 0, n_rand: int = 20000,
           time_limit: float = 95.0, z3_timeout_ms: int = 5000, max_hits_per_law: int = 3,
           embed=None, max_z3: int = 10 ** 9) -> dict:
    """laws: id -> law text.  Three stages: 32-point pretest, 300 random + cube pretest, z3; a
    z3-valid op is a hit and gets a Lean certificate (at most max_hits_per_law per law).
    embed=(m, r): DIAGNOSTIC mode, the law is only required for variables in m*Z + r (the
    'honest generators'); its hits are not models and get no certificate."""
    t0 = time.time()
    parsed = {k: T.parse_law(v) for k, v in laws.items()}
    lfs, pts1, pts2 = {}, {}, {}
    n_z3 = 0
    for k, law in parsed.items():
        nv = len(law_vars(law))
        lfs[k] = law_fn(law)
        pts1[k] = box_points(nv, seed=seed, n_rand=24, radius=12, cube=(0, 1))
        pts2[k] = box_points(nv, seed=seed + 1, n_rand=300, radius=60, cube=(-2, -1, 0, 1, 2))
        if embed is not None:
            pts1[k] = [tuple(embed[0] * c + embed[1] for c in p) for p in pts1[k]]
            pts2[k] = [tuple(embed[0] * c + embed[1] for c in p) for p in pts2[k]]
    stats = {fam: {k: {"ops": 0, "pass1": 0, "pass2": 0, "z3_valid": 0, "z3_invalid": 0,
                       "z3_unknown": 0} for k in laws} for fam in families}
    hits, near, done, truncated = [], [], {}, False
    for fam in families:
        n = 0
        for op in family(fam, seed=seed, n_rand=n_rand):
            if time.time() - t0 > time_limit:
                truncated = True
                break
            n += 1
            f = op_fn(op)
            for k in laws:
                st = stats[fam][k]
                st["ops"] += 1
                if not pretest(f, lfs[k], pts1[k]):
                    continue
                st["pass1"] += 1
                if not pretest(f, lfs[k], pts2[k]):
                    continue
                st["pass2"] += 1
                if n_z3 >= max_z3:
                    continue
                n_z3 += 1
                z = z3_check(op, parsed[k], z3_timeout_ms, embed)
                st["z3_" + z["status"]] += 1
                rec = {"law_id": k, "law": laws[k], "family": fam, "op": op, "op_text": op_show(op),
                       "z3": z, "pop_or_order": has_pop_or_order(op)}
                if z["status"] == "valid":
                    if embed is None and \
                            sum(1 for h in hits if h["law_id"] == k and "lean" in h) < max_hits_per_law:
                        rec["lean"] = certify(op, parsed[k], os.path.join(out_dir, "certs"),
                                              f"{k}_{fam}_{st['z3_valid']}")
                    hits.append(rec)
                else:
                    near.append(rec)
        done[fam] = n
        if truncated:
            break
    return {"laws": laws, "families": list(families), "seed": seed, "n_rand": n_rand,
            "embed": embed, "z3_calls": n_z3,
            "ops_done": done, "truncated": truncated, "seconds": round(time.time() - t0, 1),
            "stats": stats, "hits": hits, "pretest_passed_z3_rejected": near[:200]}


# ----------------------------------------------------------------------------------------- data ---
CONTROL_LAWS = {"C0": "x = (x*y)*z", "C1": "x = (y*x)*x", "C2": "x = y*(z*x)"}


def load_laws(which: str, n: int = 20) -> dict:
    """Non-target laws only: 'known10' (KNOWN_AUSTIN_10), 'masks' (first n development laws with a
    certified mask program in runs8/probe/triv_masks.json, never a dev.json id >= L0300), 'control'."""
    if which == "control":
        return dict(CONTROL_LAWS)
    if which == "known10":
        from protected.phase5.record5 import KNOWN_AUSTIN_10
        return {f"E{k}": v for k, v in KNOWN_AUSTIN_10.items()}
    if which == "masks":
        m = json.load(open(os.path.join(LAB, "runs8", "probe", "triv_masks.json"), encoding="utf-8"))
        dev = json.load(open(os.path.join(LAB, "runs8", "sets", "dev.json"), encoding="utf-8"))["laws"]
        banned = {v for k, v in dev.items() if int(k[1:]) >= 300}
        out = {}
        for law, prog in m.items():
            if prog and law not in banned:
                out[f"M{len(out):02d}"] = law
                if len(out) >= n:
                    break
        return out
    raise ValueError(which)


def summarize(res: dict) -> str:
    lines = [f"families {res['families']}  ops_done {res['ops_done']}  truncated {res['truncated']}  "
             f"{res['seconds']} s", f"{'law':8s} {'family':8s} {'ops':>7s} {'pass1':>6s} {'pass2':>6s} "
             f"{'z3ok':>5s} {'z3no':>5s} {'z3?':>4s}"]
    for fam, per in res["stats"].items():
        for k, st in per.items():
            lines.append(f"{k:8s} {fam:8s} {st['ops']:7d} {st['pass1']:6d} {st['pass2']:6d} "
                         f"{st['z3_valid']:5d} {st['z3_invalid']:5d} {st['z3_unknown']:4d}")
    lines.append(f"hits {len(res['hits'])}  lean-certified "
                 f"{sum(1 for h in res['hits'] if h.get('lean', {}).get('ok'))}")
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--laws", default="control", choices=("control", "known10", "masks"))
    ap.add_argument("--n", type=int, default=20)
    ap.add_argument("--families", default="digit2")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--n-rand", type=int, default=20000)
    ap.add_argument("--time-limit", type=float, default=95.0)
    ap.add_argument("--out", required=True)
    ap.add_argument("--embed", default="", help="m,r: diagnostic, variables range over m*Z + r only")
    ap.add_argument("--max-z3", type=int, default=10 ** 9)
    a = ap.parse_args(argv)
    laws = load_laws(a.laws, a.n)
    embed = tuple(int(c) for c in a.embed.split(",")) if a.embed else None
    res = search(laws, a.families.split(","), os.path.dirname(os.path.abspath(a.out)), seed=a.seed,
                 n_rand=a.n_rand, time_limit=a.time_limit, embed=embed, max_z3=a.max_z3)
    res["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
    with open(a.out, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1, ensure_ascii=False)
    print(summarize(res))
    print("wrote", a.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
