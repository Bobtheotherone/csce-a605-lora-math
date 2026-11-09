"""Phase 6 channel C3: a binary operation on the integers Z given by one Presburger expression in x, y.

DSL (validated on the Python AST): integer literals |c| <= 99; names x, y; + and -; multiplication only by a literal;
// and % only by a positive literal (floor division / non-negative remainder, as in Python and SMT-LIB for a positive
divisor); abs(e), min(a, b), max(a, b); comparisons < <= > >= == != ; and / or / not; conditional (a if c else b).
At most 80 AST nodes.  This is the family of the ETP's published integer models (e.g. x*y = 2x - floor(y/2),
translation-invariant x*y = x + f(y - x) with f = -sgn).

Certification of "the law holds in (Z, op)":
  screen  : numpy evaluation on a fixed per-law sample of integer tuples (graded score = violation rate);
  prove   : z3 decides the negated law over Z (linear integer arithmetic with constant div/mod): UNSAT = proof;
  certify : Lean 4 statement + `split_ifs <;> omega` proof (vetting stage).
(Z, op) has more than one element, so a proved law has a NONTRIVIAL model.
"""
from __future__ import annotations

import ast
import hashlib

import numpy as np

MAXC = 99
MAX_NODES = 80
FUNCS = {"abs": 1, "min": 2, "max": 2}
_CMP = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}


class DSLError(ValueError):
    pass


def _const_value(n):
    if isinstance(n, ast.Constant) and type(n.value) is int:
        return n.value
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub) and isinstance(n.operand, ast.Constant) \
            and type(n.operand.value) is int:
        return -n.operand.value
    return None


def _typ(n, count):
    count[0] += 1
    if count[0] > MAX_NODES:
        raise DSLError("too large")
    if isinstance(n, ast.Constant):
        if type(n.value) is int and abs(n.value) <= MAXC:
            return "int"
        raise DSLError("bad constant")
    if isinstance(n, ast.Name):
        if n.id in ("x", "y"):
            return "int"
        raise DSLError(f"bad name {n.id}")
    if isinstance(n, ast.BinOp):
        if isinstance(n.op, (ast.Add, ast.Sub)):
            if _typ(n.left, count) == "int" and _typ(n.right, count) == "int":
                return "int"
            raise DSLError("arith on bool")
        if isinstance(n.op, ast.Mult):
            cl, cr = _const_value(n.left), _const_value(n.right)
            if cl is None and cr is None:
                raise DSLError("nonlinear product")
            if _typ(n.left, count) == "int" and _typ(n.right, count) == "int":
                return "int"
            raise DSLError("bad product")
        if isinstance(n.op, (ast.FloorDiv, ast.Mod)):
            c = _const_value(n.right)
            if c is None or c <= 0 or c > MAXC:
                raise DSLError("divisor must be a positive literal")
            count[0] += 1
            if _typ(n.left, count) == "int":
                return "int"
            raise DSLError("bad division")
        raise DSLError(f"operator {type(n.op).__name__}")
    if isinstance(n, ast.UnaryOp):
        if isinstance(n.op, ast.USub):
            if _typ(n.operand, count) == "int":
                return "int"
        elif isinstance(n.op, ast.Not):
            if _typ(n.operand, count) == "bool":
                return "bool"
        raise DSLError("bad unary")
    if isinstance(n, ast.Call):
        if not isinstance(n.func, ast.Name) or n.func.id not in FUNCS or n.keywords \
                or len(n.args) != FUNCS[n.func.id]:
            raise DSLError("bad call")
        if all(_typ(a, count) == "int" for a in n.args):
            return "int"
        raise DSLError("bad call args")
    if isinstance(n, ast.IfExp):
        if _typ(n.test, count) != "bool":
            raise DSLError("condition not boolean")
        if _typ(n.body, count) == "int" and _typ(n.orelse, count) == "int":
            return "int"
        raise DSLError("branches not int")
    if isinstance(n, ast.Compare):
        if len(n.ops) != 1 or type(n.ops[0]) not in _CMP:
            raise DSLError("chained comparison")
        if _typ(n.left, count) == "int" and _typ(n.comparators[0], count) == "int":
            return "bool"
        raise DSLError("bad comparison")
    if isinstance(n, ast.BoolOp):
        if all(_typ(v, count) == "bool" for v in n.values):
            return "bool"
        raise DSLError("bad boolean op")
    raise DSLError(f"node {type(n).__name__}")


def clean_text(text: str) -> str:
    s = (text or "").strip().split("\n")[0].strip()
    if s.startswith("op(") and "=" in s:
        i = s.index(")")
        rest = s[i + 1:].lstrip()
        if rest.startswith("=") and not rest.startswith("=="):
            s = rest[1:]
    s = s.strip().rstrip(";").strip()
    if s.startswith("return "):
        s = s[7:]
    if "#" in s:
        s = s.split("#", 1)[0].strip()
    return s


def parse_op(text: str):
    """Expression text (optionally 'op(x, y) = ...') -> validated AST.  Raises DSLError."""
    s = clean_text(text)
    if not s or len(s) > 400:
        raise DSLError("empty or too long")
    try:
        tree = ast.parse(s, mode="eval").body
    except (SyntaxError, ValueError, RecursionError) as e:
        raise DSLError(f"syntax: {e}") from None
    if _typ(tree, [0]) != "int":
        raise DSLError("not an integer expression")
    return tree


def canon(tree) -> str:
    return ast.unparse(tree)


# ---------------------------------------------------------------- numpy evaluation
_BIG = 2 ** 50


def _np(n, X, Y):
    if isinstance(n, ast.Constant):
        return np.int64(n.value)
    if isinstance(n, ast.Name):
        return X if n.id == "x" else Y
    if isinstance(n, ast.BinOp):
        a = _np(n.left, X, Y)
        if isinstance(n.op, ast.FloorDiv):
            return np.floor_divide(a, np.int64(_const_value(n.right)))
        if isinstance(n.op, ast.Mod):
            return np.mod(a, np.int64(_const_value(n.right)))
        b = _np(n.right, X, Y)
        if isinstance(n.op, ast.Add):
            return a + b
        if isinstance(n.op, ast.Sub):
            return a - b
        return a * b
    if isinstance(n, ast.UnaryOp):
        v = _np(n.operand, X, Y)
        return -v if isinstance(n.op, ast.USub) else np.logical_not(v)
    if isinstance(n, ast.Call):
        args = [_np(a, X, Y) for a in n.args]
        if n.func.id == "abs":
            return np.abs(args[0])
        return np.minimum(*args) if n.func.id == "min" else np.maximum(*args)
    if isinstance(n, ast.IfExp):
        return np.where(_np(n.test, X, Y), _np(n.body, X, Y), _np(n.orelse, X, Y))
    if isinstance(n, ast.Compare):
        a, b = _np(n.left, X, Y), _np(n.comparators[0], X, Y)
        o = type(n.ops[0])
        return {ast.Lt: np.less, ast.LtE: np.less_equal, ast.Gt: np.greater, ast.GtE: np.greater_equal,
                ast.Eq: np.equal, ast.NotEq: np.not_equal}[o](a, b)
    if isinstance(n, ast.BoolOp):
        vals = [_np(v, X, Y) for v in n.values]
        f = np.logical_and if isinstance(n.op, ast.And) else np.logical_or
        out = vals[0]
        for v in vals[1:]:
            out = f(out, v)
        return out
    raise DSLError("eval")


def op_np(tree, X, Y):
    with np.errstate(over="ignore"):
        r = _np(tree, X, Y)
    return np.broadcast_to(np.asarray(r, dtype=np.int64), np.broadcast(X, Y).shape)


def sample(nvars: int, key: str):
    """Fixed per-law sample: the full grid [-4, 4]^k, 3000 tuples in [-100, 100]^k, 500 in [-10^6, 10^6]^k."""
    g = np.array(np.meshgrid(*[np.arange(-4, 5)] * nvars, indexing="ij")).reshape(nvars, -1)
    seed = int(hashlib.sha256(("int6|" + key).encode()).hexdigest()[:8], 16)
    rng = np.random.default_rng(seed)
    a = rng.integers(-100, 101, size=(nvars, 3000))
    b = rng.integers(-10 ** 6, 10 ** 6 + 1, size=(nvars, 500))
    return np.concatenate([g, a, b], axis=1).astype(np.int64)


def _term_np(t, tree, V, cache):
    if isinstance(t, int):
        return V[t]
    k = id(t)
    if k in cache:
        return cache[k]
    a = _term_np(t[0], tree, V, cache)
    b = _term_np(t[1], tree, V, cache)
    r = op_np(tree, a, b)
    cache[k] = r
    return r


def violation_rate(law, tree, V) -> float:
    """Fraction of sample tuples (columns of V) on which the law fails (overflowed tuples count as failures)."""
    try:
        cache: dict = {}
        lhs = _term_np(law[0], tree, V, cache)
        rhs = _term_np(law[1], tree, V, cache)
    except (DSLError, ValueError, OverflowError, ZeroDivisionError):
        return 1.0
    bad = (lhs != rhs) | (np.abs(lhs) > _BIG) | (np.abs(rhs) > _BIG)
    return float(bad.mean())


# ---------------------------------------------------------------- z3 proof
def _z3(n, x, y, z3):
    if isinstance(n, ast.Constant):
        return z3.IntVal(n.value)
    if isinstance(n, ast.Name):
        return x if n.id == "x" else y
    if isinstance(n, ast.BinOp):
        a = _z3(n.left, x, y, z3)
        if isinstance(n.op, ast.FloorDiv):
            return a / z3.IntVal(_const_value(n.right))
        if isinstance(n.op, ast.Mod):
            return a % z3.IntVal(_const_value(n.right))
        b = _z3(n.right, x, y, z3)
        if isinstance(n.op, ast.Add):
            return a + b
        if isinstance(n.op, ast.Sub):
            return a - b
        return a * b
    if isinstance(n, ast.UnaryOp):
        v = _z3(n.operand, x, y, z3)
        return -v if isinstance(n.op, ast.USub) else z3.Not(v)
    if isinstance(n, ast.Call):
        args = [_z3(a, x, y, z3) for a in n.args]
        if n.func.id == "abs":
            return z3.If(args[0] >= 0, args[0], -args[0])
        if n.func.id == "min":
            return z3.If(args[0] <= args[1], args[0], args[1])
        return z3.If(args[0] >= args[1], args[0], args[1])
    if isinstance(n, ast.IfExp):
        return z3.If(_z3(n.test, x, y, z3), _z3(n.body, x, y, z3), _z3(n.orelse, x, y, z3))
    if isinstance(n, ast.Compare):
        a, b = _z3(n.left, x, y, z3), _z3(n.comparators[0], x, y, z3)
        o = type(n.ops[0])
        return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b, ast.Eq: a == b,
                ast.NotEq: a != b}[o]
    if isinstance(n, ast.BoolOp):
        vals = [_z3(v, x, y, z3) for v in n.values]
        return z3.And(*vals) if isinstance(n.op, ast.And) else z3.Or(*vals)
    raise DSLError("z3")


def prove(law, tree, timeout_ms: int = 30_000):
    """('proved', None) | ('refuted', counterexample dict) | ('unknown', reason).  Exact over all of Z."""
    import z3
    nv = 1 + max(_maxvar(law[0]), _maxvar(law[1]))
    vs = [z3.Int(f"v{i}") for i in range(nv)]

    def term(t, memo):
        if isinstance(t, int):
            return vs[t]
        k = id(t)
        if k not in memo:
            memo[k] = _z3(tree, term(t[0], memo), term(t[1], memo), z3)
        return memo[k]
    memo: dict = {}
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(term(law[0], memo) != term(law[1], memo))
    r = s.check()
    if r == z3.unsat:
        return "proved", None
    if r == z3.sat:
        m = s.model()
        return "refuted", {str(v): m.eval(v, model_completion=True).as_long() for v in vs}
    return "unknown", s.reason_unknown()


def _maxvar(t):
    return t if isinstance(t, int) else max(_maxvar(t[0]), _maxvar(t[1]))


# ---------------------------------------------------------------- Lean 4 statement
def _lean(n) -> str:
    if isinstance(n, ast.Constant):
        return f"({n.value} : Int)" if n.value < 0 else str(n.value)
    if isinstance(n, ast.Name):
        return n.id
    if isinstance(n, ast.BinOp):
        sym = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "/", ast.Mod: "%"}[type(n.op)]
        return f"({_lean(n.left)} {sym} {_lean(n.right)})"
    if isinstance(n, ast.UnaryOp):
        return f"(-{_lean(n.operand)})" if isinstance(n.op, ast.USub) else f"(¬ {_lean(n.operand)})"
    if isinstance(n, ast.Call):
        a = [_lean(v) for v in n.args]
        if n.func.id == "abs":
            return f"(if {a[0]} < 0 then -{a[0]} else {a[0]})"
        if n.func.id == "min":
            return f"(if {a[0]} ≤ {a[1]} then {a[0]} else {a[1]})"
        return f"(if {a[0]} ≥ {a[1]} then {a[0]} else {a[1]})"
    if isinstance(n, ast.IfExp):
        return f"(if {_lean(n.test)} then {_lean(n.body)} else {_lean(n.orelse)})"
    if isinstance(n, ast.Compare):
        sym = {ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥", ast.Eq: "=", ast.NotEq: "≠"}[type(n.ops[0])]
        return f"({_lean(n.left)} {sym} {_lean(n.comparators[0])})"
    if isinstance(n, ast.BoolOp):
        sym = " ∧ " if isinstance(n.op, ast.And) else " ∨ "
        return "(" + sym.join(_lean(v) for v in n.values) + ")"
    raise DSLError("lean")


def lean_file(law, tree, name: str) -> str:
    nv = 1 + max(_maxvar(law[0]), _maxvar(law[1]))
    names = "xyzwuv"[:nv]

    def t(u):
        return names[u] if isinstance(u, int) else f"(op {t(u[0])} {t(u[1])})"
    return (f"import Mathlib.Tactic\n\n/-- {name}: an operation on ℤ (machine-proposed). -/\n"
            f"def op (x y : Int) : Int := {_lean(tree)}\n\n"
            f"theorem {name}_holds : ∀ {' '.join(names)} : Int, {t(law[0])} = {t(law[1])} := by\n"
            f"  intro {' '.join(names)}\n  simp only [op]\n  split_ifs <;> omega\n\n"
            f"/-- the carrier ℤ has two distinct elements, so the model is nontrivial -/\n"
            f"theorem {name}_nontrivial : (0 : Int) ≠ 1 := by decide\n")
