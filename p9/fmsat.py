"""p9.fmsat: finite-model search by SAT for a TPTP cnf theory (one binary symbol m plus defined symbols), with
symmetry breaking on row 0 and parallel cube-and-conquer (agent-derived tool, 2026-12-02 ~19:50).

  * Every function symbol f of arity k (k = 0, 1, 2) gets a table F[args][v] with exactly-one per argument tuple.
    Constants listed in --const (e.g. "e=0") are fixed elements; other constants get a table too.
  * Every clause is grounded by FLATTENING: each non-variable subterm gets a value variable; size n^(#vars+#subterms).
  * Symmetry breaking (sound): element 0 is designated (the constant e if any); the row x -> 0*x is put in least-number
    canonical form  m(0,i) <= max(i, m(0,0..i-1)) + 1  (all elements > current max are interchangeable).
  * Cubes: canonical prefixes of row 0 (optionally filtered by unit facts); each worker builds the CNF once and solves
    cubes incrementally under assumptions (CaDiCaL 1.9.5 by default); a cube over its conflict budget is split by
    extending the prefix (then by row-1 cells).
  * A SAT answer is decoded and the ORIGINAL law is re-checked in pure Python before it is reported.
Output: JSONL records {"cube", "status": "UNSAT"|"SAT"|"SPLIT", "secs", ...}; a SAT record carries the table.

  python3 -m p9.fmsat run THEORY.p --n 10 --law "x = ((y*x)*x)*(z*(x*z))" --const e=0 --extra "m(e,e) = e"
         --workers 14 --prefix 4 --budget 3000000 --out runs9/fms/X.jsonl
Human-written machinery (rule A1): Claude, lab agent, 2026-12-02.  No model weights.
"""
from __future__ import annotations

import argparse
import itertools
import json
import multiprocessing as mp
import os
import re
import sys
import time

# ----------------------------------------------------------------------------------------------- parsing (TPTP cnf)
TOK = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_]*|!=|=|\(|\)|,|\||~)")


def tokenize(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        mt = TOK.match(s, i)
        if not mt:
            raise ValueError("bad token at " + s[i:i + 20])
        out.append(mt.group(1))
        i = mt.end()
    return out


def parse_term(toks, i):
    name = toks[i]
    i += 1
    if i < len(toks) and toks[i] == "(":
        args = []
        i += 1
        while True:
            a, i = parse_term(toks, i)
            args.append(a)
            if toks[i] == ",":
                i += 1
                continue
            assert toks[i] == ")"
            i += 1
            break
        return (name, tuple(args)), i
    if name[0].isupper():
        return ("VAR", name), i
    return (name, ()), i


def parse_clause(body):
    """'( a = b | c != d )' or 'a = b' -> list of (positive, lhs, rhs)"""
    toks = tokenize(body)
    if toks[0] == "(" and toks[-1] == ")":
        toks = toks[1:-1]
    lits, i = [], 0
    while i < len(toks):
        neg = False
        if toks[i] == "~":
            neg = True
            i += 1
        l, i = parse_term(toks, i)
        if i < len(toks) and toks[i] in ("=", "!="):
            op = toks[i]
            i += 1
            r, i = parse_term(toks, i)
            lits.append((op == "=", l, r))
        else:                                   # predicate atom
            lits.append(("PRED", not neg, l))
        if i < len(toks):
            assert toks[i] == "|", toks[i:]
            i += 1
    return lits


def read_tptp(path):
    txt = open(path).read()
    txt = re.sub(r"%.*", "", txt)
    out = []
    for mt in re.finditer(r"cnf\(\s*(\w+)\s*,\s*\w+\s*,(.*?)\)\.\s*(?=cnf\(|$)", txt, re.S):
        out.append((mt.group(1), parse_clause(mt.group(2).strip())))
    return out


def law_to_tptp(law):
    """'x = ((y*x)*x)*(z*(x*z))' -> clause body with m(...) and upper-case variables"""
    def conv(s):
        s = s.strip()
        depth, cut = 0, -1
        for k, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == "*" and depth == 0:
                cut = k
        if cut < 0:
            if s[0] == "(" and s[-1] == ")":
                return conv(s[1:-1])
            return s.upper()
        return f"m({conv(s[:cut])},{conv(s[cut + 1:])})"
    l, r = law.split("=", 1)
    return f"{conv(l)} = {conv(r)}"


# ----------------------------------------------------------------------------------------------- encoder
class Enc:
    def __init__(self, n, symbols, consts, preds=None):
        self.n = n
        self.nv = 0
        self.clauses = []
        self.tab = {}          # name -> (arity, base var)
        self.ptab = {}         # predicate name -> (arity, base var)
        self.consts = dict(consts)
        for name, ar in (preds or {}).items():
            self.ptab[name] = (ar, self.nv + 1)
            self.nv += n ** ar
        for name, ar in symbols.items():
            if ar == 0 and name in self.consts:
                continue
            base = self.nv + 1
            cnt = n ** ar * n
            self.nv += cnt
            self.tab[name] = (ar, base)
            for args in itertools.product(range(n), repeat=ar):
                vs = [self.var(name, args, v) for v in range(n)]
                self.clauses.append(vs)
                for a, b in itertools.combinations(vs, 2):
                    self.clauses.append([-a, -b])

    def var(self, name, args, v):
        ar, base = self.tab[name]
        idx = 0
        for a in args:
            idx = idx * self.n + a
        return base + idx * self.n + v

    def pvar(self, name, args):
        ar, base = self.ptab[name]
        idx = 0
        for a in args:
            idx = idx * self.n + a
        return base + idx

    def ground(self, lits):
        """lits: list of (pos, lhs, rhs) with variables; add all ground flattened clauses"""
        n = self.n
        # collect variables
        vars_ = []

        def cv(t):
            if t[0] == "VAR":
                if t[1] not in vars_:
                    vars_.append(t[1])
            else:
                for a in t[1]:
                    cv(a)
        for lit in lits:
            if lit[0] == "PRED":
                for a in lit[2][1]:
                    cv(a)
            else:
                cv(lit[1])
                cv(lit[2])
        # flatten: list subterms (compound or non-fixed constants) bottom-up; each gets a value slot
        sub = []

        def fl(t):
            if t[0] == "VAR":
                return ("V", t[1])
            if not t[1] and t[0] in self.consts:
                return ("C", self.consts[t[0]])
            args = tuple(fl(a) for a in t[1])
            key = (t[0], args)
            if key not in sub:
                sub.append(key)
            return ("S", sub.index(key))
        flits = []
        lits = [lt if lt[0] == "PRED" else ((lt[0], lt[2], lt[1]) if (lt[0] and lt[1][0] == "VAR" and lt[2][0] != "VAR"
                and lt[2][1]) else lt) for lt in lits]
        for lt in lits:
            if lt[0] == "PRED":
                flits.append(("PRED", lt[1], lt[2][0], tuple(fl(a) for a in lt[2][1])))
                continue
            pos, l, r = lt
            # positive literal with compound lhs: keep the TOP symbol of one side as the asserted atom
            fl_l = fl(l) if not (pos and l[0] != "VAR" and not (not l[1] and l[0] in self.consts)) else None
            if fl_l is None:
                # assert F(args_l) = value(r): flatten args of l and r, top of l is the atom
                args = tuple(fl(a) for a in l[1])
                flits.append(("ATOM", l[0], args, fl(r)))
            else:
                flits.append(("EQ", pos, fl_l, fl(r)))
        nsub = len(sub)
        # enumerate assignments of variables and subterm values
        for vals in itertools.product(range(n), repeat=len(vars_)):
            env = dict(zip(vars_, vals))
            for svals in itertools.product(range(n), repeat=nsub):
                def val(x):
                    if x[0] == "V":
                        return env[x[1]]
                    if x[0] == "C":
                        return x[1]
                    return svals[x[1]]
                clause = []
                # defining assumptions for each subterm
                for k, (fname, args) in enumerate(sub):
                    clause.append(-self.var(fname, tuple(val(a) for a in args), svals[k]))
                sat = False
                for fl_ in flits:
                    if fl_[0] == "PRED":
                        _, ppos, pname, pargs = fl_
                        pv = self.pvar(pname, tuple(val(a) for a in pargs))
                        clause.append(pv if ppos else -pv)
                        continue
                    if fl_[0] == "ATOM":
                        _, fname, args, rv = fl_
                        clause.append(self.var(fname, tuple(val(a) for a in args), val(rv)))
                    else:
                        _, pos, a, b = fl_
                        eq = val(a) == val(b)
                        if eq == pos:
                            sat = True
                            break
                if not sat:
                    self.clauses.append(clause)

    def lnh_row0(self, mname="m", R=0):
        """m(R,i) <= max(R, i, m(R,0..i-1)) + 1 (elements 0..R designated); order-encoded running max"""
        n = self.n
        # h[i][k]: max(i, m(0,0), ..., m(0,i-1)) >= k  (k = 1..n-1); it suffices to imply upwards
        h = {}
        for i in range(n):
            for k in range(1, n):
                self.nv += 1
                h[(i, k)] = self.nv
        for i in range(n):
            for k in range(1, n):
                # if k <= max(i, R) the max is >= k trivially
                if k <= max(i, R):
                    self.clauses.append([h[(i, k)]])
                # h[i][k] -> h[i][k-1]
                if k > 1:
                    self.clauses.append([-h[(i, k)], h[(i, k - 1)]])
                # h[i][k] -> (k <= i) or h[i-1][k] or m(0,i-1) >= k
                if k > max(i, R):
                    c = [-h[(i, k)]]
                    if i > 0:
                        c.append(h[(i - 1, k)])
                        c += [self.var(mname, (R, i - 1), v) for v in range(k, n)]
                    self.clauses.append(c)
        # m(0,i) = v (v >= 2) requires max >= v-1
        for i in range(n):
            for v in range(2, n):
                self.clauses.append([-self.var(mname, (R, i), v), h[(i, v - 1)]])
        return h


def collect_symbols(clauses, acc, preds):
    def go(t):
        if t[0] == "VAR":
            return
        acc[t[0]] = len(t[1])
        for a in t[1]:
            go(a)
    for _, lits in clauses:
        for lit in lits:
            if lit[0] == "PRED":
                preds[lit[2][0]] = len(lit[2][1])
                for a in lit[2][1]:
                    go(a)
            else:
                go(lit[1])
                go(lit[2])


LNH_ROW = int(os.environ.get("FMSAT_ROW", "0"))


def build(theory, n, consts, extra, law, law_encode=False):
    cls = read_tptp(theory) if theory else []
    if law and law_encode:
        cls.append(("law", parse_clause(law_to_tptp(law))))
    for k, e in enumerate(extra):
        cls.append((f"extra{k}", parse_clause(e)))
    syms, preds = {}, {}
    collect_symbols(cls, syms, preds)
    syms.setdefault("m", 2)
    E = Enc(n, syms, consts, preds)
    for name, lits in cls:
        E.ground(lits)
    E.lnh_row0(R=LNH_ROW)
    return E, cls


# ----------------------------------------------------------------------------------------------- law check
def parse_law_py(law):
    def conv(s):
        s = s.strip()
        depth, cut = 0, -1
        for k, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == "*" and depth == 0:
                cut = k
        if cut < 0:
            if s[0] == "(" and s[-1] == ")":
                return conv(s[1:-1])
            return s
        return (conv(s[:cut]), conv(s[cut + 1:]))
    l, r = law.split("=", 1)
    return conv(l), conv(r)


def check_law(table, law):
    n = len(table)
    L, R = parse_law_py(law)
    vs = sorted({c for c in law if c.isalpha()})

    def ev(t, env):
        if isinstance(t, str):
            return env[t]
        return table[ev(t[0], env)][ev(t[1], env)]
    for vals in itertools.product(range(n), repeat=len(vs)):
        env = dict(zip(vs, vals))
        if ev(L, env) != ev(R, env):
            return False, env
    return True, None


# ----------------------------------------------------------------------------------------------- cubes
def canon_prefixes(n, k, forbid):
    """row-R prefixes (m(R,0), ..., m(R,k-1)) in least-number form (R = FMSAT_ROW); forbid(i, v) drops value v at i"""
    out = []
    R = LNH_ROW

    def rec(i, mx, pre):
        if i == k:
            out.append(tuple(pre))
            return
        top = min(n - 1, max(mx, i, R) + 1)
        for v in range(0, top + 1):
            if forbid(i, v):
                continue
            rec(i + 1, max(mx, v, i), pre + [v])
    rec(0, R, [])
    return out


_W = {}


def _winit(args):
    from pysat.solvers import Solver
    theory, n, consts, extra, law, solver, law_encode = args
    E, _ = build(theory, n, consts, extra, law, law_encode)
    s = Solver(name=solver, bootstrap_with=E.clauses)
    _W.update(E=E, s=s, law=law)


def _wsolve(task):
    cube, budget = task
    E, s = _W["E"], _W["s"]
    assum = [E.var("m", (LNH_ROW, i), v) for i, v in enumerate(cube)]
    t0 = time.time()
    s.conf_budget(budget)
    r = s.solve_limited(assumptions=assum)
    dt = time.time() - t0
    if r is None:
        return {"cube": list(cube), "status": "SPLIT", "secs": round(dt, 2)}
    if r is False:
        return {"cube": list(cube), "status": "UNSAT", "secs": round(dt, 2)}
    model = set(x for x in s.get_model() if x > 0)
    n = E.n
    table = [[next(v for v in range(n) if E.var("m", (a, b), v) in model) for b in range(n)] for a in range(n)]
    ok, cex = check_law(table, _W["law"]) if _W["law"] else (None, None)
    return {"cube": list(cube), "status": "SAT", "secs": round(dt, 2), "table": table, "law_ok": ok}


def run(a):
    consts = dict(kv.split("=") for kv in a.const.split(",") if kv)
    consts = {k: int(v) for k, v in consts.items()}
    extra = [x for x in a.extra.split(";") if x.strip()]
    t0 = time.time()
    E, cls = build(a.theory, a.n, consts, extra, a.law, a.law_encode)
    hdr = {"n": a.n, "theory": a.theory, "law": a.law, "consts": consts, "extra": extra, "vars": E.nv,
           "clauses": len(E.clauses), "build_secs": round(time.time() - t0, 1)}
    out = open(a.out, "a")
    out.write(json.dumps({"header": hdr}) + "\n")
    out.flush()
    print(json.dumps(hdr), flush=True)
    forbid_rows = set()
    for f in a.forbid0.split(","):
        if f.strip():
            forbid_rows.add(f.strip())

    def forbid(i, v):
        if "self" in forbid_rows and v == i:
            return True
        if "zero" in forbid_rows and v == 0:
            return True
        if "self_except0" in forbid_rows and v == i and i != 0:
            return True
        if "zero_except0" in forbid_rows and v == 0 and i != 0:
            return True
        return False
    cubes = canon_prefixes(a.n, a.prefix, forbid)
    if "e_idem" in forbid_rows:
        cubes = [c for c in cubes if c[0] == 0]
    print(f"# {len(cubes)} cubes of prefix {a.prefix}", flush=True)
    pool = mp.Pool(a.workers, initializer=_winit,
                   initargs=((a.theory, a.n, consts, extra, a.law, a.solver, a.law_encode),))
    pending = [(c, a.budget) for c in cubes]
    stats = {"UNSAT": 0, "SAT": 0, "SPLIT": 0}
    while pending:
        nxt = []
        for res in pool.imap_unordered(_wsolve, pending):
            stats[res["status"]] += 1
            out.write(json.dumps(res) + "\n")
            out.flush()
            if res["status"] == "SAT":
                print("SAT", json.dumps(res), flush=True)
                if res.get("law_ok"):
                    out.write(json.dumps({"FOUND": res}) + "\n")
                    out.flush()
                    if a.stop_on_sat:
                        pool.terminate()
                        return
            if res["status"] == "SPLIT":
                c = tuple(res["cube"])
                if len(c) < a.n:
                    i = len(c)
                    mx = max([i - 1, LNH_ROW] + list(c))
                    top = min(a.n - 1, max(mx, i) + 1)
                    for v in range(0, top + 1):
                        if not forbid(i, v):
                            nxt.append((c + (v,), a.budget))
                else:
                    nxt.append((c, a.budget * 4))
        pending = nxt
        print(f"# round done: {stats}, {len(pending)} split cubes next, {time.time()-t0:.0f}s", flush=True)
    out.write(json.dumps({"done": stats, "secs": round(time.time() - t0, 1)}) + "\n")
    out.close()
    pool.terminate()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("theory", nargs="?", default="")
    ap.add_argument("--n", type=int, default=6)
    ap.add_argument("--law", default="")
    ap.add_argument("--const", default="")
    ap.add_argument("--extra", default="")
    ap.add_argument("--forbid0", default="")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--prefix", type=int, default=3)
    ap.add_argument("--budget", type=int, default=2000000)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="/dev/null")
    ap.add_argument("--stop_on_sat", action="store_true")
    ap.add_argument("--law_encode", action="store_true", help="also encode the raw law (default: law used only to check)")
    a = ap.parse_args()
    if a.cmd == "run":
        run(a)
    elif a.cmd == "count":
        consts = {k: int(v) for k, v in (kv.split("=") for kv in a.const.split(",") if kv)}
        extra = [x for x in a.extra.split(";") if x.strip()]
        t0 = time.time()
        E, cls = build(a.theory, a.n, consts, extra, a.law, a.law_encode)
        print(json.dumps({"vars": E.nv, "clauses": len(E.clauses), "secs": round(time.time() - t0, 1),
                          "symbols": {k: v[0] for k, v in E.tab.items()}}))


if __name__ == "__main__":
    main()
