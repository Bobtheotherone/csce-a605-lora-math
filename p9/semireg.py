"""p9.semireg: finite-model search under an assumed SEMIREGULAR cyclic automorphism (agent-derived tool, 2026-12-02).

Carrier: fixed points 0..nf-1 (the designated constants, e.g. e=0) and k orbits of Z_m;
element nf + i*m + g is written (i, g).  Assumption: the shift h : (i,g) -> (i, g+h) (fixing the nf points) is an
automorphism of every function symbol of arity >= 1 and of every predicate of the theory.  Constants other than the
fixed ones are ordinary named elements (not equivariant).

Why this family: a minimal finite counterexample to "finite models are trivial" is simple and (conjecturally, for
these laws) quasiprimal, has no proper subalgebras, so every non-identity automorphism is fixed-point-free; any
automorphism of order m then gives exactly this structure (nf = 0, or nf = 1 when one idempotent is fixed).

Sound encoding:
  * variable sharing: "f(args) = v" is the SAME SAT variable as "f(h.args) = h.v" (so invariance is built in);
    for args made only of fixed points the value is forced to be a fixed point (m > 1);
  * each clause is grounded with its first variable restricted to orbit representatives (fixed points and (i,0)):
    with shared variables the ground clauses of s and h.s are literally identical, so this is pure de-duplication
    (not done for clauses containing a non-equivariant constant);
  * orbit-LNH symmetry breaking (see orbit_lnh) on the row of (0,0) over the columns "fixed points + orbit 0".
Every SAT answer is expanded to the full table and re-checked against the raw law in plain Python (law_ok).
A hit is a CANDIDATE only (rules A2/A7: independent check, Trace-Tree check, Lean certificate).

  python3 -m p9.semireg run THEORY.p --law "..." --const e=0 --nf 1 --k 2 --m 5 [--extra "c1;c2"] [--timeout 600]
  python3 -m p9.semireg sweep THEORY.p --law "..." --nf 0 --ks 1,2,3 --mmin 2 --mmax 30 --nmax 60 --workers 6 --out X
  python3 -m p9.semireg selftest
Human-written machinery (rule A1): Claude, lab agent, 2026-12-02.  No model weights.
"""
from __future__ import annotations

import argparse
import itertools
import json
import multiprocessing as mp
import sys
import time

from p9 import fmsat as F


class SEnc(F.Enc):
    def __init__(self, nf, k, m, symbols, consts, preds=None, group=None):
        """group: None (cyclic Z_m) or (mul, inv) tables of a group of order m with identity 0, acting on each
        orbit by LEFT multiplication: h.(i,g) = (i, h g)."""
        self.nf, self.k, self.m = nf, k, m
        if group is None:
            self.mul = [[(a + b) % m for b in range(m)] for a in range(m)]
            self.inv = [(-a) % m for a in range(m)]
        else:
            self.mul, self.inv = group
            assert len(self.mul) == m
        n = self.n = nf + k * m
        self.nv = 0
        self.clauses = []
        self.tab = {}
        self.ptab = {}
        self.consts = dict(consts)
        for c, v in self.consts.items():
            assert v < nf, f"fixed constant {c}={v} must be one of the {nf} fixed points"
        for name, ar in (preds or {}).items():
            self.ptab[name] = (ar, self.nv + 1)
            self.nv += n ** ar
        for name, ar in symbols.items():
            if ar == 0 and name in self.consts:
                continue
            base = self.nv + 1
            self.nv += n ** ar * n
            self.tab[name] = (ar, base)
            for args in itertools.product(range(n), repeat=ar):
                if ar > 0 and self.canon_h(args) != 0:
                    continue
                vs = [self.var(name, args, v) for v in range(n)]
                self.clauses.append(vs)
                for a, b in itertools.combinations(vs, 2):
                    self.clauses.append([-a, -b])
                if ar > 0 and m > 1 and all(a < nf for a in args):
                    for v in range(nf, n):
                        self.clauses.append([-self.var(name, args, v)])

    # group action ------------------------------------------------------------------------------------------------
    def act(self, h, x):
        if x < self.nf or h == 0:
            return x
        i, g = divmod(x - self.nf, self.m)
        return self.nf + i * self.m + self.mul[h][g]

    def canon_h(self, args):
        for a in args:
            if a >= self.nf:
                return self.inv[(a - self.nf) % self.m]
        return 0

    def var(self, name, args, v):
        ar, base = self.tab[name]
        if ar:
            h = self.canon_h(args)
            if h:
                args = tuple(self.act(h, a) for a in args)
                v = self.act(h, v)
        idx = 0
        for a in args:
            idx = idx * self.n + a
        return base + idx * self.n + v

    def pvar(self, name, args):
        ar, base = self.ptab[name]
        h = self.canon_h(args)
        if h:
            args = tuple(self.act(h, a) for a in args)
        idx = 0
        for a in args:
            idx = idx * self.n + a
        return base + idx

    def reps(self):
        return list(range(self.nf)) + [self.nf + i * self.m for i in range(self.k)]

    # grounding (fmsat.Enc.ground with the first variable restricted to representatives) -------------------------
    def ground(self, lits):
        n = self.n
        vars_ = []
        free_consts = []

        def cv(t):
            if t[0] == "VAR":
                if t[1] not in vars_:
                    vars_.append(t[1])
            else:
                if not t[1] and t[0] not in self.consts:
                    free_consts.append(t[0])
                for a in t[1]:
                    cv(a)
        for lit in lits:
            if lit[0] == "PRED":
                for a in lit[2][1]:
                    cv(a)
            else:
                cv(lit[1])
                cv(lit[2])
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
            fl_l = fl(l) if not (pos and l[0] != "VAR" and not (not l[1] and l[0] in self.consts)) else None
            if fl_l is None:
                args = tuple(fl(a) for a in l[1])
                flits.append(("ATOM", l[0], args, fl(r)))
            else:
                flits.append(("EQ", pos, fl_l, fl(r)))
        nsub = len(sub)
        ranges = [range(n)] * len(vars_)
        if vars_ and not free_consts and self.m > 1:
            ranges[0] = self.reps()
        seen = set()
        for vals in itertools.product(*ranges):
            env = dict(zip(vars_, vals))
            for svals in itertools.product(range(n), repeat=nsub):
                def val(x):
                    if x[0] == "V":
                        return env[x[1]]
                    if x[0] == "C":
                        return x[1]
                    return svals[x[1]]
                clause = []
                for kk, (fname, args) in enumerate(sub):
                    clause.append(-self.var(fname, tuple(val(a) for a in args), svals[kk]))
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
                        if (val(a) == val(b)) == pos:
                            sat = True
                            break
                if sat:
                    continue
                # tautology / duplicate removal (shared variables can make a clause contain x and -x)
                cs = set(clause)
                if any(-x in cs for x in cs):
                    continue
                key = tuple(sorted(cs))
                if key in seen:
                    continue
                seen.add(key)
                self.clauses.append(list(key))

    # symmetry breaking -------------------------------------------------------------------------------------------
    def orbit_lnh(self, mname="m"):
        """Row of r0 = (0,0) over the columns c_0..c_{T-1} = fixed points, then orbit 0 in order.  v_t = r0*c_t.
        Constraint: when orbit i >= 1 occurs for the first time among v_0..v_t, it occurs as (i, 0) and orbit i-1
        (if i >= 2) occurred before.  Sound: permute orbits 1..k-1 and RIGHT-multiply each of them by a group element
        ((i,g) -> (i, g c_i); both commute with the left action and fix orbit 0 and the fixed points) in order of
        first occurrence; columns are untouched.  (0 is the identity of the group.)"""
        k, m, nf = self.k, self.m, self.nf
        if k < 2 or mname not in self.tab:
            return
        r0 = nf
        cols = list(range(nf)) + [nf + g for g in range(m)]
        seen = {}
        for t in range(len(cols)):
            for i in range(1, k):
                self.nv += 1
                seen[(t, i)] = self.nv
        for t, c in enumerate(cols):
            for i in range(1, k):
                orb = [self.var(mname, (r0, c), nf + i * m + g) for g in range(m)]
                s = seen[(t, i)]
                # exact definition of seen
                for x in orb:
                    self.clauses.append([-x, s])
                if t > 0:
                    self.clauses.append([-seen[(t - 1, i)], s])
                    self.clauses.append([-s, seen[(t - 1, i)]] + orb)
                else:
                    self.clauses.append([-s] + orb)
                prev = seen.get((t - 1, i))
                for g, x in enumerate(orb):
                    if g:
                        self.clauses.append([-x] + ([prev] if prev else []))
                    if i >= 2:
                        cl = [-x]
                        if prev:
                            cl.append(prev)
                        if t > 0:
                            cl.append(seen[(t - 1, i - 1)])
                        self.clauses.append(cl)


def build(theory, nf, k, m, consts, extra, law=None, law_encode=False, group=None):
    cls = F.read_tptp(theory) if theory else []
    if law and law_encode:
        cls.append(("law", F.parse_clause(F.law_to_tptp(law))))
    for kk, e in enumerate(extra):
        cls.append((f"extra{kk}", F.parse_clause(e)))
    syms, preds = {}, {}
    F.collect_symbols(cls, syms, preds)
    syms.setdefault("m", 2)
    E = SEnc(nf, k, m, syms, consts, preds, group=group)
    for name, lits in cls:
        E.ground(lits)
    E.orbit_lnh()
    return E


def solve_one(spec):
    """spec: dict(theory, law, consts, nf, k, m, extra, timeout, law_encode, solver)"""
    from pysat.solvers import Solver
    t0 = time.time()
    grp = None
    if spec.get("group"):
        from p9 import groups as G
        grp = G.table(spec["group"])
        assert len(grp[0]) == spec["m"], (spec["group"], len(grp[0]), spec["m"])
    E = build(spec["theory"], spec["nf"], spec["k"], spec["m"], spec["consts"], spec["extra"], spec.get("law"),
              spec.get("law_encode", False), group=grp)
    tb = time.time() - t0
    rec = {"law": spec.get("law"), "theory": spec["theory"], "group": spec.get("group") or f"C{spec['m']}",
           "nf": spec["nf"], "k": spec["k"], "m": spec["m"],
           "n": E.n, "extra": spec["extra"], "vars": E.nv, "clauses": len(E.clauses), "build_s": round(tb, 1)}
    with Solver(name=spec.get("solver", "cadical195"), bootstrap_with=E.clauses) as s:
        # Time limit by conflict-budget chunks: a threading.Timer + interrupt() does NOT stop CaDiCaL in this pysat
        # build (measured 2026-12-02: a 10 s interrupt was still running at 300 s), so the wall clock is checked
        # between chunks of 50k conflicts (about 4 s each); learned clauses are kept across chunks.
        limit = spec.get("timeout", 600)
        t1 = time.time()
        while True:
            s.conf_budget(50000)
            r = s.solve_limited()
            if r is not None or time.time() - t1 > limit:
                break
        rec["conflicts"] = s.accum_stats().get("conflicts")
        rec["solve_s"] = round(time.time() - t0 - tb, 1)
        if r is None:
            rec["status"] = "TIMEOUT"
        elif r is False:
            rec["status"] = "UNSAT"
        else:
            model = set(x for x in s.get_model() if x > 0)
            n = E.n
            table = [[next(v for v in range(n) if E.var("m", (x, y), v) in model) for y in range(n)] for x in range(n)]
            rec["status"] = "SAT"
            rec["table"] = table
            if spec.get("law"):
                ok, cex = F.check_law(table, spec["law"])    # check_law returns (bool, counterexample)
                rec["law_ok"] = bool(ok)
                rec["law_cex"] = cex
    return rec


def selftest():
    """Known answers: cyclic Steiner triple systems exist for v = 7, 13, 15 and NOT for v = 9 (Heffter/Peltesohn);
    STS(9) = AG(2,3) has a fixed-point-free automorphism of order 3 (3 orbits); the core x*y = 2x - y of Z_{2m}
    has the semiregular automorphism x -> x + 2 with 2 orbits; Z_7 (loop, e = 0) has x -> 2x, semiregular of order 3
    on the 6 non-identity elements; Z_5 has no fixed-point-free automorphism of order 2 on 4 points with 2 orbits ...
    (x -> -x is one: SAT)."""
    sts = ["m(X,X) = X", "m(X,Y) = m(Y,X)", "m(X,m(X,Y)) = Y"]
    core = ["m(X,m(X,Y)) = Y", "m(X,X) = X", "m(m(X,Y),Z) = m(m(X,Z),m(Y,Z))"]
    grp = ["m(e,X) = X", "m(X,e) = X", "m(m(X,Y),Z) = m(X,m(Y,Z))", "m(X,Y) = m(Y,X)", "m(X,d(X,Y)) = Y"]
    tests = [("STS cyclic v=7", sts, {}, 0, 1, 7, "SAT"), ("STS cyclic v=9", sts, {}, 0, 1, 9, "UNSAT"),
             ("STS cyclic v=13", sts, {}, 0, 1, 13, "SAT"), ("STS cyclic v=15", sts, {}, 0, 1, 15, "SAT"),
             ("STS(9) Z3 x 3 orbits", sts, {}, 0, 3, 3, "SAT"), ("STS(7) involution fixing a line (3 pts)", sts, {}, 3, 2, 2, "SAT"),
             ("STS(7) involution fixing 1 point (Fano: impossible)", sts, {}, 1, 3, 2, "UNSAT"),
             ("core Z10, Z5 x 2 orbits", core, {}, 0, 2, 5, "SAT"),
             ("abelian group order 7, Z3 x 2 orbits", grp, {"e": 0}, 1, 2, 3, "SAT"),
             ("abelian group order 9, Z4 x 2 orbits", grp, {"e": 0}, 1, 2, 4, "SAT"),
             ("abelian group order 6, Z5 x 1 orbit", grp, {"e": 0}, 1, 1, 5, "UNSAT")]
    ok = True
    for name, ext, consts, nf, k, m, want in tests:
        r = solve_one({"theory": "", "law": None, "consts": consts, "nf": nf, "k": k, "m": m, "extra": ext,
                       "timeout": 120})
        good = r["status"] == want
        ok &= good
        print(f"{'ok ' if good else 'BAD'} {name}: n={r['n']} {r['status']} (want {want}) {r['solve_s']}s", flush=True)
    print("SELFTEST", "PASSED" if ok else "FAILED")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("theory", nargs="?", default="")
    ap.add_argument("--law", default="")
    ap.add_argument("--const", default="")
    ap.add_argument("--extra", default="")
    ap.add_argument("--nf", type=int, default=0)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--ks", default="1,2,3")
    ap.add_argument("--mmin", type=int, default=2)
    ap.add_argument("--mmax", type=int, default=20)
    ap.add_argument("--nmin", type=int, default=2)
    ap.add_argument("--nmax", type=int, default=60)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--law_encode", action="store_true")
    ap.add_argument("--out", default="/dev/null")
    a = ap.parse_args()
    if a.cmd == "selftest":
        selftest()
        return
    consts = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in a.const.split(",") if kv}
    extra = [x for x in a.extra.split(";") if x.strip()]
    base = {"theory": a.theory, "law": a.law or None, "consts": consts, "nf": a.nf, "extra": extra,
            "timeout": a.timeout, "law_encode": a.law_encode}
    out = open(a.out, "a")
    if a.cmd == "run":
        r = solve_one(dict(base, k=a.k, m=a.m))
        print(json.dumps({x: y for x, y in r.items() if x != "table"}), flush=True)
        out.write(json.dumps(r) + "\n")
        return
    if a.cmd == "sweep":
        specs = []
        for k in [int(x) for x in a.ks.split(",")]:
            for m in range(a.mmin, a.mmax + 1):
                n = a.nf + k * m
                if a.nmin <= n <= a.nmax:
                    specs.append(dict(base, k=k, m=m))
        specs.sort(key=lambda s: (s["nf"] + s["k"] * s["m"], -s["m"]))
        print(f"# {len(specs)} instances", flush=True)
        with mp.Pool(a.workers, maxtasksperchild=1) as pool:
            for r in pool.imap_unordered(solve_one, specs):
                line = {x: y for x, y in r.items() if x != "table"}
                print(json.dumps(line), flush=True)
                out.write(json.dumps(r) + "\n")
                out.flush()
                if r.get("law_ok"):
                    out.write(json.dumps({"FOUND": r}) + "\n")
                    out.flush()
        return


if __name__ == "__main__":
    main()
