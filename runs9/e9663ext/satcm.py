"""SAT search for countermodels of the E9663 extension lemma (same semantics as gen_ext3.py, or gen_ext2.py with --plain).
Domain 0..n-1; w = n-1; old = 0..n-2 (junk elements are irrelevant); the birth order lt is WLOG the natural order
(lt only occurs positively, in wf, so it can be extended to a total order and the elements relabelled).
Finds an old structure S satisfying every invariant such that the new structure S' (step on the undefined pair (a,b))
violates at least one of the selected conjectures.
  python3 satcm.py N [--plain] [--only closed law ...] [--out MODEL.txt] [--add-forbid PATTERNFILE]
The model is written in a Vampire-FMB-like text format readable by stepeval3.py / patmine.py.
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

args = sys.argv[1:]
n = int(args[0]); PLAIN = "--plain" in args
def opt(name):
    if name not in args: return []
    i = args.index(name) + 1; r = []
    while i < len(args) and not args[i].startswith("--"): r.append(args[i]); i += 1
    return r
ONLY = opt("--only"); OUT = (opt("--out") or [None])[0]; NOSWAP = "--no-noswap" not in args and not PLAIN; CODESEP = "--codesep" in args; PPI = "--pp" in args
D = range(n); w = n - 1; OLD = range(n - 1)
TRUE, FALSE = "T", "F"

clauses = []; nv = [0]; names = {}
def new(name=None):
    nv[0] += 1
    if name is not None: names[nv[0]] = name
    return nv[0]
def neg(l): return FALSE if l == TRUE else TRUE if l == FALSE else -l
def add(cl):
    out = []
    for l in cl:
        if l == TRUE: return
        if l == FALSE: continue
        out.append(l)
    clauses.append(out)
def AND(lits):
    lits = [l for l in lits if l != TRUE]
    if any(l == FALSE for l in lits): return FALSE
    if not lits: return TRUE
    if len(lits) == 1: return lits[0]
    v = new()
    for l in lits: add([-v, l])
    add([v] + [-l for l in lits])
    return v
def OR(lits):
    lits = [l for l in lits if l != FALSE]
    if any(l == TRUE for l in lits): return TRUE
    if not lits: return FALSE
    if len(lits) == 1: return lits[0]
    v = new()
    for l in lits: add([v, -l])
    add([-v] + lits)
    return v

# ---------------- S: product P, births Bt, step constants A, B (one-hot)
P = {(x, y, z): new(("p", x, y, z)) for x in OLD for y in OLD for z in OLD}
Bt = {(x, y): new(("bt", x, y)) for x in OLD for y in OLD}
A = {i: new(("a", i)) for i in OLD}; Bc = {i: new(("b", i)) for i in OLD}
for grp in (A, Bc):
    for cl in CardEnc.equals(lits=list(grp.values()), bound=1, top_id=nv[0], encoding=EncType.pairwise).clauses: add(cl)
def p0(x, y, z): return P.get((x, y, z), FALSE)
for x in OLD:
    for y in OLD:
        for z1, z2 in itertools.combinations(OLD, 2): add([-P[(x, y, z1)], -P[(x, y, z2)]])       # fun
        add([-Bt[(x, y)]] + [P[(x, y, z)] for z in OLD])                                          # bthp
BTH = {(x, y, z): AND([Bt[(x, y)], P[(x, y, z)]]) for x in OLD for y in OLD for z in OLD}
def bth0(x, y, z): return BTH.get((x, y, z), FALSE)
for (x, y, z), l in BTH.items():
    if not (x < z and y < z): add([neg(l)])                                                        # wf (natural order)
for z in OLD:                                                                                      # bthinj
    for (x1, y1), (x2, y2) in itertools.combinations([(x, y) for x in OLD for y in OLD], 2):
        add([neg(BTH[(x1, y1, z)]), neg(BTH[(x2, y2, z)])])
for i in OLD:
    for j in OLD:
        for v in OLD: add([-A[i], -Bc[j], -P[(i, j, v)]])                                          # s_undef


def derived(pr, bth, plain):
    """relations of a structure given product literal function pr(x,y,z) and birth literal function bth(x,y,z)"""
    R = {}
    R["rt"] = {(s, c): OR([pr(r, s, c) for r in D]) for s in D for c in D}
    R["up"] = {(s, c): OR([AND([pr(c, x, q), pr(x, q, s)]) for x in D for q in D]) for s in D for c in D}
    R["rtp"] = {(s, c): (R["rt"][(s, c)] if plain else OR([R["rt"][(s, c)], R["up"][(s, c)]])) for s in D for c in D}
    R["fv"] = {(s, x, f): OR([AND([pr(x, s, p), pr(x, p, f)]) for p in D]) for s in D for x in D for f in D}
    R["fin"] = {(s, f): OR([R["fv"][(s, x, f)] for x in D]) for s in D for f in D}
    R["code"] = {(s, t): OR([AND([bth(c, f, t), R["rtp"][(s, c)], R["fin"][(s, f)]]) for c in D for f in D]) for s in D for t in D}
    R["def"] = {(x, y): OR([pr(x, y, z) for z in D]) for x in D for y in D}
    return R


def inv_violations(pr, bth, old, R):
    """dict name -> list of (literal) whose truth means a violation witness (disjunction)."""
    V = {}
    V["fun"] = [AND([pr(x, y, z1), pr(x, y, z2)]) for x in D for y in D for z1, z2 in itertools.combinations(D, 2)]
    V["dom"] = [AND([pr(x, y, z), neg(AND([old(x), old(y), old(z)]))]) for x in D for y in D for z in D]
    V["bthp"] = [AND([bth(x, y, z), neg(pr(x, y, z))]) for x in D for y in D for z in D]
    V["dec"] = [AND([pr(a, b, v), neg(bth(a, b, v)),
                     neg(OR([AND([bth(c, f, b), R["rtp"][(a, c)], R["fv"][(a, v, f)]]) for c in D for f in D]))])
                for a in D for b in D for v in D]
    V["nolate"] = [AND([bth(a, b, v), R["code"][(a, b)]]) for a in D for b in D for v in D]
    V["closed"] = [AND([R["code"][(s, t)], old(s), neg(R["def"][(s, t)])]) for s in D for t in D]
    V["inj"] = [AND([R["fv"][(s, x1, f)], R["fv"][(s, x2, f)]]) for s in D for f in D for x1, x2 in itertools.combinations(D, 2)]
    V["nolfp"] = [pr(r, s, s) for r in D for s in D]
    V["codebirth"] = [AND([R["rtp"][(y, c)], R["fin"][(y, f)], pr(c, f, v), neg(bth(c, f, v))]) for y in D for c in D for f in D for v in D]
    V["noidem"] = [pr(x, x, x) for x in D]
    V["nosemi"] = [AND([pr(y, x, q), pr(x, q, y)]) for x in D for y in D for q in D]
    V["noxxx"] = [AND([pr(x, x, q), pr(x, q, x)]) for x in D for q in D]
    if NOSWAP:
        V["noswap"] = [AND([pr(x, s_, q), pr(x, q, s_)]) for x in D for s_ in D for q in D]
    if CODESEP:
        V["codesep"] = [AND([R["code"][(s_, t)], R["rtp"][(s_, t)]]) for s_ in D for t in D]
    return V


def pp_violations(pr, R, old):
    """pending-pair invariants pp_samex / pp_sameq (round g7) as violation witnesses."""
    V = {}
    pend = {(a_, b_): AND([old(a_), old(b_), neg(R["def"][(a_, b_)])]) for a_ in D for b_ in D}
    yyp = lambda a_, b_, y, x: AND([old(y), R["rtp"][(y, a_)], R["fv"][(y, x, b_)]])
    Z = {(a_, b_, x): OR([yyp(a_, b_, y, x) for y in D]) for a_ in D for b_ in D for x in D}
    V["pp_samex"] = [AND([pend[(a_, b_)], Z[(a_, b_, x1)], Z[(a_, b_, x2)]])
                     for a_ in D for b_ in D for x1, x2 in itertools.combinations(D, 2)]
    ZQ = {(a_, b_, q): OR([AND([yyp(a_, b_, y, x), pr(x, y, q)]) for y in D for x in D]) for a_ in D for b_ in D for q in D}
    V["pp_sameq"] = [AND([pend[(a_, b_)], ZQ[(a_, b_, q1)], ZQ[(a_, b_, q2)]])
                     for a_ in D for b_ in D for q1, q2 in itertools.combinations(D, 2)]
    return V


# S relations and invariants (hard)
RS = derived(p0, bth0, PLAIN)
old0 = lambda x: TRUE if x in OLD else FALSE
VS = inv_violations(p0, bth0, old0, RS)
if PPI: VS.update(pp_violations(p0, RS, old0))
CORE = "--core" in args
SELS = {}
for name, lits in VS.items():
    if CORE:
        SELS[name] = new(("sel", name))
        for l in lits: add([-SELS[name], neg(l)])
    else:
        for l in lits: add([neg(l)])

# ---------------- the step
def atA(fun):  # literal  "fun(a)" for one-hot a
    return OR([AND([A[i], fun(i)]) for i in OLD])
YY = {y: AND([atA(lambda i: RS["rtp"][(y, i)]), OR([AND([Bc[j], RS["fin"][(y, j)]]) for j in OLD])]) for y in OLD}
X1 = {(y, x): AND([YY[y], OR([AND([Bc[j], RS["fv"][(y, x, j)]]) for j in OLD])]) for y in OLD for x in OLD}
def p1(x, y, z):
    if x in OLD and y in OLD and z in OLD: return P[(x, y, z)]
    if z == w and x in OLD and y in OLD: return AND([A[x], Bc[y]])
    if y == w and x in OLD and z in OLD: return X1[(x, z)]
    return FALSE
P1 = {(x, y, z): p1(x, y, z) for x in D for y in D for z in D}
pr1 = lambda x, y, z: P1[(x, y, z)]
rtw = {c: OR([OR([pr1(r, w, c) for r in D])] + ([] if PLAIN else [OR([AND([pr1(c, x, q), pr1(x, q, w)]) for x in D for q in D])])) for c in D}
fvw = {(x, f): OR([AND([pr1(x, w, p), pr1(x, p, f)]) for p in D]) for x in D for f in D}
L2 = {(u, x): OR([AND([rtw[c], fvw[(x, f)], pr1(c, f, u)]) for c in D for f in D]) for u in D for x in D}
def p2(x, y, z):
    if x == w: return OR([P1[(x, y, z)], L2[(y, z)]])
    return P1[(x, y, z)]
P2 = {(x, y, z): p2(x, y, z) for x in D for y in D for z in D}
pr2 = lambda x, y, z: P2[(x, y, z)]
bth2 = lambda x, y, z: OR([bth0(x, y, z), AND([A[x], Bc[y]]) if (x in OLD and y in OLD and z == w) else FALSE])
old2 = lambda x: TRUE
R2 = derived(pr2, bth2, PLAIN)
V2 = inv_violations(pr2, bth2, old2, R2)
if PPI: V2.update(pp_violations(pr2, R2, old2))
# extra conjectures
# law instance (x,y,z) complete: c = z*y (rt), f = x*(x*y) (fv), u = c*f  =>  y*u = x
V2["law"] = [AND([R2["rt"][(y, c)], R2["fv"][(y, x, f)], pr2(c, f, u), neg(pr2(y, u, x))]) for x in D for y in D for c in D for f in D for u in D]
if not PLAIN:
    V2["vlaw"] = [AND([R2["up"][(s, y)], R2["fv"][(s, x, f)], pr2(y, f, t), neg(pr2(s, t, x))]) for s in D for y in D for x in D for f in D for t in D]
# step lemmas (statements about S and the step, not invariants): level-2 sources have the E2 shape
Pab = {c: OR([AND([A[i], Bc[j], P[(c, i, j)]]) for i in OLD for j in OLD]) for c in OLD}
V2["lx_rt"] = [AND([X1[(y1, c)], X1[(y2, x2)], P[(y2, x2, f)], P[(c, f, u)]])
               for y1 in OLD for c in OLD for y2 in OLD for x2 in OLD if x2 != c for f in OLD for u in OLD]
V2["lx_up"] = [AND([Pab[c], X1[(y2, x2)], P[(y2, x2, f)], P[(c, f, u)]])
               for c in OLD for y2 in OLD for x2 in OLD if x2 != c for f in OLD for u in OLD]
V2["lx_fww"] = [OR([AND([A[i], Bc[j], X1[(i, j)]]) for i in OLD for j in OLD])]
atA_ = lambda fn: OR([AND([A[i], fn(i)]) for i in OLD])
atB_ = lambda fn: OR([AND([Bc[j], fn(j)]) for j in OLD])
UY = {(y, xy, q, u): AND([X1[(y, xy)], P[(y, xy, q)], P[(xy, q, u)]]) for y in OLD for xy in OLD for q in OLD for u in OLD}
V2["lm_M5"] = [atA_(lambda i: YY[i])]
V2["lm_M1"] = [atB_(lambda j: YY[j])]
V2["lm_M2"] = [AND([X1[(y, xy)], UY[(y2, xy2, q, xy)]]) for y in OLD for xy in OLD for y2 in OLD for xy2 in OLD for q in OLD]
V2["lm_M7"] = [AND([UY[(y, xy, q, u)], YY[u]]) for y in OLD for xy in OLD for q in OLD for u in OLD]
V2["lm_R2"] = [AND([atA_(lambda i: atB_(lambda j: P[(i, sx, j)])), YY[y], RS["rtp"][(sx, y)]]) for sx in OLD for y in OLD]
V2["lm_M3"] = [AND([UY[(y, xy, q, u)], P[(u, y, sx)], UY[(y2, xy2, q2, u2)], RS["fin"][(sx, u2)]])
               for y in OLD for xy in OLD for q in OLD for u in OLD for sx in OLD for y2 in OLD for xy2 in OLD for q2 in OLD for u2 in OLD
               if True] if n <= 0 else None
if V2["lm_M3"] is None:
    UU = {u2: OR([UY[(y2, xy2, q2, u2)] for y2 in OLD for xy2 in OLD for q2 in OLD]) for u2 in OLD}   # u2 is some u_y'
    V2["lm_M3"] = [AND([UY[(y, xy, q, u)], P[(u, y, sx)], UU[u2], RS["fin"][(sx, u2)]])
                   for y in OLD for xy in OLD for q in OLD for u in OLD for sx in OLD for u2 in OLD]
# pure S-lemmas (no step): probes of what the invariants imply
V2["ls_fself"] = [RS["fin"][(s_, s_)] for s_ in OLD]                                  # s in F(s)
V2["ls_swap"] = [AND([P[(x, b_, q)], P[(x, q, b_)]]) for x in OLD for b_ in OLD for q in OLD]   # L_x swaps b, q
# further step lemmas (hand analysis of the preservation proofs)
V2["lm_ubirth"] = [AND([UY[(y, xy, q, u)], neg(Bt[(xy, q)])]) for y in OLD for xy in OLD for q in OLD for u in OLD]
V2["lm_injw"] = [AND([X1[(y, xy)], X1[(y2, xy2)], P[(y, xy, f)], P[(y2, xy2, f)]])
                 for y in OLD for y2 in OLD if y < y2 for xy in OLD for xy2 in OLD for f in OLD]
UYu = {(y, u): OR([UY[(y, xy, q, u)] for xy in OLD for q in OLD]) for y in OLD for u in OLD}
V2["lm_uinj"] = [AND([UYu[(y, u)], UYu[(y2, u)]]) for y in OLD for y2 in OLD if y < y2 for u in OLD]
V2["lm_ub"] = [AND([UYu[(y, u)], atB_(lambda j: RS["fin"][(j, u)])]) for y in OLD for u in OLD]
aRw = OR([atA_(lambda i: X1[(y1, i)]) for y1 in OLD] + [atA_(lambda i: atB_(lambda j: P[(i, i, j)]))])
bFw = OR([AND([X1[(y, xy)], atB_(lambda j: P[(y, xy, j)])]) for y in OLD for xy in OLD])
V2["lm_ww"] = [AND([aRw, bFw])]
V2["lm_corner"] = [AND([UYu[(y, u)], P[(u, y, sx)], atA_(lambda i: atB_(lambda j: P[(i, sx, j)]))]) for y in OLD for u in OLD for sx in OLD]
LEMMAS = ("lx_rt", "lx_up", "lx_fww", "lm_M5", "lm_M1", "lm_M2", "lm_M7", "lm_R2", "lm_M3", "ls_fself", "ls_swap",
          "lm_ubirth", "lm_injw", "lm_uinj", "lm_ub", "lm_ww", "lm_corner")
sel = [k for k in V2 if (k in ONLY if ONLY else k not in LEMMAS)]
add([OR(V2[k]) for k in sel])
t0 = time.time()
print(f"n={n} plain={PLAIN} conjectures={sel} vars={nv[0]} clauses={len(clauses)}", flush=True)
with Cadical153(bootstrap_with=clauses) as S:
    if CORE:
        names_ = list(SELS)
        ok = S.solve(assumptions=[SELS[k] for k in names_])
        if not ok:
            core = set(S.get_core() or [])
            need = [k for k in names_ if SELS[k] in core]
            # shrink: drop each invariant in turn; keep it only if dropping makes the problem SAT
            for k in list(need):
                trial = [SELS[j] for j in need if j != k]
                if not S.solve(assumptions=trial):
                    c2 = set(S.get_core() or [])
                    need = [j for j in need if j != k and SELS[j] in c2] or [j for j in need if j != k]
            print("UNSAT core (S-invariants used, minimal):", need)
    else:
        ok = S.solve()
    print("SAT (countermodel)" if ok else "UNSAT (no countermodel of this size)", f"{time.time() - t0:.1f}s", flush=True)
    if ok:
        m = set(l for l in S.get_model() if l > 0)
        val = lambda l: l == TRUE or (l not in (TRUE, FALSE) and l in m)
        a = [i for i in OLD if A[i] in m][0]; b = [i for i in OLD if Bc[i] in m][0]
        prods = sorted(k for k, l in P.items() if l in m)
        births = sorted((x, y, z) for (x, y, z) in prods if Bt[(x, y)] in m)
        failing = [k for k in sel if any(val(l) for l in V2[k])]
        print("a,b,w =", a, b, w, "| failing:", failing)
        print("p:", " ".join(f"{x}*{y}={z}" + ("(b)" if (x, y, z) in births else "") for x, y, z in prods))
        if OUT:
            nm = lambda e: f"'fmb_$i_{e + 1}'"
            with open(OUT, "w") as fh:
                fh.write(f"% satcm countermodel n={n} plain={PLAIN} failing={failing}\n")
                for c, v in (("a", a), ("b", b), ("w", w)):
                    fh.write(f"tff({c}_definition,axiom,{c} = {nm(v)}).\n")
                for x in OLD: fh.write(f"old({nm(x)})\n")
                for x in OLD:
                    for y in OLD:
                        if x < y: fh.write(f"lt({nm(x)},{nm(y)})\n")
                for x, y, z in prods: fh.write(f"p({nm(x)},{nm(y)},{nm(z)})\n")
                for x, y, z in births: fh.write(f"bth({nm(x)},{nm(y)},{nm(z)})\n")
            print("wrote", OUT)
