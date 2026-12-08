"""Propositional (SAT) encoding as TPTP cnf: 'for one of the listed groups A there is a starstar-loop P on A u {inf}
on which A acts by left multiplication as automorphisms (inf = identity)'.  Unknown: the bijection f = L_1 of P.
Conditions (REPORT.md sec. 6): f bijective, f(inf)=1, and (Phi) R_l(f(f(z))) = z for all z, where l = a^{-1}, a = f^{-1}(inf),
R_l(y) = y*f(y^{-1} l) (group product; inf if f(..)=inf), R_l(inf) = l.   A model = a finite nontrivial E20911 model.
MODEL SEARCH file (Unsatisfiable = no such loop for any listed group)."""
import sys
src = open(__file__.replace("gen_reg_sat.py", "gen_reg.py")).read().split("name = sys.argv[1]")[0]
ns = {}; exec(src, ns); G = ns["G"]; semidirect = ns["semidirect"]; direct = ns["direct"]; cyc = ns["cyc"]
G["D10"] = lambda: semidirect(10, 2, 9)
G["D12"] = lambda: semidirect(12, 2, 11)
G["Dic6"] = lambda: semidirect(12, 2, 11, tw=6)
G["Z3:Z8"] = lambda: semidirect(3, 8, 2)
G["Z5"] = lambda: cyc(5)        # sanity: abelian, must be unsat
G["Z6"] = lambda: cyc(6)        # with --sanity1: Z_7 = {inf} u F_7^* must give a model
args = sys.argv[1:]
PRUNE = "--prune" in args
SAN = "--sanity1" in args       # sanity variant: replace f(f(z)) by f(z)  (true in groups: R_{lam(1)} = L_1^{-1})
names = [a for a in args if not a.startswith("--")]
cl = []
sel = []
for q, nm in enumerate(names):
    els, mul, gens, one = G[nm]()
    assert all(mul(one, x) == x == mul(x, one) for x in els)
    assert all(len({mul(x, y) for y in els}) == len(els) == len({mul(y, x) for y in els}) for x in els)
    assert all(mul(mul(x, y), gg) == mul(x, mul(y, gg)) for x in els for y in els for gg in gens)
    gen_closure = {one}; frontier = [one]
    while frontier:
        x = frontier.pop()
        for gg in gens:
            y = mul(x, gg)
            if y not in gen_closure: gen_closure.add(y); frontier.append(y)
    assert len(gen_closure) == len(els)
    inv = {x: next(y for y in els if mul(x, y) == one) for x in els}
    INF = "inf"
    P = els + [INF]
    pid = {x: i for i, x in enumerate(P)}
    f = lambda w, v: f"f{q}_{pid[w]}_{pid[v]}"
    h = lambda z, y: f"h{q}_{pid[z]}_{pid[y]}"
    g = f"g{q}"; sel.append(g)
    add = lambda lits: cl.append([f"~{g}"] + lits)
    for w in P:
        add([f(w, v) for v in P])
        for i, v in enumerate(P):
            for v2 in P[i + 1:]:
                add(["~" + f(w, v), "~" + f(w, v2)])
                add(["~" + f(v, w), "~" + f(v2, w)])     # injective: two arguments v, v2 cannot both map to w
    add([f(INF, one)])
    for z in P:
        for u in P:
            for y in P:
                if not SAN: add(["~" + f(z, u), "~" + f(u, y), h(z, y)])
    if SAN:
        for z in P:
            for y in P:
                add(["~" + f(z, y), h(z, y)])
    # hand-derived necessary conditions (REPORT sec. 6), used with --prune: ord(l) >= 4 and l = prod(A) mod A'
    def power(x, k):
        r = one
        for _ in range(k): r = mul(r, x)
        return r
    comm = {one}; frontier = [one]
    cgens = {mul(mul(x, y), mul(inv[x], inv[y])) for x in els for y in els}
    while frontier:
        x = frontier.pop()
        for c_ in cgens:
            y = mul(x, c_)
            if y not in comm: comm.add(y); frontier.append(y)
    prod = one
    for x in els: prod = mul(prod, x)
    target = {mul(prod, c_) for c_ in comm}
    okl = lambda l: (l in target) and all(power(l, k) != one for k in (1, 2, 3))
    sys.stderr.write(f"{nm}: |A'|={len(comm)}, admissible l: {sum(1 for l in els if okl(l))} of {len(els)}\n")
    for l in els:
        s = f(inv[l], INF)          # a = l^{-1} is the element with f(a) = inf
        if PRUNE:
            if not okl(l):
                add(["~" + s]); continue
            add(["~" + s, f(l, inv[l])])            # f(l) = a
            add(["~" + s, f(one, mul(l, l))])       # f(1) = l^2
        for z in P:
            if z != l:
                add(["~" + s, "~" + h(z, INF)])                     # R_l(inf) = l
            for y in els:
                w = mul(inv[y], l)
                v = INF if z == INF else mul(inv[y], z)             # need y*f(w) = z
                add(["~" + s, "~" + h(z, y), f(w, v)])
cl.append(sel)
print(f"% groups {names}; {len(cl)} clauses")
for n, c in enumerate(cl):
    print(f"cnf(k{n}, axiom, ({' | '.join(c)})).")
