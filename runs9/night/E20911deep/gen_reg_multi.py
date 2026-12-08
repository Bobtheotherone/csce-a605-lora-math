"""Like gen_reg.py but packs several groups A_1..A_r of the SAME order into one FMB file with propositional selectors
g1 | ... | gr; the clauses of group k are guarded by ~gk.  A model = a finite nontrivial E20911 model. MODEL SEARCH file."""
import sys, importlib.util, io, contextlib
names = sys.argv[1:]
src = open(__file__.replace("gen_reg_multi.py", "gen_reg.py")).read().split("name = sys.argv[1]")[0]
ns = {}
exec(src, ns)
G = ns["G"]
groups = [G[nm]() for nm in names]
n = len(groups[0][0]); assert all(len(g[0]) == n for g in groups)
out = [f"% P = {{e}} u A with A one of {names} (order {n}) acting regularly by automorphisms; base point = identity of A = c0-index of 'one'"]
cn = ["e"] + [f"c{i}" for i in range(n)]
k = 0
for i in range(len(cn)):
    for j in range(i + 1, len(cn)):
        out.append(f"cnf(d{k}, axiom, {cn[i]} != {cn[j]})."); k += 1
out.append("cnf(dc, axiom, (" + " | ".join(f"X = {x}" for x in cn) + ")).")
out.append("cnf(id1, axiom, m(e,X) = X).")
out.append("cnf(id2, axiom, m(X,e) = X).")
out.append("cnf(sel, axiom, (" + " | ".join(f"g{q}" for q in range(len(groups))) + ")).")
for q, (els, mul, gens, one) in enumerate(groups):
    # relabel so that the identity of A is c0 in every group
    order = [one] + [x for x in els if x != one]
    idx = {x: i for i, x in enumerate(order)}
    c = lambda x: f"c{idx[x]}"
    for gi, g in enumerate(gens):
        a = f"al{q}_{gi}"
        out.append(f"cnf({a}e, axiom, (~g{q} | {a}(e) = e)).")
        for x in els:
            out.append(f"cnf({a}_{idx[x]}, axiom, (~g{q} | {a}({c(x)}) = {c(mul(g, x))})).")
        for x in els:
            for y in els:
                out.append(f"cnf({a}_{idx[x]}_{idx[y]}, axiom, (~g{q} | m({c(mul(g, x))},{c(mul(g, y))}) = {a}(m({c(x)},{c(y)})))).")
out.append("cnf(lc, axiom, (m(X,Y) != m(X,Z) | Y = Z)).")
out.append("cnf(rc, axiom, (m(Y,X) != m(Z,X) | Y = Z)).")
out.append("cnf(lam, axiom, m(lam(X),X) = e).")
out.append("cnf(starstar1, axiom, m(m(c0,m(c0,X)),lam(c0)) = X).")
print("\n".join(out))
