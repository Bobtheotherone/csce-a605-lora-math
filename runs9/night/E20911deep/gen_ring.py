"""Generate a Vampire-FMB problem: search for a nonassociative ring structure t on N = (Z_p)^d whose circle loop
m(x,y)=x+y+t(x,y) satisfies (starstar) (z.(z.x)).lam(z)=x.  A model = a finite nontrivial E20911 model (REPORT sec. 3-4).
This is a MODEL SEARCH file (not a soundness-critical proof file)."""
import sys, itertools
p, d = int(sys.argv[1]), int(sys.argv[2])
els = list(itertools.product(range(p), repeat=d))
idx = {v: i for i, v in enumerate(els)}
n = len(els)
c = lambda v: f"c{idx[tuple(v)]}"
add = lambda u, v: tuple((a + b) % p for a, b in zip(u, v))
out = []
out.append(f"% N = Z_{p}^{d}, {n} elements; a = addition (given), t = unknown biadditive product, m = circle loop")
k = 0
for i in range(n):
    for j in range(i + 1, n):
        out.append(f"cnf(d{k}, axiom, c{i} != c{j})."); k += 1
out.append("cnf(dc, axiom, (" + " | ".join(f"X = c{i}" for i in range(n)) + ")).")
for u in els:
    for v in els:
        out.append(f"cnf(a{k}, axiom, a({c(u)},{c(v)}) = {c(add(u, v))})."); k += 1
gens = [tuple(1 if i == j else 0 for i in range(d)) for j in range(d)]
zero = tuple([0] * d)
out.append(f"cnf(tz1, axiom, t({c(zero)},Y) = {c(zero)}).")
out.append(f"cnf(tz2, axiom, t(X,{c(zero)}) = {c(zero)}).")
for u in els:
    if u == zero or u in gens: continue
    # peel lowest nonzero coordinate
    i = next(i for i in range(d) if u[i])
    g = gens[i]; up = tuple((a - b) % p for a, b in zip(u, g))
    out.append(f"cnf(tl{k}, axiom, t({c(u)},Y) = a(t({c(up)},Y),t({c(g)},Y)))."); k += 1
    out.append(f"cnf(tr{k}, axiom, t(X,{c(u)}) = a(t(X,{c(up)}),t(X,{c(g)})))."); k += 1
if p > 2:
    # generators: p*g = 0 must be respected: t(g,Y) added p times = 0  (automatic in Z_p^d since a has exponent p)
    pass
out.append("cnf(mdef, axiom, m(X,Y) = a(a(X,Y),t(X,Y))).")
out.append(f"cnf(lam, axiom, m(lam(X),X) = {c(zero)}).")
out.append("cnf(lc, axiom, (m(X,Y) != m(X,Z) | Y = Z)).")
out.append("cnf(rc, axiom, (m(Y,X) != m(Z,X) | Y = Z)).")
out.append("cnf(starstar, axiom, m(m(Z,m(Z,X)),lam(Z)) = X).")
print("\n".join(out))
