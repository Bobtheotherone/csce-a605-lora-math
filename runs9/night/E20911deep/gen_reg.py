"""Vampire-FMB model search: loop P on {e} u A, where the group A acts on itself by left multiplication as loop
automorphisms (fixing e), with (starstar) (z.(z.x)).lam(z) = x imposed for z = 1_A (enough, by the automorphisms).
A model = a finite nontrivial E20911 model of size |A|+1 (REPORT sec. 3).  MODEL SEARCH file.
usage: gen_reg.py NAME   (NAME in the table below)"""
import sys, itertools

def semidirect(n, m, k, tw=0):
    """elements (i,j), i in Z_n, j in Z_m; (i,j)(i2,j2) = (i + k^j i2 + tw*[j+j2>=m], j+j2)."""
    els = [(i, j) for i in range(n) for j in range(m)]
    def mul(a, b):
        c = (a[1] + b[1]) // m
        return ((a[0] + pow(k, a[1], n) * b[0] + tw * c) % n, (a[1] + b[1]) % m)
    return els, mul, [(1, 0), (0, 1)], (0, 0)

def sl23():
    els = [(a, b, c, d) for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3 == 1]
    mul = lambda x, y: ((x[0]*y[0]+x[1]*y[2]) % 3, (x[0]*y[1]+x[1]*y[3]) % 3, (x[2]*y[0]+x[3]*y[2]) % 3, (x[2]*y[1]+x[3]*y[3]) % 3)
    return els, mul, [(1, 1, 0, 1), (0, 1, 2, 0)], (1, 0, 0, 1)

def direct(g1, g2):
    e1, m1, gen1, i1 = g1; e2, m2, gen2, i2 = g2
    els = [(a, b) for a in e1 for b in e2]
    mul = lambda x, y: (m1(x[0], y[0]), m2(x[1], y[1]))
    return els, mul, [(g, i2) for g in gen1] + [(i1, g) for g in gen2], (i1, i2)

cyc = lambda n: ([(i,) for i in range(n)], (lambda a, b: ((a[0] + b[0]) % n,)), [(1,)], (0,))
G = {
 "Z4": lambda: cyc(4),                       # sanity (with law=assoc: Z_5 = {e} u Z_4)
 "Dic3": lambda: semidirect(3, 4, 2),        # Z3 : Z4, order 12
 "D8": lambda: semidirect(8, 2, 7),          # order 16
 "SD16": lambda: semidirect(8, 2, 3),
 "Q16": lambda: semidirect(8, 2, 7, tw=4),
 "Z3xS3": lambda: direct(cyc(3), semidirect(3, 2, 2)),   # order 18
 "Dic5": lambda: semidirect(5, 4, 4),        # order 20
 "F21": lambda: semidirect(7, 3, 2),         # order 21
 "SL23": sl23,                               # order 24
 "Dic7": lambda: semidirect(7, 4, 6),        # order 28
 "Q8": lambda: semidirect(4, 2, 3, tw=2),     # order 8; positive control with law=assoc: P = Z_3^2, Q_8 regular on nonzero vectors
 "D10": lambda: semidirect(10, 2, 9),        # order 20
 "D12": lambda: semidirect(12, 2, 11),       # order 24
 "Dic6": lambda: semidirect(12, 2, 11, tw=6),
 "Z3Z8": lambda: semidirect(3, 8, 2),
}
name = sys.argv[1]; law = sys.argv[2] if len(sys.argv) > 2 else "ss"
els, mul, gens, one = G[name]()
# check group axioms (tiny)
idx = {x: i for i, x in enumerate(els)}
assert all(mul(one, x) == x == mul(x, one) for x in els)
assert all(len({mul(x, y) for y in els}) == len(els) for x in els)
assert all(mul(mul(x, y), g) == mul(x, mul(y, g)) for x in els for y in els for g in gens)
c = lambda x: f"c{idx[x]}"
n = len(els)
out = [f"% P = {{e}} u A, A = {name} (order {n}) acting by left multiplication as automorphisms; base point {c(one)}"]
names = ["e"] + [f"c{i}" for i in range(n)]
k = 0
for i in range(len(names)):
    for j in range(i + 1, len(names)):
        out.append(f"cnf(d{k}, axiom, {names[i]} != {names[j]})."); k += 1
out.append("cnf(dc, axiom, (" + " | ".join(f"X = {x}" for x in names) + ")).")
out.append("cnf(id1, axiom, m(e,X) = X).")
out.append("cnf(id2, axiom, m(X,e) = X).")
for gi, g in enumerate(gens):
    out.append(f"cnf(al{gi}e, axiom, al{gi}(e) = e).")
    for x in els:
        out.append(f"cnf(al{gi}_{idx[x]}, axiom, al{gi}({c(x)}) = {c(mul(g, x))}).")
    for x in els:
        for y in els:
            out.append(f"cnf(au{gi}_{idx[x]}_{idx[y]}, axiom, m({c(mul(g, x))},{c(mul(g, y))}) = al{gi}(m({c(x)},{c(y)}))).")
out.append("cnf(lc, axiom, (m(X,Y) != m(X,Z) | Y = Z)).")
out.append("cnf(rc, axiom, (m(Y,X) != m(Z,X) | Y = Z)).")
out.append("cnf(lam, axiom, m(lam(X),X) = e).")
if law == "ss":
    out.append(f"cnf(starstar1, axiom, m(m({c(one)},m({c(one)},X)),lam({c(one)})) = X).")
else:
    out.append("cnf(assoc, axiom, m(m(X,Y),Z) = m(X,m(Y,Z))).")
print("\n".join(out))
