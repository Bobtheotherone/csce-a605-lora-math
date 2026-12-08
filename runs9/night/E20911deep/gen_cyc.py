"""Vampire-FMB model search: loop P on {e} u Z_m with the shift x -> x+1 an automorphism (fixing e), satisfying
(starstar) (z.(z.x)).lam(z) = x.  By the automorphism it suffices to impose starstar for z = c0.
A model = a finite nontrivial E20911 model of size m+1 (REPORT sec. 3).  MODEL SEARCH file."""
import sys
m = int(sys.argv[1])
law = sys.argv[2] if len(sys.argv) > 2 else "ss"
out = [f"% P = {{e}} u Z_{m}, shift automorphism al"]
names = ["e"] + [f"c{i}" for i in range(m)]
k = 0
for i in range(len(names)):
    for j in range(i + 1, len(names)):
        out.append(f"cnf(d{k}, axiom, {names[i]} != {names[j]})."); k += 1
out.append("cnf(dc, axiom, (" + " | ".join(f"X = {x}" for x in names) + ")).")
out.append("cnf(id1, axiom, m(e,X) = X).")
out.append("cnf(id2, axiom, m(X,e) = X).")
for i in range(m):
    out.append(f"cnf(al{i}, axiom, al(c{i}) = c{(i+1)%m}).")
out.append("cnf(ale, axiom, al(e) = e).")
for i in range(m):
    for j in range(m):
        out.append(f"cnf(au{i}_{j}, axiom, m(c{(i+1)%m},c{(j+1)%m}) = al(m(c{i},c{j}))).")
out.append("cnf(lc, axiom, (m(X,Y) != m(X,Z) | Y = Z)).")
out.append("cnf(rc, axiom, (m(Y,X) != m(Z,X) | Y = Z)).")
out.append("cnf(lam, axiom, m(lam(X),X) = e).")
if law == "ss":
    out.append("cnf(starstar0, axiom, m(m(c0,m(c0,X)),lam(c0)) = X).")
elif law == "assoc":   # sanity test only
    out.append("cnf(assoc, axiom, m(m(X,Y),Z) = m(X,m(Y,Z))).")
print("\n".join(out))
