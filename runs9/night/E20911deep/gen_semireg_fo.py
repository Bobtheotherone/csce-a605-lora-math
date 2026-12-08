"""Vampire-FMB (first-order, whole loop table) search: starstar-loop P of order n with an automorphism of prime order q acting
semiregularly on P minus {e} (k=(n-1)/q orbits), for ALL primes q | n-1 (propositional selectors s<q>, clauses of case q
guarded by ~s<q>).  P = {e} u {c0..c_{n-2}}; in case q the automorphism is c_{j*q+g} -> c_{j*q+(g+1 mod q)}.
starstar is imposed for z = orbit representatives c_{j*q} (enough, by the automorphism).
A model = a finite nontrivial E20911 model of order n.  Unsatisfiable = no starstar-loop of order n has an automorphism of
prime order that is fixed-point-free off e (in particular: no minimal counterexample of order n with Aut != 1)."""
import sys
n = int(sys.argv[1])
qs = [q for q in range(2, n) if (n - 1) % q == 0 and all(q % r for r in range(2, q))]
if len(sys.argv) > 2: qs = [int(a) for a in sys.argv[2:]]
out = [f"% order {n}, semiregular automorphism of prime order q in {qs}"]
names = ["e"] + [f"c{i}" for i in range(n - 1)]
k = 0
for i in range(len(names)):
    for j in range(i + 1, len(names)):
        out.append(f"cnf(d{k}, axiom, {names[i]} != {names[j]})."); k += 1
out.append("cnf(dc, axiom, (" + " | ".join(f"X = {x}" for x in names) + ")).")
out.append("cnf(id1, axiom, m(e,X) = X).")
out.append("cnf(id2, axiom, m(X,e) = X).")
out.append("cnf(lc, axiom, (m(X,Y) != m(X,Z) | Y = Z)).")
out.append("cnf(rc, axiom, (m(Y,X) != m(Z,X) | Y = Z)).")
out.append("cnf(lam, axiom, m(lam(X),X) = e).")
out.append("cnf(sel, axiom, (" + " | ".join(f"s{q}" for q in qs) + ")).")
for q in qs:
    kk = (n - 1) // q
    img = lambda i: (i // q) * q + ((i % q) + 1) % q
    a = f"al{q}"
    out.append(f"cnf({a}e, axiom, (~s{q} | {a}(e) = e)).")
    for i in range(n - 1):
        out.append(f"cnf({a}_{i}, axiom, (~s{q} | {a}(c{i}) = c{img(i)})).")
    for i in range(n - 1):
        for j in range(n - 1):
            out.append(f"cnf({a}_{i}_{j}, axiom, (~s{q} | m(c{img(i)},c{img(j)}) = {a}(m(c{i},c{j})))).")
    for j in range(kk):
        out.append(f"cnf(ss{q}_{j}, axiom, (~s{q} | m(m(c{j*q},m(c{j*q},X)),lam(c{j*q})) = X)).")
print("\n".join(out))
