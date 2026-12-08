"""Propositional (SAT) encoding as TPTP cnf: 'there is a starstar-loop P of order n = k*q+1 with an automorphism of prime
order q acting semiregularly (k orbits) on P minus the identity'.  usage: gen_semireg_sat.py n   (all primes q | n-1)
or gen_semireg_sat.py n q.   P = Z_q x {0..k-1} u {inf}; the automorphism is (g,j) -> (g+1,j), inf fixed.
Unknown: f_i = L_{(0,i)} (i<k), bijections of P with f_i(inf) = (0,i).  x.y for x=(g,j): shift^g( f_j( shift^-g y ) ).
Conditions: every R_{(0,i)} injective (Latin), and starstar at z=(0,i):  R_{lam(0,i)}( f_i(f_i(z)) ) = z  for all z
(REPORT.md sec. 6/8; starstar for the other z follows by applying the automorphism).
A model = a finite nontrivial E20911 model of order n.  MODEL SEARCH file (Unsatisfiable = none exists)."""
import sys
SAN = '--sanity1' in sys.argv; sys.argv = [a for a in sys.argv if a != '--sanity1']   # control: f instead of f.f (true in groups)
n = int(sys.argv[1])
qs = [int(sys.argv[2])] if len(sys.argv) > 2 else [q for q in range(2, n) if (n - 1) % q == 0 and all(q % r for r in range(2, q))]
cl = []; sel = []
for q in qs:
    k = (n - 1) // q
    INF = "inf"
    P = [(g, j) for j in range(k) for g in range(q)] + [INF]
    pid = {x: i for i, x in enumerate(P)}
    sh = lambda x, g: x if x == INF else ((x[0] + g) % q, x[1])
    F = lambda i, w, v: f"f{q}_{i}_{pid[w]}_{pid[v]}"
    H = lambda i, z, y: f"h{q}_{i}_{pid[z]}_{pid[y]}"
    gq = f"g{q}"; sel.append(gq)
    add = lambda lits: cl.append([f"~{gq}"] + lits)
    RL = lambda x, c, w: F(x[1], sh(c, -x[0]), sh(w, -x[0]))      # literal "x . c = w" for x != inf
    for i in range(k):
        for w in P:
            add([F(i, w, v) for v in P])
            for a, v in enumerate(P):
                for v2 in P[a + 1:]:
                    add(["~" + F(i, w, v), "~" + F(i, w, v2)])
                    add(["~" + F(i, v, w), "~" + F(i, v2, w)])
        add([F(i, INF, (0, i))])
        for z in P:
            for u in P:
                for y in P:
                    if not SAN: add(["~" + F(i, z, u), "~" + F(i, u, y), H(i, z, y)])
            if SAN:
                for y in P: add(["~" + F(i, z, y), H(i, z, y)])
        c = (0, i)
        X = P[:-1]
        for a, x in enumerate(X):
            add(["~" + RL(x, c, c)])                       # R_c(inf) = c already
            for x2 in X[a + 1:]:
                for w in P:
                    add(["~" + RL(x, c, w), "~" + RL(x2, c, w)])
        add([RL(l, c, INF) for l in X])                    # lam(0,i) exists
        for l in X:
            s = RL(l, c, INF)
            for z in P:
                if z != l:
                    add(["~" + s, "~" + H(i, z, INF)])     # R_l(inf) = l
                for y in X:
                    add(["~" + s, "~" + H(i, z, y), RL(y, l, z)])
cl.append(sel)
print(f"% starstar-loops of order {n} with a semiregular automorphism of prime order q in {qs}; {len(cl)} clauses")
for m, c in enumerate(cl):
    print(f"cnf(k{m}, axiom, ({' | '.join(c)})).")
