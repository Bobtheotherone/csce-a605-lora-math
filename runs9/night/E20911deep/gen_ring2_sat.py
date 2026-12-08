"""Propositional (SAT) encoding, as TPTP cnf with 0-ary predicates, of:
   'there is a nonassociative F_2-algebra structure t on N = F_2^d whose circle loop x.y = x+y+xy satisfies starstar'.
Unknown bits t_s_j_i = coefficient of e_i in e_s*e_j.  For every nonzero b in N an unknown vector c = lam(b) with
  (3) LL_b^2 * RR_c = I,  (4) LL_b^2 c = b + LL_b b,  (5) c + b + c*b = 0,
where LL_b = I + Lm_b, RR_c = I + Rm_c (REPORT.md sec. 4; these three are equivalent to starstar for the circle loop).
A model = a finite nontrivial E20911 model of size 2^d.  MODEL SEARCH file (unsat = no such algebra)."""
import sys, itertools
d = int(sys.argv[1])
SAN = len(sys.argv) > 2 and sys.argv[2] == '--sanity1'   # positive control: group law R_{lam b} = L_b^{-1}, t != 0
clauses = []
nv = [0]
def new(prefix="x"):
    nv[0] += 1
    return f"{prefix}{nv[0]}"
TRUE = new("tt"); clauses.append([TRUE])
def neg(l): return l[1:] if l.startswith("~") else "~" + l
def xor2(a, b):
    z = new()
    clauses.extend([[neg(z), a, b], [neg(z), neg(a), neg(b)], [z, neg(a), b], [z, a, neg(b)]])
    return z
def xorl(lits, const=0):
    """literal equal to const XOR (xor of lits)"""
    if not lits:
        return TRUE if const else neg(TRUE)
    acc = lits[0]
    for l in lits[1:]:
        acc = xor2(acc, l)
    return neg(acc) if const else acc
def and2(a, b):
    z = new()
    clauses.extend([[neg(z), a], [neg(z), b], [z, neg(a), neg(b)]])
    return z
def force(l, val):
    clauses.append([l] if val else [neg(l)])
t = {(s, j, i): f"t_{s}_{j}_{i}" for s in range(d) for j in range(d) for i in range(d)}
for b in itertools.product((0, 1), repeat=d):
    if not any(b): continue
    tag = "".join(map(str, b))
    c = [f"c{tag}_{i}" for i in range(d)]
    # LL[i][j] = delta_ij + sum_{s in b} t[s,j,i]
    LL = [[xorl([t[(s, j, i)] for s in range(d) if b[s]], 1 if i == j else 0) for j in range(d)] for i in range(d)]
    # M = LL^2
    M = [[xorl([and2(LL[i][j], LL[j][k]) for j in range(d)]) for k in range(d)] for i in range(d)]
    if SAN: M = LL
    # RR[i][j] = delta_ij + sum_s c_s t[j,s,i]      (e_j * c = sum_s c_s e_j*e_s)
    RR = [[xorl([and2(c[s], t[(j, s, i)]) for s in range(d)], 1 if i == j else 0) for j in range(d)] for i in range(d)]
    # (3) M * RR = I
    for i in range(d):
        for k in range(d):
            force(xorl([and2(M[i][j], RR[j][k]) for j in range(d)]), 1 if i == k else 0)
    # (4) M c = b + LL b
    for i in range(d):
        lhs = xorl([and2(M[i][j], c[j]) for j in range(d)])
        rhs = xorl([LL[i][j] for j in range(d) if b[j]], b[i])
        if SAN: rhs = TRUE if b[i] else neg(TRUE)
        force(xor2(lhs, rhs), 0)
    # (5) c_i + b_i + sum_{s, j in b} c_s t[s,j,i] = 0
    for i in range(d):
        force(xorl([c[i]] + [and2(c[s], t[(s, j, i)]) for s in range(d) for j in range(d) if b[j]], b[i]), 0)
if SAN: clauses.append(list(t.values()))
print(f"% F_2-algebra on F_2^{d}, circle loop with starstar; {nv[0]} aux vars, {len(clauses)} clauses")
for n, cl in enumerate(clauses):
    print(f"cnf(k{n}, axiom, ({' | '.join(cl)})).")
