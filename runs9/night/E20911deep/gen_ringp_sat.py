"""Propositional (SAT) encoding (TPTP cnf, 0-ary predicates, one-hot F_p digits) of:
   'there is a nonassociative F_p-algebra t on N = F_p^d whose circle loop x.y = x+y+xy satisfies starstar'.
For every nonzero b an unknown c = lam(b) with (signs for general p; LL_b = I+Lm_b, RR_c = I+Rm_c):
  (3) LL_b^2 RR_c = I,   (4) b + LL_b b + LL_b^2 c = 0,   (5) c + b + c*b = 0        (REPORT.md sec. 4).
--sanity1: positive control, group law instead: LL_b RR_c = I, b + LL_b c = 0, (5), and t != 0.
A model = a finite nontrivial E20911 model of size p^d.  MODEL SEARCH file."""
import sys, itertools
p, d = int(sys.argv[1]), int(sys.argv[2])
SAN = "--sanity1" in sys.argv
clauses = []; cnt = [0]
class V:
    """F_p-valued variable, one-hot literals lit[v]; constants have known value"""
    def __init__(self, name=None, const=None):
        self.const = const
        if const is None:
            cnt[0] += 1
            self.name = name or f"x{cnt[0]}"
            self.lit = [f"{self.name}_{v}" for v in range(p)]
            clauses.append(list(self.lit))
            for a in range(p):
                for b in range(a + 1, p):
                    clauses.append(["~" + self.lit[a], "~" + self.lit[b]])
def C(v): return V(const=v % p)
def scale(k, x):
    k %= p
    if x.const is not None: return C(k * x.const)
    if k == 0: return C(0)
    if k == 1: return x
    y = V.__new__(V); y.const = None; y.name = x.name + f"s{k}"
    y.lit = [None] * p
    for v in range(p): y.lit[(k * v) % p] = x.lit[v]
    return y
def shift(x, k):   # x + k
    k %= p
    if x.const is not None: return C(x.const + k)
    if k == 0: return x
    y = V.__new__(V); y.const = None; y.name = x.name + f"p{k}"
    y.lit = [None] * p
    for v in range(p): y.lit[(v + k) % p] = x.lit[v]
    return y
def add(x, y):
    if x.const is not None: return shift(y, x.const)
    if y.const is not None: return shift(x, y.const)
    z = V()
    for a in range(p):
        for b in range(p):
            clauses.append(["~" + x.lit[a], "~" + y.lit[b], z.lit[(a + b) % p]])
    return z
def mul(x, y):
    if x.const is not None: return scale(x.const, y)
    if y.const is not None: return scale(y.const, x)
    z = V()
    for a in range(p):
        for b in range(p):
            clauses.append(["~" + x.lit[a], "~" + y.lit[b], z.lit[(a * b) % p]])
    return z
def total(xs):
    acc = C(0)
    for x in xs: acc = add(acc, x)
    return acc
def force(x, v):
    v %= p
    if x.const is not None:
        if x.const != v: clauses.append([])     # contradiction (should not happen)
        return
    clauses.append([x.lit[v]])
R = range(d)
t = {(s, j, i): V(f"t_{s}_{j}_{i}") for s in R for j in R for i in R}     # e_s*e_j = sum_i t[s,j,i] e_i
for b in itertools.product(range(p), repeat=d):
    if not any(b): continue
    tag = "".join(map(str, b))
    c = [V(f"c{tag}_{i}") for i in R]
    LL = [[total([scale(b[s], t[(s, j, i)]) for s in R if b[s]] + [C(1 if i == j else 0)]) for j in R] for i in R]
    M = LL if SAN else [[total([mul(LL[i][j], LL[j][k]) for j in R]) for k in R] for i in R]
    RR = [[total([mul(c[s], t[(j, s, i)]) for s in R] + [C(1 if i == j else 0)]) for j in R] for i in R]
    for i in R:
        for k in R:
            force(total([mul(M[i][j], RR[j][k]) for j in R]), 1 if i == k else 0)
    for i in R:
        Mc = total([mul(M[i][j], c[j]) for j in R])
        if SAN:
            force(add(Mc, C(b[i])), 0)
        else:
            Lb = total([scale(b[j], LL[i][j]) for j in R if b[j]])
            force(total([Mc, Lb, C(b[i])]), 0)
    for i in R:
        force(total([c[i], C(b[i])] + [scale(b[j], mul(c[s], t[(s, j, i)])) for s in R for j in R if b[j]]), 0)
if SAN:
    clauses.append([lit for v in t.values() for lit in v.lit[1:]])
print(f"% F_{p}-algebra on F_{p}^{d}, circle loop with starstar{' (SANITY group variant)' if SAN else ''}; {cnt[0]} digit vars, {len(clauses)} clauses")
for n, cl in enumerate(clauses):
    print(f"cnf(k{n}, axiom, ({' | '.join(cl)}))." if cl else f"cnf(k{n}, axiom, $false).")
