"""verify_E20911deep: semantic test of the propositional ring encodings of E20911deep.
Assign random values to the structure constants t and to the vectors c (one per nonzero b), unit-propagate the
Tseitin definitions in the CNF file, count the falsified unit clauses, and compare with the number of violated scalar
equations (3) LL^2 RR = I, (4) b + LL b + LL^2 c = 0, (5) c + b + c*b = 0 computed directly (independent code)."""
import sys, re, random, itertools
fn, p, d, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
random.seed(seed)
R = range(d)
t = {(s, j, i): random.randrange(p) for s in R for j in R for i in R}
bs = [b for b in itertools.product(range(p), repeat=d) if any(b)]
c = {b: [random.randrange(p) for _ in R] for b in bs}
# ---- direct evaluation
def mat(n): return [[0] * n for _ in range(n)]
viol = 0
for b in bs:
    LL = [[((1 if i == j else 0) + sum(b[s] * t[(s, j, i)] for s in R)) % p for j in R] for i in R]
    M = [[sum(LL[i][j] * LL[j][k] for j in R) % p for k in R] for i in R]
    cc = c[b]
    RR = [[((1 if i == j else 0) + sum(cc[s] * t[(j, s, i)] for s in R)) % p for j in R] for i in R]
    for i in R:
        for k in R:
            if sum(M[i][j] * RR[j][k] for j in R) % p != (1 if i == k else 0): viol += 1
    for i in R:
        if (b[i] + sum(LL[i][j] * b[j] for j in R) + sum(M[i][j] * cc[j] for j in R)) % p != 0: viol += 1
    for i in R:
        if (cc[i] + b[i] + sum(cc[s] * b[j] * t[(s, j, i)] for s in R for j in R)) % p != 0: viol += 1
# ---- CNF evaluation by unit propagation
val = {}
if p == 2 and "ring2" in fn:
    val["tt1"] = True
    for k, v in t.items(): val["t_%d_%d_%d" % k] = bool(v)
    for b in bs:
        for i in R: val["c%s_%d" % ("".join(map(str, b)), i)] = bool(c[b][i])
else:
    for k, v in t.items():
        for w in range(p): val["t_%d_%d_%d_%d" % (k + (w,))] = (w == v)
    for b in bs:
        for i in R:
            for w in range(p): val["c%s_%d_%d" % ("".join(map(str, b)), i, w)] = (w == c[b][i])
clauses = []
for line in open(fn):
    if not line.startswith("cnf("): continue
    body = line.rstrip("\n").split(", axiom, ", 1)[1]
    assert body.endswith(")).") and body.startswith("(")
    lits = [x.strip() for x in body[1:-3].split("|")]
    clauses.append([(l[1:], False) if l.startswith("~") else (l, True) for l in lits])
changed = True; passes = 0
pending = clauses
while changed:
    changed = False; passes += 1; nxt = []
    for cl in pending:
        sat = False; un = []
        for a, s in cl:
            if a in val:
                if val[a] == s: sat = True; break
            else: un.append((a, s))
        if sat: continue
        if len(cl) > 1 and len(un) == 1:
            val[un[0][0]] = un[0][1]; changed = True
        elif un: nxt.append(cl)
        else: nxt.append(cl)
    pending = nxt
unass = sum(1 for cl in pending for a, s in cl if a not in val)
fals_units = sum(1 for cl in pending if len(cl) == 1 and cl[0][0] in val and val[cl[0][0]] != cl[0][1])
fals_other = sum(1 for cl in pending if len(cl) > 1 and all(a in val and val[a] != s for a, s in cl))
print(f"{fn.split('/')[-1]} seed {seed}: direct violated equations = {viol}; CNF falsified unit clauses = {fals_units}; "
      f"falsified non-unit = {fals_other}; unassigned literal occurrences = {unass}; passes = {passes}; "
      f"total equations = {len(bs) * (d * d + 2 * d)}")
