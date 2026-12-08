"""verify_E20911deep: for the nonabelian groups A of order 14..23, list the elements l with
   l = product of all elements of A (mod A') and ord(l) >= 4  (necessary conditions of REPORT sec. 6)."""
import itertools
def semidirect(n, m, k, tw=0):
    els = [(i, j) for i in range(n) for j in range(m)]
    def mul(a, b):
        c = (a[1] + b[1]) // m
        return ((a[0] + pow(k, a[1], n) * b[0] + tw * c) % n, (a[1] + b[1]) % m)
    return els, mul, (0, 0)
def direct(g1, g2):
    e1, m1, i1 = g1; e2, m2, i2 = g2
    return [(a, b) for a in e1 for b in e2], (lambda x, y: (m1(x[0], y[0]), m2(x[1], y[1]))), (i1, i2)
cyc = lambda n: ([(i,) for i in range(n)], (lambda a, b: ((a[0] + b[0]) % n,)), (0,))
def gendih33():
    els = [(a, b, s) for a in range(3) for b in range(3) for s in range(2)]
    def mul(x, y):
        sg = -1 if x[2] else 1
        return ((x[0] + sg * y[0]) % 3, (x[1] + sg * y[1]) % 3, (x[2] + y[2]) % 2)
    return els, mul, (0, 0, 0)
G = {"D7": semidirect(7, 2, 6), "D8(16)": semidirect(8, 2, 7), "SD16": semidirect(8, 2, 3), "Q16": semidirect(8, 2, 7, 4),
     "M16": semidirect(8, 2, 5), "Z2xD4": direct(cyc(2), semidirect(4, 2, 3)), "Z2xQ8": direct(cyc(2), semidirect(4, 2, 3, 2)),
     "Z4:Z4": semidirect(4, 4, 3),
     "D9": semidirect(9, 2, 8), "Z3xS3": direct(cyc(3), semidirect(3, 2, 2)), "GenDih(3^2)": gendih33(),
     "D10(20)": semidirect(10, 2, 9), "Dic5": semidirect(5, 4, 4), "F20": semidirect(5, 4, 2), "F21": semidirect(7, 3, 2),
     "D11": semidirect(11, 2, 10)}
for name, (els, mul, one) in G.items():
    n = len(els)
    assert all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x in els for y in els for z in els)
    inv = {x: next(y for y in els if mul(x, y) == one) for x in els}
    abel = all(mul(x, y) == mul(y, x) for x in els for y in els)
    # derived subgroup
    D = {one}
    comms = {mul(mul(x, y), mul(inv[x], inv[y])) for x in els for y in els}
    frontier = set(comms) | {one}
    D = set(frontier)
    while True:
        new = {mul(a, b) for a in D for b in comms} - D
        if not new: break
        D |= new
    prod = one
    for x in els: prod = mul(prod, x)
    def order(x):
        k, y = 1, x
        while y != one: y = mul(y, x); k += 1
        return k
    adm = [l for l in els if mul(l, inv[prod]) in D and order(l) >= 4]
    print(f"{name:12s} order {n:2d} abelian={abel} |A'|={len(D)} admissible l: {len(adm)}  orders {sorted(order(l) for l in adm)}")
