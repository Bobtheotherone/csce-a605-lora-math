"""p9.fewcol: finite models with FEW DISTINCT COLUMNS (or FEW DISTINCT ROWS) for the rectangle-form laws
E23337 and E17260 (agent-derived tool, 2026-12-03; human-written machinery, rule A1; no model weights).

Rectangle form.  A law  x = A(x,y) * B(x,z)  holds iff  U_x * V_x = {x}  for every x, where
U_x = {A(x,y) : y} and V_x = {B(x,z) : z}:
    E23337  x = ((y*x)*x)*(z*(x*z))     U_x = R_x^2(M)   (a function of the COLUMN R_x of x)
                                        V_x = {z*(x*z)}  (a function of the ROW L_x of x)
    E17260  x = (y*x)*(z*(x*(z*z)))     U_x = R_x(M)     (column of x),  V_x = {z*(x*(z*z))}  (row of x)
    CTRLRB  x = (x*y)*(z*x)             control: every rectangular band A x B, (a,b)*(c,d) = (a,d), is a model,
                                        with |B| distinct columns and |A| distinct rows.
Lemma (agent-derived, hand; for E23337 it is L10 of runs9/night/E23337/REPORT.md).  For E23337 and E17260:
  (col) x -> (column class of x, column class of B(x,z0)) is injective, so n <= c^2 for c distinct columns
        [same column => same U; same column of v, v' => u*v = u*v'];
  (row) x -> (row class of x, row class of A(x,y0)) is injective, so n <= r^2 for r distinct rows
        [same row => same V; same row of u, u' => u*v = u'*v].
So "few columns" (or rows) is the most structured end of every finite model, and n <= c^2 bounds each family.
Earlier coverage (runs9/night/E23337/REPORT.md sec. 10, Vampire FMB): E23337 has no model with <= 4 distinct columns
or <= 4 distinct rows (any size), and none with 5 columns up to size 10.  E17260: no family coverage.

Encoding (CaDiCaL via PySAT):
  col mode: class map cls[x][j] (column classes), F[y][j][v] = "y*x = v for x in class j", T[y][x][v] linked both
            ways (so T is exactly-one without extra clauses);  row mode: cls[y][i] (row classes), G[i][x][v].
  U and V are lower-bounded membership variables (equisatisfiable: extra members only add constraints); nested
  products go through class variables so every clause family is O(n^3 c) (O(n^4) only where unavoidable).
  Law: inU[x][u] & inV[x][v] -> T[u][v] = x.
  Sound lemmas added as unit clauses:
    E23337 (Theorem F, Vampire-proved in every model, runs9/night/E23337/REPORT.md sec. 6): at most one idempotent e;
       y*x = y iff x = y = e; y*x = x implies x = e.  Case A (no idempotent): no entry y*x in {x, y}.
       Case B (e = element 0): 0*0 = 0, y*x != y unless x = y = 0, y*x != x unless x = 0.
    E17260 (hand + Twee/Vampire, runs9/night/E17260/fm_d_wlog.p header "(ID)"): a nontrivial finite model has no
       idempotent: x*x != x.
  Symmetry breaking (WLOG by relabelling elements and classes): cls[0] = 0 and the class labels are non-decreasing
  in the element index with steps of at most 1 (elements sorted by class, classes labelled in order of appearance).
  In case B element 0 is e; the other elements are sorted, which is still WLOG.
Every SAT answer is decoded and re-checked on ALL n^3 triples against the raw law, and its number of distinct
columns/rows is recounted.  A hit is a CANDIDATE only (rules A2/A7: independent check, Trace-Tree check, Lean).

  python3 -m p9.fewcol control
  python3 -m p9.fewcol one LAW MODE C N CASE SECS            (MODE col|row, CASE A|B|-)
  python3 -m p9.fewcol sweep LAW MODE C NMIN NMAX SECS W OUT [MEMGB]
"""
from __future__ import annotations

import json
import sys
import time

LAWS = ("E23337", "E17260", "E23357", "E23653", "CTRLRB")


def law_ok(law, T):
    """Direct check of the law on all n^3 triples; returns (ok, first_failure)."""
    n = len(T)
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if law == "E23337":
                    v = T[T[T[y][x]][x]][T[z][T[x][z]]]
                elif law == "E17260":
                    v = T[T[y][x]][T[z][T[x][T[z][z]]]]
                elif law == "E23357":
                    v = T[T[T[y][x]][y]][T[x][T[y][z]]]
                elif law == "E23653":                       # dual of E23357
                    v = T[T[T[z][y]][x]][T[y][T[x][y]]]
                elif law == "CTRLRB":
                    v = T[T[x][y]][T[z][x]]
                else:
                    raise ValueError(law)
                if v != x:
                    return False, (x, y, z, v)
    return True, None


def ncols(T):
    n = len(T)
    return len({tuple(T[y][x] for y in range(n)) for x in range(n)})


def nrows(T):
    return len({tuple(r) for r in T})


class Enc:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self, *shape):
        """nested lists of fresh variables with the given shape"""
        if len(shape) == 1:
            out = list(range(self.nv + 1, self.nv + 1 + shape[0]))
            self.nv += shape[0]
            return out
        return [self.new(*shape[1:]) for _ in range(shape[0])]

    def eo(self, lits):
        self.cl.append(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                self.cl.append([-lits[i], -lits[j]])

    def amo(self, lits):
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                self.cl.append([-lits[i], -lits[j]])


def add_sb2(E, law, mode, n, c, T, cls, order=True):
    """Exact class sets for the within-block symmetry break (E23337, E17260).
    col mode: KX[x] = column classes of V_x = {B(x,z)};  row mode: KX[x] = row classes of U_x = {A(x,y)}.
    Lemma: within one block (same column class, resp. same row class) these sets are pairwise DISJOINT and nonempty
    [col: same column => same U_x = U, and U * v = x; row: same row => same V_x = V, and u * V = x], so the elements
    of a block can be relabelled in increasing order of min KX[x] (strictly).  In case B of E23337 the idempotent 0
    has min KX = 0 (V_0 = {0}, resp. 0 in U_0), so it stays first.  order=False only builds KX (self-test)."""
    R, C = range(n), range(c)
    FG = E.FG

    def cls_of_onehot(valvars):      # exact class one-hot of an exactly-one value vector over M
        k = E.new(c)
        E.amo(k)
        for v in R:
            for j in C:
                E.cl.append([-valvars[v], -cls[v][j], k[j]])
        return k
    # class of FG cell (exact): col: class of F[y][j]; row: row class of G[i][x]
    if mode == "col":
        FK = [[cls_of_onehot(FG[y][j]) for j in C] for y in R]
    else:
        GR = [[cls_of_onehot(FG[i][x]) for x in R] for i in C]
    KX = E.new(n, c)
    if mode == "col":
        for x in R:
            QKs = []
            for z in R:
                if law == "E23337":                 # B = z*(x*z): class of x*z, then class of F[z][that]
                    kw = cls_of_onehot(T[x][z])
                else:                               # E17260: B = z*(x*(z*z)): class of z*z, of F[x][.], of F[z][.]
                    kz = cls_of_onehot(T[z][z])
                    kw = E.new(c)
                    E.amo(kw)
                    for k in C:
                        for k2 in C:
                            E.cl.append([-kz[k], -FK[x][k][k2], kw[k2]])
                qk = E.new(c)
                E.amo(qk)
                for k in C:
                    for k2 in C:
                        E.cl.append([-kw[k], -FK[z][k][k2], qk[k2]])
                QKs.append(qk)
            for k2 in C:
                for z in R:
                    E.cl.append([-QKs[z][k2], KX[x][k2]])
                E.cl.append([-KX[x][k2]] + [QKs[z][k2] for z in R])
    else:
        for x in R:
            ARs = []
            for y in R:
                aw = cls_of_onehot(T[y][x])         # row class of y*x
                if law == "E23337":                 # A = (y*x)*x = G[row(y*x)][x]
                    ar = E.new(c)
                    E.amo(ar)
                    for i in C:
                        for i2 in C:
                            E.cl.append([-aw[i], -GR[i][x][i2], ar[i2]])
                else:                               # E17260: A = y*x
                    ar = aw
                ARs.append(ar)
            for i2 in C:
                for y in R:
                    E.cl.append([-ARs[y][i2], KX[x][i2]])
                E.cl.append([-KX[x][i2]] + [ARs[y][i2] for y in R])
    return _sb2_order(E, n, c, cls, KX, 0, order)


def add_sb2_e23357(E, mode, n, c, T, cls, order=True):
    """Within-block symmetry break for E23357 (y0 = 0 fixed; element 0 is never moved).
    col mode (block = column class; p = (0*x)*0 is constant on a block; law with y = 0: x = p * (x*(0*z))):
        KX[x] = column classes of {x*(0*z) : z}; pairwise disjoint and nonempty inside a block.
    row mode (block = row class; q_z = x*(0*z) is constant on a block; x = ((0*x)*0) * q_z):
        KX[x] = {row class of (0*x)*0}; injective inside a block.
    A block-preserving relabelling that fixes 0 keeps every KX, so the elements x >= 1 of each block can be put in
    strictly increasing order of min KX[x]."""
    R, C = range(n), range(c)
    FG = E.FG

    def cls_of_onehot(valvars):
        k = E.new(c)
        E.amo(k)
        for v in R:
            for j in C:
                E.cl.append([-valvars[v], -cls[v][j], k[j]])
        return k
    KX = E.new(n, c)
    if mode == "col":
        k0z = [cls_of_onehot(T[0][z]) for z in R]           # column class of 0*z
        inK0 = E.new(c)
        for k in C:
            for z in R:
                E.cl.append([-k0z[z][k], inK0[k]])
            E.cl.append([-inK0[k]] + [k0z[z][k] for z in R])
        for x in R:
            FK = [cls_of_onehot(FG[x][k]) for k in C]       # column class of x*w for w in column class k
            for k2 in C:
                aux = E.new(c)
                for k in C:
                    E.cl.append([-inK0[k], -FK[k][k2], KX[x][k2]])
                    E.cl.append([-aux[k], inK0[k]])
                    E.cl.append([-aux[k], FK[k][k2]])
                E.cl.append([-KX[x][k2]] + aux)
    else:
        GR0 = [cls_of_onehot(FG[i][0]) for i in C]          # row class of w*0 for w in row class i
        for x in R:
            a1 = cls_of_onehot(T[0][x])                     # row class of 0*x
            E.amo(KX[x])
            for i in C:
                for i2 in C:
                    E.cl.append([-a1[i], -GR0[i][i2], KX[x][i2]])
    return _sb2_order(E, n, c, cls, KX, 1, order)


def _sb2_order(E, n, c, cls, KX, start, order):
    """min KX[x] < min KX[x+1] whenever start <= x and x, x+1 lie in the same block."""
    C = range(c)
    R = range(n)
    E.KX = KX
    if not order:
        return KX
    Mx = E.new(n, c)                                # Mx[x][k] <=> some KX[x][k'] with k' <= k
    for x in R:
        for k in C:
            E.cl.append([-KX[x][k], Mx[x][k]])
            if k > 0:
                E.cl.append([-Mx[x][k - 1], Mx[x][k]])
                E.cl.append([-Mx[x][k], Mx[x][k - 1], KX[x][k]])
            else:
                E.cl.append([-Mx[x][0], KX[x][0]])
    same = E.new(n)
    for x in range(start, n - 1):
        for j in C:
            E.cl.append([-cls[x][j], -cls[x + 1][j], same[x]])
        E.cl.append([-same[x], -Mx[x + 1][0]])       # min KX[x] < min KX[x+1]
        for k in range(1, c):
            E.cl.append([-same[x], -Mx[x + 1][k], Mx[x][k - 1]])
    return KX


def build(law, mode, c, n, case="-", with_law=True, sb2=False):
    """CNF for: a model of `law` on n elements with at most c distinct columns (mode col) or rows (mode row).
    with_law=False omits the law clauses and the lemma units (used by selftest to check U and V exactly)."""
    if law not in LAWS or mode not in ("col", "row") or (law == "E23653" and mode != "col"):
        raise ValueError((law, mode))
    E = Enc()
    R = range(n)
    C = range(c)
    T = E.new(n, n, n)                      # T[y][x][v]  <=>  y*x = v
    cls = E.new(n, c)                       # class of the column x (col) / of the row y (row)
    E.cls = cls
    for x in R:
        E.eo(cls[x])
    E.FG = None
    if mode == "col":
        F = E.new(n, c, n)                  # F[y][j][v]: y*x = v for every x in column class j
        E.FG = F
        for y in R:
            for j in C:
                E.eo(F[y][j])
        for y in R:
            for x in R:
                for j in C:
                    for v in R:
                        E.cl.append([-cls[x][j], -F[y][j][v], T[y][x][v]])
                        E.cl.append([-cls[x][j], -T[y][x][v], F[y][j][v]])
    else:
        G = E.new(c, n, n)                  # G[i][x][v]: y*x = v for every y in row class i
        E.FG = G
        for i in C:
            for x in R:
                E.eo(G[i][x])
        for y in R:
            for x in R:
                for i in C:
                    for v in R:
                        E.cl.append([-cls[y][i], -G[i][x][v], T[y][x][v]])
                        E.cl.append([-cls[y][i], -T[y][x][v], G[i][x][v]])
    # symmetry breaking: element 0 in class 0, class labels non-decreasing with steps <= 1
    E.cl.append([cls[0][0]])
    for x in range(1, n):
        for j in C:
            E.cl.append([-cls[x][j], cls[x - 1][j]] + ([cls[x - 1][j - 1]] if j > 0 else []))
    inU = E.new(n, n)
    inV = E.new(n, n)
    if law == "CTRLRB":
        for x in R:
            for y in R:
                for u in R:
                    E.cl.append([-T[x][y][u], inU[x][u]])
                    E.cl.append([-T[y][x][u], inV[x][u]])
    elif law == "E23337" and mode == "col":
        inUc = E.new(c, n)                  # U for column class j: {F[a][j] : a = F[y][j]}
        for j in C:
            for y in R:
                for a in R:
                    for w in R:
                        E.cl.append([-F[y][j][a], -F[a][j][w], inUc[j][w]])
        for x in R:
            for j in C:
                for w in R:
                    E.cl.append([-cls[x][j], -inUc[j][w], inU[x][w]])
        K = E.new(n, n, c)                  # K[x][z][k]: the column class of x*z is k
        for x in R:
            for z in R:
                E.amo(K[x][z])
                for a in R:
                    for k in C:
                        E.cl.append([-T[x][z][a], -cls[a][k], K[x][z][k]])
                for k in C:
                    for v in R:
                        E.cl.append([-K[x][z][k], -F[z][k][v], inV[x][v]])
    elif law == "E23337" and mode == "row":
        AK = E.new(n, n, c)                 # AK[y][x][i]: the row class of y*x is i
        for y in R:
            for x in R:
                E.amo(AK[y][x])
                for a in R:
                    for i in C:
                        E.cl.append([-T[y][x][a], -cls[a][i], AK[y][x][i]])
                for i in C:
                    for w in R:
                        E.cl.append([-AK[y][x][i], -G[i][x][w], inU[x][w]])
        inVr = E.new(c, n)                  # V for row class i: {z*a : a = G[i][z]}
        for i in C:
            for z in R:
                for a in R:
                    for v in R:
                        E.cl.append([-G[i][z][a], -T[z][a][v], inVr[i][v]])
        for x in R:
            for i in C:
                for v in R:
                    E.cl.append([-cls[x][i], -inVr[i][v], inV[x][v]])
    elif law == "E17260" and mode == "col":
        inUc = E.new(c, n)
        for j in C:
            for y in R:
                for u in R:
                    E.cl.append([-F[y][j][u], inUc[j][u]])
        for x in R:
            for j in C:
                for u in R:
                    E.cl.append([-cls[x][j], -inUc[j][u], inU[x][u]])
        SK = E.new(n, c)                    # column class of z*z
        for z in R:
            E.amo(SK[z])
            for s in R:
                for k in C:
                    E.cl.append([-T[z][z][s], -cls[s][k], SK[z][k]])
        H = E.new(n, n, n)                  # H[x][z][h]: x*(z*z) = h
        HK = E.new(n, n, c)                 # column class of x*(z*z)
        for x in R:
            for z in R:
                E.amo(HK[x][z])
                for k in C:
                    for h in R:
                        E.cl.append([-SK[z][k], -F[x][k][h], H[x][z][h]])
                for h in R:
                    for k in C:
                        E.cl.append([-H[x][z][h], -cls[h][k], HK[x][z][k]])
                for k in C:
                    for v in R:
                        E.cl.append([-HK[x][z][k], -F[z][k][v], inV[x][v]])
    elif law == "E17260" and mode == "row":
        for x in R:
            for y in R:
                for u in R:
                    E.cl.append([-T[y][x][u], inU[x][u]])
        Hr = E.new(c, n, n)                 # Hr[i][z][h]: x*(z*z) = h for x in row class i
        for i in C:
            for z in R:
                for s in R:
                    for h in R:
                        E.cl.append([-T[z][z][s], -G[i][s][h], Hr[i][z][h]])
        inVr = E.new(c, n)
        for i in C:
            for z in R:
                for h in R:
                    for v in R:
                        E.cl.append([-Hr[i][z][h], -T[z][h][v], inVr[i][v]])
        for x in R:
            for i in C:
                for v in R:
                    E.cl.append([-cls[x][i], -inVr[i][v], inV[x][v]])
    elif law == "E23357" and mode == "col":
        # law: x = p * q with p = (y*x)*y (a function of y and the column class j of x) and q in x*(y*M)
        Pc = E.new(n, c, n)                 # Pc[y][j][p]: (y*x)*y = p for x in class j
        for y in R:
            for j in C:
                for a in R:
                    for p_ in R:
                        E.cl.append([-F[y][j][a], -T[a][y][p_], Pc[y][j][p_]])
        inK = E.new(n, c)                   # inK[y][k]: some y*z has column class k
        for y in R:
            for z in R:
                for w in R:
                    for k in C:
                        E.cl.append([-T[y][z][w], -cls[w][k], inK[y][k]])
        FK = E.new(n, c, c)                 # FK[x][k][k2]: x*w (w in class k) has class k2
        for x in R:
            for k in C:
                E.amo(FK[x][k])
                for q in R:
                    for k2 in C:
                        E.cl.append([-F[x][k][q], -cls[q][k2], FK[x][k][k2]])
        Vc = E.new(n, n, c)                 # Vc[x][y][k2]: some x*(y*z) has class k2
        for x in R:
            for y in R:
                for k in C:
                    for k2 in C:
                        E.cl.append([-inK[y][k], -FK[x][k][k2], Vc[x][y][k2]])
        E.chk = ("E23357col", Pc, Vc)
        if not with_law:
            return E, T
        for x in R:
            for j in C:
                for y in R:
                    for p_ in R:
                        for k2 in C:
                            E.cl.append([-cls[x][j], -Pc[y][j][p_], -Vc[x][y][k2], F[p_][k2][x]])
    elif law == "E23653" and mode == "col":
        # dual of E23357 (few ROWS of E23357 = few COLUMNS of E23653): x = p * q with p = (z*y)*x and q = y*(x*y).
        # p ranges over F[a][cls x] for a in Im(R_y) (Im(R_y) depends on the column class of y); q is one element.
        ImRc = E.new(c, n)                  # ImRc[j][a]: a = z*y for some z, y in column class j
        for j in C:
            for z in R:
                for a in R:
                    E.cl.append([-F[z][j][a], ImRc[j][a]])
        PXc = E.new(c, c, n)                # PXc[j][j2][p]: p = a*x for some a in ImRc[j], x in class j2
        for j in C:
            for j2 in C:
                for a in R:
                    for p_ in R:
                        E.cl.append([-ImRc[j][a], -F[a][j2][p_], PXc[j][j2][p_]])
        PXy = E.new(n, c, n)                # PXy[y][j2][p]: p in {(z*y)*x : z} for x in class j2
        for y in R:
            for j in C:
                for j2 in C:
                    for p_ in R:
                        E.cl.append([-cls[y][j], -PXc[j][j2][p_], PXy[y][j2][p_]])
        BK = E.new(n, n, c)                 # BK[x][y][k1]: column class of x*y (exact)
        for x in R:
            for y in R:
                E.amo(BK[x][y])
                for b in R:
                    for k1 in C:
                        E.cl.append([-T[x][y][b], -cls[b][k1], BK[x][y][k1]])
        FK = E.new(n, c, c)                 # FK[y][k1][k]: y*w (w in class k1) has class k (exact)
        for y in R:
            for k1 in C:
                E.amo(FK[y][k1])
                for q in R:
                    for k in C:
                        E.cl.append([-F[y][k1][q], -cls[q][k], FK[y][k1][k]])
        QK = E.new(n, n, c)                 # QK[x][y][k]: column class of y*(x*y) (exact)
        for x in R:
            for y in R:
                E.amo(QK[x][y])
                for k1 in C:
                    for k in C:
                        E.cl.append([-BK[x][y][k1], -FK[y][k1][k], QK[x][y][k]])
        E.chk = ("E23653col", PXy, QK)
        if not with_law:
            return E, T
        for y in R:
            for j2 in C:
                for p_ in R:
                    for x in R:
                        for k in C:
                            E.cl.append([-PXy[y][j2][p_], -cls[x][j2], -QK[x][y][k], F[p_][k][x]])
    elif law == "E23357" and mode == "row":
        AK = E.new(n, n, c)                 # row class of y*x
        P = E.new(n, n, n)                  # P[y][x][p]: (y*x)*y = p
        PK = E.new(n, n, c)                 # row class of (y*x)*y
        for y in R:
            for x in R:
                E.amo(AK[y][x])
                E.amo(PK[y][x])
                for a in R:
                    for i in C:
                        E.cl.append([-T[y][x][a], -cls[a][i], AK[y][x][i]])
                for i in C:
                    for p_ in R:
                        E.cl.append([-AK[y][x][i], -G[i][y][p_], P[y][x][p_]])
                for p_ in R:
                    for i in C:
                        E.cl.append([-P[y][x][p_], -cls[p_][i], PK[y][x][i]])
        Img = E.new(n, n)                   # Img[y][w]: w in L_y(M)
        for y in R:
            for z in R:
                for w in R:
                    E.cl.append([-T[y][z][w], Img[y][w]])
        Vr = E.new(c, n, n)                 # Vr[i][y][q]: q in x*(y*M) for x in row class i
        for i in C:
            for y in R:
                for w in R:
                    for q in R:
                        E.cl.append([-Img[y][w], -G[i][w][q], Vr[i][y][q]])
        E.chk = ("E23357row", P, Vr)
        if not with_law:
            return E, T
        for y in R:
            for x in R:
                for i2 in C:
                    for i in C:
                        for q in R:
                            E.cl.append([-PK[y][x][i2], -cls[x][i], -Vr[i][y][q], G[i2][q][x]])
    E.inU, E.inV = inU, inV
    if not with_law:
        return E, T
    if law in ("E23357", "E23653"):         # (self-dual statements, so they hold for the mirror E23653 too)
        for y in R:                         # Lemmas I and L (Twee, every model): no y*x in {x, y}
            for x in R:
                E.cl.append([-T[y][x][x]])
                if y != x:
                    E.cl.append([-T[y][x][y]])
        return E, T
    for x in R:                             # the law on the rectangles
        for u in R:
            for v in R:
                E.cl.append([-inU[x][u], -inV[x][v], T[u][v][x]])
    # sound lemmas
    if law == "E23337":
        if case == "A":
            for y in R:
                for x in R:
                    E.cl.append([-T[y][x][x]])
                    if y != x:
                        E.cl.append([-T[y][x][y]])
        elif case == "B":
            E.cl.append([T[0][0][0]])
            for y in R:
                for x in R:
                    if (y, x) != (0, 0):
                        E.cl.append([-T[y][x][y]])
                    if x != 0:
                        E.cl.append([-T[y][x][x]])
        else:
            raise ValueError("E23337 needs case A or B")
    elif law == "E17260":
        for x in R:
            E.cl.append([-T[x][x][x]])
    if sb2 and law in ("E23337", "E17260"):
        add_sb2(E, law, mode, n, c, T, cls)
    elif sb2 and law == "E23357":
        add_sb2_e23357(E, mode, n, c, T, cls)
    return E, T


def decode(model, T):
    n = len(T)
    out = [[None] * n for _ in range(n)]
    for y in range(n):
        for x in range(n):
            vs = [v for v in range(n) if T[y][x][v] in model]
            out[y][x] = vs[0] if len(vs) == 1 else None
    return out


def solve(law, mode, c, n, case="-", secs=300.0, sb2=False):
    from pysat.solvers import Solver
    t0 = time.time()
    E, T = build(law, mode, c, n, case, sb2=sb2)
    out = {"law": law, "mode": mode, "c": c, "n": n, "case": case, "vars": E.nv, "clauses": len(E.cl)}
    if sb2:
        out["sb2"] = True
    S = Solver(name="cadical195", bootstrap_with=E.cl)
    del E
    r = None
    while True:
        S.conf_budget(20000)
        r = S.solve_limited()
        if r is not None or time.time() - t0 > secs:
            break
    out["status"] = {True: "SAT", False: "UNSAT", None: "OPEN"}[r]
    out["secs"] = round(time.time() - t0, 2)
    tab = None
    if r:
        model = set(v for v in S.get_model() if v > 0)
        tab = decode(model, T)
        ok, fail = law_ok(law, tab)
        out.update(law_ok=ok, first_fail=fail, ncols=ncols(tab), nrows=nrows(tab))
        if law != "CTRLRB" and ok:
            out["status"] = "CANDIDATE"
    S.delete()
    return out, tab


def brute_UV(law, T):
    n = len(T)
    U = [set() for _ in range(n)]
    V = [set() for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if law == "E23337":
                U[x].add(T[T[y][x]][x])
                V[x].add(T[y][T[x][y]])
            elif law == "E17260":
                U[x].add(T[y][x])
                V[x].add(T[y][T[x][T[y][y]]])
            else:
                U[x].add(T[x][y])
                V[x].add(T[y][x])
    return U, V


def selftest(trials=6, seed=1):
    """Fix random tables with <= c column (row) classes; the encoding without the law must force inU/inV EXACTLY
    to the brute-force sets U_x, V_x (member: assuming it false is UNSAT; non-member: assuming it false is SAT)."""
    import random
    from pysat.solvers import Solver
    rnd = random.Random(seed)
    bad = 0
    checks = 0
    for law in ("E23337", "E17260", "E23357", "E23653", "CTRLRB"):
        for mode in (("col",) if law == "E23653" else ("col", "row")):
            for _ in range(trials):
                n = rnd.choice([4, 5, 6])
                c = rnd.choice([2, 3])
                cl_map, nxt = [0], 0
                for _x in range(1, n):
                    if nxt < c - 1 and rnd.random() < 0.5:
                        nxt += 1
                    cl_map.append(nxt)
                Fv = [[rnd.randrange(n) for _ in range(c)] for _ in range(n)]
                if mode == "col":
                    T = [[Fv[y][cl_map[x]] for x in range(n)] for y in range(n)]
                else:
                    T = [[Fv[x][cl_map[y]] for x in range(n)] for y in range(n)]
                E, Tv = build(law, mode, c, n, "-", with_law=False)
                units = [[Tv[y][x][T[y][x]]] for y in range(n) for x in range(n)]
                if law in ("E23357", "E23653"):  # class-indexed checks: pin the class map to the one generated
                    units += [[E.cls[x][cl_map[x]]] for x in range(n)]
                S = Solver(name="cadical195", bootstrap_with=E.cl + units)
                if not S.solve():
                    print("BAD selftest: fixed table unsatisfiable", law, mode, n, c, flush=True)
                    bad += 1
                    S.delete()
                    continue
                if law in ("E23357", "E23653"):
                    tag, A1, A2 = E.chk
                    used = sorted(set(cl_map))
                    exp = []
                    if tag == "E23653col":
                        for y in range(n):
                            for j2 in used:
                                mem = {T[T[z][y]][x] for z in range(n) for x in range(n) if cl_map[x] == j2}
                                exp += [(A1[y][j2][p_], p_ in mem) for p_ in range(n)]
                        for x in range(n):
                            for y in range(n):
                                kq = cl_map[T[y][T[x][y]]]
                                exp += [(A2[x][y][k], k == kq) for k in used]
                    elif tag == "E23357col":
                        for y in range(n):
                            for j in used:
                                mem = {T[T[y][x]][y] for x in range(n) if cl_map[x] == j}
                                exp += [(A1[y][j][p_], p_ in mem) for p_ in range(n)]
                        for x in range(n):
                            for y in range(n):
                                mem = {cl_map[T[x][T[y][z]]] for z in range(n)}
                                exp += [(A2[x][y][k], k in mem) for k in used]
                    else:
                        for y in range(n):
                            for x in range(n):
                                exp += [(A1[y][x][p_], p_ == T[T[y][x]][y]) for p_ in range(n)]
                        for i in used:
                            for y in range(n):
                                mem = {T[x][T[y][z]] for x in range(n) if cl_map[x] == i for z in range(n)}
                                exp += [(A2[i][y][q], q in mem) for q in range(n)]
                    for var, member in exp:
                        r = S.solve(assumptions=[-var])
                        checks += 1
                        if member == r:
                            bad += 1
                            print("BAD selftest", law, mode, n, c, var, member, flush=True)
                    S.delete()
                    continue
                U, V = brute_UV(law, T)
                for x in range(n):
                    for u in range(n):
                        for which, var, members in (("U", E.inU[x][u], U[x]), ("V", E.inV[x][u], V[x])):
                            r = S.solve(assumptions=[-var])
                            checks += 1
                            if (u in members) == r:
                                bad += 1
                                print("BAD selftest", law, mode, n, c, which, x, u, "member" if u in members
                                      else "non-member", "assume-false SAT" if r else "assume-false UNSAT", flush=True)
                S.delete()
    print(f"SELFTEST {'PASS' if bad == 0 else 'FAIL'}: {checks} membership checks, {bad} bad", flush=True)
    return bad == 0


def selftest_sb2(trials=8, seed=2):
    """(1) KX exactness against brute force; (2) the ordering clauses accept a pinned table iff, inside every block,
    min KX strictly increases (brute force).  Random tables, pinned T and class map, no law."""
    import random
    from pysat.solvers import Solver
    rnd = random.Random(seed)
    bad = checks = 0
    for law in ("E23337", "E17260", "E23357"):
        for mode in ("col", "row"):
            for _ in range(trials):
                n = rnd.choice([4, 5, 6])
                c = rnd.choice([2, 3])
                cl_map, nxt = [0], 0
                for _x in range(1, n):
                    if nxt < c - 1 and rnd.random() < 0.5:
                        nxt += 1
                    cl_map.append(nxt)
                Fv = [[rnd.randrange(n) for _ in range(c)] for _ in range(n)]
                if mode == "col":
                    T = [[Fv[y][cl_map[x]] for x in range(n)] for y in range(n)]
                else:
                    T = [[Fv[x][cl_map[y]] for x in range(n)] for y in range(n)]
                exp = []
                for x in range(n):
                    if law == "E23357":
                        if mode == "col":
                            vals = {T[x][T[0][z]] for z in range(n)}
                        else:
                            vals = {T[T[0][x]][0]}
                    elif mode == "col":
                        if law == "E23337":
                            vals = {T[z][T[x][z]] for z in range(n)}
                        else:
                            vals = {T[z][T[x][T[z][z]]] for z in range(n)}
                    else:
                        if law == "E23337":
                            vals = {T[T[y][x]][x] for y in range(n)}
                        else:
                            vals = {T[y][x] for y in range(n)}
                    exp.append({cl_map[v] for v in vals})
                for order in (False, True):
                    E, Tv = build(law, mode, c, n, "-", with_law=False)
                    if law == "E23357":
                        KX = add_sb2_e23357(E, mode, n, c, Tv, E.cls, order=order)
                    else:
                        KX = add_sb2(E, law, mode, n, c, Tv, E.cls, order=order)
                    start = 1 if law == "E23357" else 0
                    units = [[Tv[y][x][T[y][x]]] for y in range(n) for x in range(n)]
                    units += [[E.cls[x][cl_map[x]]] for x in range(n)]
                    S = Solver(name="cadical195", bootstrap_with=E.cl + units)
                    r = S.solve()
                    if not order:
                        if not r:
                            bad += 1
                            print("BAD sb2: pinned table UNSAT without ordering", law, mode, flush=True)
                        else:
                            for x in range(n):
                                for k in range(c):
                                    rr = S.solve(assumptions=[-KX[x][k]])
                                    checks += 1
                                    if (k in exp[x]) == rr:
                                        bad += 1
                                        print("BAD sb2 KX", law, mode, n, c, x, k, flush=True)
                    else:
                        want = all(min(exp[x]) < min(exp[x + 1]) for x in range(start, n - 1)
                                   if cl_map[x] == cl_map[x + 1])
                        checks += 1
                        if r != want:
                            bad += 1
                            print("BAD sb2 order", law, mode, n, c, "solver", r, "brute", want, flush=True)
                    S.delete()
    print(f"SELFTEST-SB2 {'PASS' if bad == 0 else 'FAIL'}: {checks} checks, {bad} bad", flush=True)
    return bad == 0


def controls():
    ok = selftest() and selftest_sb2()
    for law, mode, c, n, case, want in [
        ("CTRLRB", "col", 2, 4, "-", "SAT"),          # 2x2 rectangular band
        ("CTRLRB", "col", 2, 6, "-", "SAT"),          # 3x2
        ("CTRLRB", "row", 2, 6, "-", "SAT"),          # 2x3
        ("CTRLRB", "col", 3, 9, "-", "SAT"),          # 3x3
        ("CTRLRB", "row", 4, 16, "-", "SAT"),         # 4x4
        ("E23337", "col", 4, 9, "A", "UNSAT"),        # no model of size <= 11 at all
        ("E23337", "col", 4, 9, "B", "UNSAT"),
        ("E23337", "row", 4, 9, "A", "UNSAT"),
        ("E23337", "row", 5, 10, "B", "UNSAT"),
        ("E17260", "col", 4, 9, "-", "UNSAT"),        # no model of size <= 11 at all
        ("E17260", "row", 4, 9, "-", "UNSAT"),
        ("E23357", "col", 4, 9, "-", "UNSAT"),        # no model of size <= 10 at all
        ("E23357", "row", 4, 9, "-", "UNSAT"),
        ("E23653", "col", 4, 9, "-", "UNSAT"),        # mirror of E23357: no model of size <= 12
    ]:
        r, tab = solve(law, mode, c, n, case, 120)
        good = (r["status"] == want) and (want != "SAT" or r.get("law_ok"))
        if want == "SAT" and good:
            good = (r["ncols"] <= c) if mode == "col" else (r["nrows"] <= c)
        ok &= good
        print(("ok  " if good else "BAD ") + json.dumps(r), flush=True)
    print("CONTROLS", "PASS" if ok else "FAIL", flush=True)
    return ok


def _pdeath(memgb):
    import ctypes, resource, signal
    try:
        ctypes.CDLL("libc.so.6").prctl(1, signal.SIGKILL)          # PR_SET_PDEATHSIG: die with the driver
    except Exception:
        pass
    lim = int(memgb * 2 ** 30)
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        lim = min(lim, hard)
    resource.setrlimit(resource.RLIMIT_AS, (lim, hard))


def _task(t):
    law, mode, c, n, case, secs, sb2 = t
    try:
        return solve(law, mode, c, n, case, secs, sb2=sb2)
    except MemoryError:
        return {"law": law, "mode": mode, "c": c, "n": n, "case": case, "status": "MEMOUT"}, None


def sweep(law, mode, c, nmin, nmax, secs, W, out, memgb=6.0, sb2=False):
    import os
    from multiprocessing import get_context
    if nmax > c * c:
        print(f"note: n <= c^2 = {c * c} by the lemma; nmax lowered from {nmax}", flush=True)
        nmax = c * c
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                d = json.loads(line)
                if d.get("status") in ("UNSAT", "SAT", "CANDIDATE"):
                    done.add((d["law"], d["mode"], d["c"], d["n"], d["case"]))
            except Exception:
                pass
    cases = ("A", "B") if law == "E23337" else ("-",)
    tasks = [(law, mode, c, n, cs, secs, sb2) for n in range(nmin, nmax + 1) for cs in cases
             if (law, mode, c, n, cs) not in done]
    print(f"sweep {law} {mode} c={c} n={nmin}..{nmax}: {len(tasks)} instances, {W} workers", flush=True)
    t0 = time.time()
    cnt = {}
    with get_context("fork").Pool(W, initializer=_pdeath, initargs=(memgb,)) as pool, open(out, "a") as fo:
        for r, tab in pool.imap(_task, tasks, chunksize=1):
            fo.write(json.dumps(r) + "\n")
            fo.flush()
            cnt[r["status"]] = cnt.get(r["status"], 0) + 1
            print(json.dumps(r), flush=True)
            if r["status"] in ("CANDIDATE", "SAT"):
                with open("runs9/fewcol/FOUND.jsonl", "a") as ff:
                    ff.write(json.dumps(dict(r, table=tab)) + "\n")
    print("done", cnt, f"{time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "control":
        sys.exit(0 if controls() else 1)
    elif cmd == "one":
        r, tab = solve(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), sys.argv[6], float(sys.argv[7]),
                       sb2=(len(sys.argv) > 8 and sys.argv[8] == "sb2"))
        print(json.dumps(r))
        if tab is not None:
            print(json.dumps(tab))
    elif cmd == "sweep":
        sweep(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7]),
              int(sys.argv[8]), sys.argv[9], float(sys.argv[10]) if len(sys.argv) > 10 else 6.0,
              sb2=(len(sys.argv) > 11 and sys.argv[11] == "sb2"))
