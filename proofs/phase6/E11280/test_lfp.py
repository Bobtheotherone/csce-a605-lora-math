"""Cross-check recursive decision procedure vs brute-force least fixed point (numpy) on all of U,
and vs per-pair set-based LFP on U x U.  Usage: test_lfp.py natoms maxp"""
import sys, time
import numpy as np
sys.path.insert(0, r"C:\Users\dimen\AppData\Local\Temp\claude\19cd19359377df48\f5ce81ed-2ce6-42cd-abe2-11f701434e24\scratchpad\verify_E11280")
import e11280 as M

natoms = int(sys.argv[1]); maxp = int(sys.argv[2])
M.init_store(natoms)
U = M.build_U(natoms, maxp)
n = len(U)
print(f"U: {natoms} atoms, <= {maxp} pairings: {n} trees")
t0 = time.time()
C, it, (A, B, W, UU), pos = M.numpy_lfp(U)
print(f"numpy LFP: {it} iterations, {time.time()-t0:.1f}s, #C-triples = {int(C.sum())}, #b-shapes = {len(A)}")

# functionality of the LFP C
cnt = C.sum(axis=2)
print("max #o per (a,b) in LFP:", int(cnt.max()))
assert cnt.max() <= 1

# compare C[a,b,o] with Cr on every (a,b,o) where b has shape <<a,_>,_> (elsewhere both are false by construction)
mism = 0; checked = 0
for m in range(len(A)):
    a = U[A[m]]; b = U[B[m]]
    for k, o in enumerate(U):
        checked += 1
        if bool(C[A[m], B[m], k]) != M.Cr(a, b, o):
            mism += 1
# also check Cr is false when b has the shape but a is not its left-left child, on a sample of all triples
false_pos = 0
for j, b in enumerate(U):
    for i, a in enumerate(U):
        if M.L[b] >= 0 and M.L[M.L[b]] == a:
            continue
        # Cr must be False for every o; Cr returns False before looking at o, test one o
        if M.Cr(a, b, U[0]) or M.Cr(a, b, b):
            false_pos += 1
print(f"Cr vs LFP on shaped triples: checked {checked}, mismatches {mism}; unshaped false-positives {false_pos}")

# S and E vs LFP
Sm = 0; Em = 0
Cany = C.any(axis=0)
for i, a in enumerate(U):
    for j, b in enumerate(U):
        # E(a,w): exists z in U. S(z,a,w);  for w in U
        eb = M.Er(a, b)
        el = bool(Cany[i, j]) or any(M.IDX.get((z, a)) == b for z in [M.L[b]] if z >= 0)
        if eb != el:
            Em += 1
print(f"Er vs LFP-derived E on U x U: mismatches {Em}")

# products: recursive vs numpy-LFP vs per-pair set-LFP
mm1 = 0; mm2 = 0; nexc = 0; depth = {}
for i, a in enumerate(U):
    for j, b in enumerate(U):
        v, e = M.mul(a, b)
        os_ = np.nonzero(C[i, j])[0]
        if e:
            nexc += 1
            d = M.depthC(a, b, v); depth[d] = depth.get(d, 0) + 1
            if len(os_) != 1 or U[os_[0]] != v:
                mm1 += 1
        else:
            if len(os_) != 0:
                mm1 += 1
        v2, e2 = M.mul_lfp(a, b)
        if (v2, e2) != (v, e):
            mm2 += 1
print(f"products on U x U ({n*n}): exceptional {nexc} (by C-depth {depth}); rec vs numpy-LFP mismatches {mm1}; rec vs set-LFP mismatches {mm2}")
ex = [(a, b) for a in U for b in U if M.mul(a, b)[1]][:5]
for a, b in ex:
    print("  example exceptional:", M.show(a), ".", M.show(b), "=", M.show(M.mul(a, b)[0]))
