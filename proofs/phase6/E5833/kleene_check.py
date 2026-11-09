"""Cross-check the recursive algorithm against a naive Kleene iteration of the
least fixed point on a finite subtree-closed universe U.

Justification that restricting to U is exact: any witness pair (z,w) for C(a,<o,<a,u>>,o)
satisfies w in sub(u) or sub(a) and z in sub(w) or sub(o) (directly from the shapes
forced by S), so witnesses are subtrees of b, hence in U. But we do NOT use that
reduction in the iteration below: in mode 'all', z and w range over ALL of U.
"""
import sys, time
import tt

def kleene(U, mode):
    Uset = set(U)
    cands = [b for b in U if type(b) is tuple and type(b[1]) is tuple]
    Cset = set()  # b in Cset  <=>  C(left(right(b)), b, left(b))

    def Ck(a, b, o):  # C_k(a,b,o)
        return (b in Cset) and b[1][0] == a and b[0] == o

    def Sk(a, b, o):
        return o == (a, b) or (type(b) is tuple and type(b[1]) is tuple and Ck(a, b, o))

    it = 0
    while True:
        it += 1
        new = set()
        for b in cands:
            o, (a, u) = b
            if mode == 'all':
                W = U
            else:  # subtrees of b
                W = subtrees(b)
            found = False
            for w in W:
                if not Sk(w, a, u):
                    continue
                for z in W:
                    if Sk(z, o, w):
                        found = True
                        break
                if found:
                    break
            if found:
                new.add(b)
        if new == Cset:
            break
        Cset = new
    return Cset, it, len(cands)

def subtrees(t):
    out = []
    st = [t]
    seen = set()
    while st:
        s = st.pop()
        if s in seen:
            continue
        seen.add(s)
        out.append(s)
        if type(s) is tuple:
            st.append(s[0]); st.append(s[1])
    return out

def run(atoms, maxp, mode):
    t0 = time.time()
    U = tt.all_trees(atoms, maxp)
    Cset, it, nc = kleene(U, mode)
    mism = 0
    nexc = 0
    for b in U:
        if type(b) is tuple and type(b[1]) is tuple:
            a = b[1][0]
            r = tt.exc(a, b)
            nexc += r
            if r != (b in Cset):
                mism += 1
                if mism < 5:
                    print('MISMATCH', b, r, b in Cset)
            # also: exc must be false for any other first argument
        # spot check: exc(a', b) false whenever a' != left(right(b))
    print(f'atoms={len(atoms)} maxpairs={maxp} mode={mode}: |U|={len(U)} shaped b={nc} '
          f'lfp size={len(Cset)} algo exc={nexc} iterations={it} mismatches={mism} ({time.time()-t0:.1f}s)')
    # depth stats: how many exceptional b need a nested exception
    nested = 0
    for b in Cset:
        o, (a, u) = b
        # does every witness use a nested C?  (count b where free-only witnesses fail)
        free_only = (type(u) is tuple and u[1] == a and type(u[0]) is tuple and u[0][1] == o)
        if not free_only:
            nested += 1
    print(f'   exceptional b requiring a nested exceptional witness: {nested}')
    return mism

if __name__ == '__main__':
    bad = 0
    bad += run([0, 1], 5, 'all')
    bad += run([0, 1, 2], 4, 'all')
    bad += run([0, 1], 7, 'sub')
    bad += run([0, 1, 2], 6, 'sub')
    print('TOTAL MISMATCHES', bad)
