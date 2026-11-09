"""Cross-check the recursive procedure (R) against naive forward chaining (F) on
subtree-closed universes, and check structural lemmas on every derived C-fact."""
import sys, time
import tt


def check(k, N):
    t0 = time.time()
    U = tt.trees_upto(N, k)
    Cf, rounds, Sidx = tt.fc_lfp(U)
    t1 = time.time()
    shapes = [b for b in U if type(b) is tuple and type(b[0]) is tuple]
    mism = 0
    nexc = 0
    nonfunc_F = 0
    lemma1_bad = 0
    phantom_w = phantom_u = phantom_any = 0
    examples = []
    for b in shapes:
        a = b[0][0]
        F = Cf.get((a, b), set())
        R = set(tt.c_outputs(a, b))
        if F != R:
            mism += 1
            if len(examples) < 5:
                examples.append(("MISMATCH", tt.show(a), tt.show(b), [tt.show(v) for v in F], [tt.show(v) for v in R]))
        if len(F) > 1:
            nonfunc_F += 1
        if F:
            nexc += 1
            o = next(iter(F))
            if not (tt.proper_subtree(a, b) and tt.proper_subtree(o, b)):
                lemma1_bad += 1
            (aa, w), u = b
            pw = (w == (o, a)) and tt.op(o, a) != w
            # genuine z-witnesses for S(z,a,u): z with S(z,a,u) AND z.a == u
            gen = False
            if type(u) is tuple and u[1] == a and tt.op(u[0], a) == u:
                gen = True
            if type(a) is tuple and type(a[0]) is tuple and tt.C(a[0][0], a, u):
                gen = True
            pu = not gen
            phantom_w += pw
            phantom_u += pu
            phantom_any += (pw or pu)
            if (pw or pu) and len(examples) < 8:
                examples.append(("phantom" + ("W" if pw else "") + ("U" if pu else ""), tt.show(a), tt.show(b), tt.show(o)))
    # also any F fact not of the (a = b.left.left) form? (impossible by construction, check anyway)
    stray = sum(1 for (a, b) in Cf if not (type(b) is tuple and type(b[0]) is tuple and b[0][0] == a))
    # S(z,y,y) never holds in F
    syy = sum(1 for (y, out), firsts in Sidx.items() if out == y and firsts)
    print(f"k={k} atoms, <= {N} pairings: |U|={len(U)} shapes={len(shapes)} FC rounds={rounds} "
          f"FC time={t1 - t0:.1f}s total={time.time() - t0:.1f}s")
    print(f"   exceptional pairs (a,b) in U: {nexc}; R/F mismatches: {mism}; F non-functional: {nonfunc_F}; "
          f"Lemma1 (a,o proper subtrees of b) violations: {lemma1_bad}; stray F facts: {stray}; S(z,y,y) facts: {syy}")
    print(f"   C-facts using a phantom S-fact: via w: {phantom_w}, via u (no genuine z): {phantom_u}, either: {phantom_any}")
    for e in examples[:8]:
        print("   ", e)
    sys.stdout.flush()
    return mism == 0 and nonfunc_F == 0 and lemma1_bad == 0 and stray == 0 and syy == 0


if __name__ == "__main__":
    ok = True
    for (k, N) in [(2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (4, 4), (1, 9), (2, 8)]:
        ok &= check(k, N)
        tt.clear_caches()
    print("ALL FC CHECKS OK" if ok else "FC CHECK FAILURES")
