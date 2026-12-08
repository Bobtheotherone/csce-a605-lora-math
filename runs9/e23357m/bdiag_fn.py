def tree(t, d=4):
    if L[t] < 0: return f"g{t}"
    if d == 0: return f"#{t}"
    return f"[{tree(L[t], d-1)},{tree(R[t], d-1)}]"
def why(a, b):
    """which rule reduced a*b"""
    r = MUL.get((a, b))
    if r is None: return "not computed"
    if formal(r) and L[r] == a and R[r] == b: return "formal"
    out = []
    if formal(a) and formal(b):
        u, y = L[a], R[a]; x, c = L[b], R[b]
        if MUL.get((y, x)) == u and IMG.get((y, c)): out.append(f"A key x={x} (u={u}, y={y}, c={c})")
    if formal(a) and formal(L[a]) and L[L[a]] == R[a]:
        v = R[L[a]]
        if formal(v) and MUL.get((R[v], b)) == L[v]: out.append(f"B' key v={v}")
    return " | ".join(out) + f" -> {r}"
def DIAG(x, y, z, a, p, c, d, v):
    print("FAIL x =", x, tree(x)); print("     y =", y, tree(y)); print("     z =", z, tree(z, 2))
    print("  a = y*x =", a, tree(a), "  via", why(y, x))
    print("  p = a*y =", p, "via", why(a, y))
    print("  c = y*z =", c, "via", why(y, z)); print("  d = x*c =", d, "via", why(x, c))
    print("  p*d =", v, "via", why(p, d))
    # unfold the reduction of y*x
    if formal(y) and formal(x):
        u, yy = L[y], R[y]; xk, cc = L[x], R[x]
        print("  y = [u,y''] with u =", u, tree(u, 3), " y'' =", yy, tree(yy, 3))
        print("  x = [x',c] with x' =", xk, tree(xk, 3), " c =", cc, tree(cc, 3))
        print("  y''*x' =", MUL.get((yy, xk)), "via", why(yy, xk), "; img(y'',c) =", IMG.get((yy, cc)))
