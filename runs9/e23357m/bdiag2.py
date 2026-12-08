"""bdiag2.py: rerun bmodel2 (seed, triples) and explain the first law failure: rules used at each inner product."""
import sys
seed, NT, MAXSZ, WHICH = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
src = open("bmodel2.py").read()
main = src.split('if __name__ == "__main__":')[1]
lib = src.split('if __name__ == "__main__":')[0]
exec(lib)
def tree(t, d=5):
    if t < 0: return "?"
    if L[t] < 0: return f"g{t}"
    if d == 0: return f"#{t}"
    return f"[{tree(L[t], d-1)},{tree(R[t], d-1)}]"
def why(a, b):
    r = MUL.get((a, b))
    if r is None: return "n/a"
    if formal(r) and L[r] == a and R[r] == b: return "formal"
    out = []
    if formal(a):
        u, y = L[a], R[a]
        if formal(b) and MUL.get((y, L[b])) == u and IMG.get((y, R[b])): out.append(f"A[x={L[b]}]")
        if formal(r) and MUL.get((R[r], b)) == L[r] and MUL.get((y, r)) == u: out.append(f"P[x={r}=(yx*b)*yx, yx={R[r]}]")
    return (" ".join(out) or "??") + f" -> {r}"
cnt = [0]
def report(x, y, z, a, p, c, d, v):
    print(f"FAIL x={x} {tree(x)}\n     y={y} {tree(y)}\n     z={z} {tree(z, 2)}")
    print(f"  a=y*x={a} {tree(a)} via {why(y, x)}")
    print(f"  p=a*y={p} {tree(p)} via {why(a, y)}")
    print(f"  c=y*z={c} via {why(y, z)};  d=x*c={d} via {why(x, c)};  p*d={v} via {why(p, d)}")
    if formal(a):
        u, yy = L[a], R[a]
        print(f"  for p=a*y: u=L[a]={u} {tree(u, 4)}, R[a]={yy} {tree(yy, 4)}; key {p}: R[a]*key={MUL.get((yy, p))} (u={u})")
        if formal(p): print(f"     key P-shape: L[p]={L[p]} {tree(L[p],3)}, R[p]={R[p]} {tree(R[p],3)}, R[p]*y={MUL.get((R[p], y))} vs L[p]")
main = main.replace("if bad <= 2: print(", "if bad == WHICH: report(x, y, z, a, p, c, d, v)\n                if bad <= 0: print(")
import textwrap
main = textwrap.dedent(main)
exec(main.replace("seed, NT, MAXSZ = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])", f"seed, NT, MAXSZ = {seed}, {NT}, {MAXSZ}"))
