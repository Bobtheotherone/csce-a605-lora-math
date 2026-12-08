"""mk28.py: round g28 (agent-derived, 2026-12-02 ~12:10).  Adds validated time-free invariants to the base:
  st_FV2  no fv 2-cycle: X1*S=P1, X1*P1=F, X2*F=P2, X2*P2=S             (0 in 4,450 states; SCC scan 1,500 states)
  st_aQb  Y in Y(A,B) (rt or up link), XY its x-value, A*(Y*XY) = B       (0 in 6,990 states with the link)
  st_P3   A*S = B together with X*(X*S) = B                              (0 in 7,750 states, direct scan)
  st_K2, st_K3 (round g27k)
(a) g28/g_*: the generic open family positions of g27g, with these invariants added;
(b) g28/g_st_<N>__f<V>: generic positions of the new invariants themselves (V = w, all others != w), on the same base."""
import os, re, sys
src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
INV = {
 "FV2": (["X1","S","P1","F","X2","P2"], "{p}(X1,S,P1) & {p}(X1,P1,F) & {p}(X2,F,P2) & {p}(X2,P2,S)"),
 "aQb": (["A","B","Y","XY","Q","R1","X1","K1","P1"], "({p}(R1,Y,A) | ({p}(A,X1,K1) & {p}(X1,K1,Y))) & {p}(XY,Y,P1) & {p}(XY,P1,B) & {p}(Y,XY,Q) & {p}(A,Q,B)"),
 "P3": (["A","S","B","X","P"], "{p}(A,S,B) & {p}(X,S,P) & {p}(X,P,B)"),
 "K2": (["Y","C","Q","U","S","Z","P"], "{p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Z,S,P) & {p}(Z,P,U)"),
 "K3": (["C","Y","Y2","D","Q","U","S","Q2","U2","Z","P"], "{p}(C,Y,D) & {p}(C,Y2,D) & {p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Y2,C,Q2) & {p}(C,Q2,U2) & {p}(Z,S,P) & {p}(Z,P,U2)"),
}
def inv(n, p, extra=""):
    vs, body = INV[n]
    return f"![{','.join(vs)}]: ~({body.format(p=p)}{extra})"
add = "".join(f"fof(i_st_{n}, axiom, {inv(n, 'p')}).\n" for n in INV)
idx = []
names = [l.strip() for l in open(os.path.join(src, "index.txt")) if l.strip()]
for nm in names:
    t = open(os.path.join(src, nm + ".p")).read()
    t = re.sub(r"fof\(i_st_K3, axiom,[^\n]*\n", "", t)
    open(os.path.join(out, nm + ".p"), "w").write(t.replace("\nfof(" + nm + ", conjecture,", "\n" + add.rstrip("\n") + "\nfof(" + nm + ", conjecture,", 1))
    idx.append(nm)
base = open(os.path.join(src, names[0] + ".p")).read()
base = re.sub(r"fof\(i_st_K3, axiom,[^\n]*\n", "", base)
base = "\n".join(l for l in base.splitlines() if " conjecture," not in l) + "\n" + add
for n, (vs, body) in INV.items():
    for v in vs:
        others = " & ".join(f"{u} != w" for u in vs if u != v)
        g = f"g_st_{n}__f{v}"
        open(os.path.join(out, g + ".p"), "w").write(base + f"fof({g}, conjecture, {inv(n, 'p2', f' & {v} = w & ' + others)}).\n")
        idx.append(g)
open(os.path.join(out, "index.txt"), "w").write("\n".join(idx) + "\n")
print(len(idx), "problems;", len(names), "family generic +", len(idx) - len(names), "new-invariant generic")
