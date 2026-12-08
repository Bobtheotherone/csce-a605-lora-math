"""Generate the TPTP problems of the E9663 extension lemma (one conjecture per file).
Old structure S: p(X,Y,Z) = 'X*Y = Z defined', bth(X,Y,Z) = 'Z was born as the product (X,Y)'.
Step: undefined pair (a,b), fresh w born as (a,b); level 1: y*w := x_y for y in Y; level 2: w*U := X for every instance
(X, w, Z) completed by level 1.  New structure p2, bth2.  Conjectures: the invariants for (p2, bth2) and law closure.
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else ".")
BASE = r"""
% ---------------- old structure S
fof(dom_p, axiom, ![X,Y,Z]: (p(X,Y,Z) => (old(X) & old(Y) & old(Z)))).
fof(bth_p, axiom, ![X,Y,Z]: (bth(X,Y,Z) => p(X,Y,Z))).
fof(p_fun, axiom, ![X,Y,Z1,Z2]: ((p(X,Y,Z1) & p(X,Y,Z2)) => Z1 = Z2)).
fof(bth_inj, axiom, ![X1,Y1,X2,Y2,Z]: ((bth(X1,Y1,Z) & bth(X2,Y2,Z)) => (X1 = X2 & Y1 = Y2))).
fof(gen_old, axiom, ![X]: (gen(X) => old(X))).
fof(gen_nb, axiom, ![X,Y,Z]: (gen(Z) => ~bth(X,Y,Z))).
fof(born, axiom, ![Z]: ((old(Z) & ~gen(Z)) => ?[X,Y]: bth(X,Y,Z))).
fof(d_rt, axiom, ![S,C]: (rt(S,C) <=> ?[R]: p(R,S,C))).
fof(d_fv, axiom, ![S,X,F]: (fv(S,X,F) <=> ?[P]: (p(X,S,P) & p(X,P,F)))).
fof(d_code, axiom, ![S,T]: (code(S,T) <=> ?[C,F,X]: (bth(C,F,T) & rt(S,C) & fv(S,X,F)))).
% invariants of S
fof(i2, axiom, ![A,B,V]: ((p(A,B,V) & ~bth(A,B,V)) => ?[C,F]: (bth(C,F,B) & rt(A,C) & fv(A,V,F)))).
fof(i3, axiom, ![A,B,V]: (bth(A,B,V) => ~code(A,B))).
fof(i4, axiom, ![S,T]: (code(S,T) => ?[V]: p(S,T,V))).
fof(i5, axiom, ![S,X1,X2,F]: ((fv(S,X1,F) & fv(S,X2,F)) => X1 = X2)).
fof(i6, axiom, ![R,S]: ~p(R,S,S)).
fof(i7, axiom, ![Y,C,X,F,V]: ((rt(Y,C) & fv(Y,X,F) & p(C,F,V)) => bth(C,F,V))).
%EXTRA%
% ---------------- the step: undefined pair (a,b), fresh w
fof(s_new, axiom, (old(a) & old(b) & ~old(w) & ~gen(w))).
fof(s_undef, axiom, ![V]: ~p(a,b,V)).
fof(d_yy, axiom, ![Y]: (yy(Y) <=> (old(Y) & rt(Y,a) & ?[X]: fv(Y,X,b)))).
fof(d_p1, axiom, ![X,Y,Z]: (p1(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b))))).
fof(d_l2, axiom, ![U,X]: (l2(U,X) <=> ?[Z,C,P,F]: (p1(Z,w,C) & p1(X,w,P) & p1(X,P,F) & p1(C,F,U)))).
fof(d_p2, axiom, ![X,Y,Z]: (p2(X,Y,Z) <=> (p1(X,Y,Z) | (X = w & l2(Y,Z))))).
fof(d_bth2, axiom, ![X,Y,Z]: (bth2(X,Y,Z) <=> (bth(X,Y,Z) | (X = a & Y = b & Z = w)))).
fof(d_rt2, axiom, ![S,C]: (rt2(S,C) <=> ?[R]: p2(R,S,C))).
fof(d_fv2, axiom, ![S,X,F]: (fv2(S,X,F) <=> ?[P]: (p2(X,S,P) & p2(X,P,F)))).
fof(d_code2, axiom, ![S,T]: (code2(S,T) <=> ?[C,F,X]: (bth2(C,F,T) & rt2(S,C) & fv2(S,X,F)))).
"""
CONJ = {
  "c1_fun":  "![X,Y,Z1,Z2]: ((p2(X,Y,Z1) & p2(X,Y,Z2)) => Z1 = Z2)",
  "c2_dec":  "![A,B,V]: ((p2(A,B,V) & ~bth2(A,B,V)) => ?[C,F]: (bth2(C,F,B) & rt2(A,C) & fv2(A,V,F)))",
  "c3_nolate": "![A,B,V]: (bth2(A,B,V) => ~code2(A,B))",
  "c4_closed": "![S,T]: (code2(S,T) => ?[V]: p2(S,T,V))",
  "c5_inj":  "![S,X1,X2,F]: ((fv2(S,X1,F) & fv2(S,X2,F)) => X1 = X2)",
  "c6_nolfp": "![R,S]: ~p2(R,S,S)",
  "c7_codebirth": "![Y,C,X,F,V]: ((rt2(Y,C) & fv2(Y,X,F) & p2(C,F,V)) => bth2(C,F,V))",
  "c9_law":  "![X,Y,Z,C,P,F,U]: ((p2(Z,Y,C) & p2(X,Y,P) & p2(X,P,F) & p2(C,F,U)) => p2(Y,U,X))",
}
EXTRA = sys.argv[2] if len(sys.argv) > 2 else ""
extra_text = Path(EXTRA).read_text() if EXTRA else ""
OUT.mkdir(parents=True, exist_ok=True)
for name, c in CONJ.items():
    (OUT / f"{name}.p").write_text(f"% E9663 extension lemma, conjecture {name}\n" + BASE.replace("%EXTRA%", extra_text) +
                                   f"fof({name}, conjecture, {c}).\n")
print("wrote", len(CONJ), "files to", OUT)
