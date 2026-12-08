"""Generate the TPTP problems of the E9663 extension lemma, round 2+: every invariant is written once as a template and
used as an AXIOM for the old structure S = (p, bth, lt) and as a CONJECTURE for the new structure S' = (p2, bth2, lt2).
  python gen_ext2.py OUTDIR [--only NAME ...]
The step (must match p9/greedy9663.py): undefined pair (a,b) (both old), fresh w born as (a,b); level 1: y*w := x for
every old y with a in Rt(y) and b = x*(x*y); level 2: w*U := X for every instance (X, w, Z) completed by level 1.
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import sys
from pathlib import Path

# ---------------------------------------------------------------- invariants (templates)
INV = {
    "fun":       "![X,Y,Z1,Z2]: (({p}(X,Y,Z1) & {p}(X,Y,Z2)) => Z1 = Z2)",
    "dom":       "![X,Y,Z]: ({p}(X,Y,Z) => ({old}(X) & {old}(Y) & {old}(Z)))",
    "bthp":      "![X,Y,Z]: ({bth}(X,Y,Z) => {p}(X,Y,Z))",
    "bthinj":    "![X1,Y1,X2,Y2,Z]: (({bth}(X1,Y1,Z) & {bth}(X2,Y2,Z)) => (X1 = X2 & Y1 = Y2))",
    "wf":        "![X,Y,Z]: ({bth}(X,Y,Z) => ({lt}(X,Z) & {lt}(Y,Z)))",
    "dec":       "![A,B,V]: (({p}(A,B,V) & ~{bth}(A,B,V)) => ?[C,F]: ({bth}(C,F,B) & {rt}(A,C) & {fv}(A,V,F)))",
    "nolate":    "![A,B,V]: ({bth}(A,B,V) => ~{code}(A,B))",
    "closed":    "![S,T]: (({code}(S,T) & {old}(S)) => ?[V]: {p}(S,T,V))",
    "inj":       "![S,X1,X2,F]: (({fv}(S,X1,F) & {fv}(S,X2,F)) => X1 = X2)",
    "nolfp":     "![R,S]: ~{p}(R,S,S)",
    "codebirth": "![Y,C,X,F,V]: (({rt}(Y,C) & {fv}(Y,X,F) & {p}(C,F,V)) => {bth}(C,F,V))",
    "noidem":    "![X]: ~{p}(X,X,X)",
    "nosemi":    "![X,Y,Q]: ~({p}(Y,X,Q) & {p}(X,Q,Y))",
    "noxxx":     "![X,Q]: ~({p}(X,X,Q) & {p}(X,Q,X))",
    # Q: if u = x*(y*x) exists and t is born as (y, f) with f in F(u), then y in Rt(u)  (holds in simulations; 'maturity')
    "q":         "![Y,X,Q,U,T,F,X2]: (({p}(Y,X,Q) & {p}(X,Q,U) & {bth}(Y,F,T) & {fv}(U,X2,F)) => {rt}(U,Y))",
}
# derived property: only a conjecture (it follows from the invariants), never an axiom
EXTRA_CONJ = {
    "law":       "![X,Y,Z,C,P,F,U]: (({p}(Z,Y,C) & {p}(X,Y,P) & {p}(X,P,F) & {p}(C,F,U)) => {p}(Y,U,X))",
}
OLD = dict(p="p", bth="bth", rt="rt", fv="fv", code="code", lt="lt", old="old")
NEW = dict(p="p2", bth="bth2", rt="rt2", fv="fv2", code="code2", lt="lt2", old="old2")

DEFS = r"""
% ---------------- definitions for S
fof(d_rt, axiom, ![S,C]: (rt(S,C) <=> ?[R]: p(R,S,C))).
fof(d_fv, axiom, ![S,X,F]: (fv(S,X,F) <=> ?[P]: (p(X,S,P) & p(X,P,F)))).
fof(d_code, axiom, ![S,T]: (code(S,T) <=> ?[C,F,X]: (bth(C,F,T) & rt(S,C) & fv(S,X,F)))).
fof(lt_irr, axiom, ![X]: ~lt(X,X)).
fof(lt_tr, axiom, ![X,Y,Z]: ((lt(X,Y) & lt(Y,Z)) => lt(X,Z))).
fof(lt_dom, axiom, ![X,Y]: (lt(X,Y) => (old(X) & old(Y)))).
% ---------------- the step
fof(s_new, axiom, (old(a) & old(b) & ~old(w))).
fof(s_undef, axiom, ![V]: ~p(a,b,V)).
fof(d_yy, axiom, ![Y]: (yy(Y) <=> (old(Y) & rt(Y,a) & ?[X]: fv(Y,X,b)))).
fof(d_p1, axiom, ![X,Y,Z]: (p1(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b))))).
fof(d_l2, axiom, ![U,X]: (l2(U,X) <=> ?[Z,C,P,F]: (p1(Z,w,C) & p1(X,w,P) & p1(X,P,F) & p1(C,F,U)))).
fof(d_p2, axiom, ![X,Y,Z]: (p2(X,Y,Z) <=> (p1(X,Y,Z) | (X = w & l2(Y,Z))))).
fof(d_bth2, axiom, ![X,Y,Z]: (bth2(X,Y,Z) <=> (bth(X,Y,Z) | (X = a & Y = b & Z = w)))).
fof(d_old2, axiom, ![X]: (old2(X) <=> (old(X) | X = w))).
fof(d_lt2, axiom, ![X,Y]: (lt2(X,Y) <=> (lt(X,Y) | (old(X) & Y = w)))).
% ---------------- definitions for S'
fof(d_rt2, axiom, ![S,C]: (rt2(S,C) <=> ?[R]: p2(R,S,C))).
fof(d_fv2, axiom, ![S,X,F]: (fv2(S,X,F) <=> ?[P]: (p2(X,S,P) & p2(X,P,F)))).
fof(d_code2, axiom, ![S,T]: (code2(S,T) <=> ?[C,F,X]: (bth2(C,F,T) & rt2(S,C) & fv2(S,X,F)))).
"""


def build(extra_axioms=""):
    ax = "\n".join(f"fof(i_{n}, axiom, {t.format(**OLD)})." for n, t in INV.items())
    return DEFS + "% ---------------- invariants of S\n" + ax + "\n" + extra_axioms + "\n"


def main():
    out = Path(sys.argv[1])
    only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else None
    out.mkdir(parents=True, exist_ok=True)
    base = build()
    n = 0
    for name, t in {**INV, **EXTRA_CONJ}.items():
        if only and name not in only:
            continue
        (out / f"c_{name}.p").write_text(f"% E9663 extension lemma: is invariant '{name}' preserved by the step?\n" + base +
                                         f"fof(c_{name}, conjecture, {t.format(**NEW)}).\n")
        n += 1
    print("wrote", n, "problems to", out)


if __name__ == "__main__":
    main()
