"""E9663 extension lemma, round 3+ : the E2-ANTICIPATING construction (p9.greedy9663.GA).

In every model of E9663 left multiplication is onto, and if y*d = x then d*(x*(y*x)) = y (law instance x:=y, y:=d, z:=y).
So y lies in M*(x*(y*x)) in every total model: the construction uses Rt+(s) = Rt(s) u Up(s), Up(s) = {y : s = x*(y*x)},
for codes, decodes and level 1, and the virtual instances at level 2.  Every invariant is a template used as an AXIOM for
the old structure S = (p, bth, lt, old) and as a CONJECTURE for the new structure S' = (p2, bth2, lt2, old2).
  python3 gen_ext3.py OUTDIR [--only NAME ...] [--drop NAME ...]
Step: undefined pair (a,b) of old elements; fresh w born as (a,b);
  level 1: y*w := x for every old y with a in Rt+(y) and b = x*(x*y);
  level 2: w*u := x for every u = c*f (product after level 1) with c in Rt+(w) and f = x*(x*w) (after level 1).
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import sys
from pathlib import Path

INV = {
    "fun":       "![X,Y,Z1,Z2]: (({p}(X,Y,Z1) & {p}(X,Y,Z2)) => Z1 = Z2)",
    "dom":       "![X,Y,Z]: ({p}(X,Y,Z) => ({old}(X) & {old}(Y) & {old}(Z)))",
    "bthp":      "![X,Y,Z]: ({bth}(X,Y,Z) => {p}(X,Y,Z))",
    "bthinj":    "![X1,Y1,X2,Y2,Z]: (({bth}(X1,Y1,Z) & {bth}(X2,Y2,Z)) => (X1 = X2 & Y1 = Y2))",
    "wf":        "![X,Y,Z]: ({bth}(X,Y,Z) => ({lt}(X,Z) & {lt}(Y,Z)))",
    "dec":       "![A,B,V]: (({p}(A,B,V) & ~{bth}(A,B,V)) => ?[C,F]: ({bth}(C,F,B) & {rtp}(A,C) & {fv}(A,V,F)))",
    "nolate":    "![A,B,V]: ({bth}(A,B,V) => ~{code}(A,B))",
    "closed":    "![S,T]: (({code}(S,T) & {old}(S)) => ?[V]: {p}(S,T,V))",
    "inj":       "![S,X1,X2,F]: (({fv}(S,X1,F) & {fv}(S,X2,F)) => X1 = X2)",
    "nolfp":     "![R,S]: ~{p}(R,S,S)",
    "codebirth": "![Y,C,X,F,V]: (({rtp}(Y,C) & {fv}(Y,X,F) & {p}(C,F,V)) => {bth}(C,F,V))",
    "noidem":    "![X]: ~{p}(X,X,X)",
    "nosemi":    "![X,Y,Q]: ~({p}(Y,X,Q) & {p}(X,Q,Y))",
    "noxxx":     "![X,Q]: ~({p}(X,X,Q) & {p}(X,Q,X))",
    # round g2: no left multiplication swaps two elements (x*s = q & x*q = s); never seen in simulations
    "noswap":    "![X,S,Q]: ~({p}(X,S,Q) & {p}(X,Q,S))",
    # round g5: no code of s lies in Rt+(s) (never seen in simulations; gives lm_ubirth and u_y*y birth at once)
    "codesep":   "![S,T]: ~({code}(S,T) & {rtp}(S,T))",
}
EXTRA_INV = {}          # filled by --add NAME=FORMULA (templates) for experiments
EXTRA_CONJ = {
    "law":  "![X,Y,Z,C,P,F,U]: (({p}(Z,Y,C) & {p}(X,Y,P) & {p}(X,P,F) & {p}(C,F,U)) => {p}(Y,U,X))",
    "vlaw": "![S,Y,X,F,T]: (({up}(S,Y) & {fv}(S,X,F) & {p}(Y,F,T)) => {p}(S,T,X))",
}
OLD = dict(p="p", bth="bth", rt="rt", up="up", rtp="rtp", fv="fv", code="code", lt="lt", old="old")
NEW = dict(p="p2", bth="bth2", rt="rt2", up="up2", rtp="rtp2", fv="fv2", code="code2", lt="lt2", old="old2")

DEFS_TMPL = r"""
fof(d_{rt}, axiom, ![S,C]: ({rt}(S,C) <=> ?[R]: {p}(R,S,C))).
fof(d_{up}, axiom, ![S,C]: ({up}(S,C) <=> ?[X,Q]: ({p}(C,X,Q) & {p}(X,Q,S)))).
fof(d_{rtp}, axiom, ![S,C]: ({rtp}(S,C) <=> ({rt}(S,C) | {up}(S,C)))).
fof(d_{fv}, axiom, ![S,X,F]: ({fv}(S,X,F) <=> ?[P]: ({p}(X,S,P) & {p}(X,P,F)))).
fof(d_{code}, axiom, ![S,T]: ({code}(S,T) <=> ?[C,F,X]: ({bth}(C,F,T) & {rtp}(S,C) & {fv}(S,X,F)))).
"""
STEP = r"""
fof(lt_irr, axiom, ![X]: ~lt(X,X)).
fof(lt_tr, axiom, ![X,Y,Z]: ((lt(X,Y) & lt(Y,Z)) => lt(X,Z))).
fof(lt_dom, axiom, ![X,Y]: (lt(X,Y) => (old(X) & old(Y)))).
% ---------------- the step
fof(s_new, axiom, (old(a) & old(b) & ~old(w))).
fof(s_undef, axiom, ![V]: ~p(a,b,V)).
fof(d_yy, axiom, ![Y]: (yy(Y) <=> (old(Y) & rtp(Y,a) & ?[X]: fv(Y,X,b)))).
fof(d_p1, axiom, ![X,Y,Z]: (p1(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b))))).
fof(d_rtw, axiom, ![C]: (rtw(C) <=> (?[R]: p1(R,w,C) | ?[X,Q]: (p1(C,X,Q) & p1(X,Q,w))))).
fof(d_fvw, axiom, ![X,F]: (fvw(X,F) <=> ?[P]: (p1(X,w,P) & p1(X,P,F)))).
fof(d_l2, axiom, ![U,X]: (l2(U,X) <=> ?[C,F]: (rtw(C) & fvw(X,F) & p1(C,F,U)))).
fof(d_p2, axiom, ![X,Y,Z]: (p2(X,Y,Z) <=> (p1(X,Y,Z) | (X = w & l2(Y,Z))))).
fof(d_bth2, axiom, ![X,Y,Z]: (bth2(X,Y,Z) <=> (bth(X,Y,Z) | (X = a & Y = b & Z = w)))).
fof(d_old2, axiom, ![X]: (old2(X) <=> (old(X) | X = w))).
fof(d_lt2, axiom, ![X,Y]: (lt2(X,Y) <=> (lt(X,Y) | (old(X) & Y = w)))).
"""


def build(inv):
    ax = "\n".join(f"fof(i_{n}, axiom, {t.format(**OLD)})." for n, t in inv.items())
    return ("% ---------------- definitions for S" + DEFS_TMPL.format(**OLD) + STEP +
            "% ---------------- definitions for S'" + DEFS_TMPL.format(**NEW) +
            "% ---------------- invariants of S\n" + ax + "\n")


def main():
    args = sys.argv[1:]
    out = Path(args[0])

    def opt(name):
        if name not in args:
            return []
        i = args.index(name) + 1
        r = []
        while i < len(args) and not args[i].startswith("--"):
            r.append(args[i]); i += 1
        return r
    only, drop = opt("--only"), set(opt("--drop"))
    for item in opt("--add"):
        k, v = item.split("=", 1)
        EXTRA_INV[k] = v
    inv = {k: v for k, v in {**INV, **EXTRA_INV}.items() if k not in drop}
    out.mkdir(parents=True, exist_ok=True)
    base = build(inv)
    n = 0
    for name, t in {**inv, **EXTRA_CONJ}.items():
        if only and name not in only:
            continue
        (out / f"c_{name}.p").write_text(f"% E9663 extension lemma (anticipating step): is '{name}' preserved?\n" + base +
                                         f"fof(c_{name}, conjecture, {t.format(**NEW)}).\n")
        n += 1
    print("wrote", n, "problems to", out)


if __name__ == "__main__":
    main()
