"""E9663 extension lemma, round g9: HISTORICAL (course-of-values) invariants.

Fact used (holds for the step of gen_ext3 by construction): every step creates ONE new element w and defines only
products that involve w (a*b = w, y*w = x_y, w*u = y). Hence the structure right after the birth of t is exactly the
restriction of the current S to the elements created up to t. With a creation order ct this makes every past state
expressible in the current S, so the step lemmas AT EVERY PAST BIRTH can be carried as invariants:
  hist_L:  for every t born as (c,f), lemma L holds for the pending pair (c,f) in S restricted to {e : ct(e,t)}.
Their preservation is easy (old t: the restriction is unchanged; t = w: it is the layer-1 lemma L(a,b) itself), and the
layer-1 lemmas L(a,b) must now be proved from INV + CT + DCHAR + HIST, i.e. only the induction STEP is left to the prover.
Invariants added to the g5 set:
  CT    creation-time typing of products (gen_ext8.CT, machine-tested on 2.5M decodes);
  DCHAR the L1 decodes into t are exactly the level-1 set of t's birth pair, with the decoded values;
  HIST  hist_<L> for every layer-1 lemma L of gen_ext5.L1.
Outputs: g9/q_<L>.p (layer-1 lemma L(a,b) from INV+CT+DCHAR+HIST), g9/c_<inv>.p (preservation of the new invariants,
axioms incl. layer-1 + layer-2 lemmas), g9/axcons.p (consistency).
  python3 gen_ext9.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402

TIMEDEFS = r"""
% ---------------- time-relativised relations: S restricted to the elements created before {T}  (suffix {s})
fof(d_pT{s}, axiom, ![X,Y,Z,TT]: (pT{s}(X,Y,Z,TT) <=> ({p}(X,Y,Z) & {ct}(X,TT) & {ct}(Y,TT) & {ct}(Z,TT)))).
fof(d_bthT{s}, axiom, ![X,Y,Z,TT]: (bthT{s}(X,Y,Z,TT) <=> ({bth}(X,Y,Z) & {ct}(Z,TT)))).
fof(d_rtT{s}, axiom, ![S,C,TT]: (rtT{s}(S,C,TT) <=> ?[R]: pT{s}(R,S,C,TT))).
fof(d_upT{s}, axiom, ![S,C,TT]: (upT{s}(S,C,TT) <=> ?[X,Q]: (pT{s}(C,X,Q,TT) & pT{s}(X,Q,S,TT)))).
fof(d_rtpT{s}, axiom, ![S,C,TT]: (rtpT{s}(S,C,TT) <=> (rtT{s}(S,C,TT) | upT{s}(S,C,TT)))).
fof(d_fvT{s}, axiom, ![S,X,F,TT]: (fvT{s}(S,X,F,TT) <=> ?[P]: (pT{s}(X,S,P,TT) & pT{s}(X,P,F,TT)))).
fof(d_yyT{s}, axiom, ![Y,TT]: (yyT{s}(Y,TT) <=> ?[C,F]: ({bth}(C,F,TT) & {ct}(Y,TT) & rtpT{s}(Y,C,TT) & ?[X]: fvT{s}(Y,X,F,TT)))).
"""
DCHAR = {
    # an L1 decode s*t (s older than t) comes from t's level 1: s was in Y(c_t,f_t) then, with decoded value v
    "dchar1": "![S,TT,V]: (({p}(S,TT,V) & ~{bth}(S,TT,V) & {ct}(S,TT)) => (yyT{s}(S,TT) & ?[C,F]: ({bth}(C,F,TT) & fvT{s}(S,V,F,TT))))",
    # every member of Y(c_t,f_t) at t's birth has its L1 decode into t
    "dchar2": "![S,TT]: (yyT{s}(S,TT) => ?[V]: ({p}(S,TT,V) & ~{bth}(S,TT,V)))",
}
PRED = ("p", "bth", "yy", "fv", "rtp", "rt", "up")


def relativise(f):
    """L(a,b) written with p, bth, yy, fv, rtp, rt, up and constants a, b  ->  the same at time TT for pair (TA,TB)."""
    out, i = [], 0
    stack = []
    while i < len(f):
        m = re.match(r"([a-z][a-z0-9_]*)\(", f[i:])
        if m and m.group(1) in PRED and (i == 0 or not (f[i - 1].isalnum() or f[i - 1] == "_")):
            nm = m.group(1)
            out.append({"p": "pT", "bth": "bthT", "yy": "yyT", "fv": "fvT", "rtp": "rtpT", "rt": "rtT", "up": "upT"}[nm] + "(")
            stack.append(True); i += len(m.group(0)); continue
        ch = f[i]
        if ch == "(":
            stack.append(False); out.append(ch)
        elif ch == ")":
            if stack.pop():
                out.append(",TT)")
            else:
                out.append(ch)
        else:
            out.append(ch)
        i += 1
    s = "".join(out)
    s = re.sub(r"(?<![A-Za-z0-9_])a(?![A-Za-z0-9_])", "TA", s)
    s = re.sub(r"(?<![A-Za-z0-9_])b(?![A-Za-z0-9_])", "TB", s)
    return s


def hist(Lname):
    body = relativise(g5.L1[Lname])
    # yyT(Y,TT) is defined from TT's own birth pair; tie (TA,TB) to it
    return f"![TT,TA,TB]: ({{bth}}(TA,TB,TT) => ({body}))"


def fmt(t, n, s):
    return t.replace("{s}", s).format(**n)


def base9(with_lemmas):
    OLD8, NEW8 = g8.OLD8, g8.NEW8
    b = g.build(g.INV) + g8.D_CT2
    b += "% ---- creation-time typing (round g8)\n" + "".join(f"fof(i_{k}, axiom, {v.format(**OLD8)}).\n" for k, v in g8.CT.items())
    b += TIMEDEFS.replace("{s}", "").replace("{T}", "TT").replace("{p}", "p").replace("{bth}", "bth").replace("{ct}", "ct")
    b += TIMEDEFS.replace("{s}", "2").replace("{T}", "TT").replace("{p}", "p2").replace("{bth}", "bth2").replace("{ct}", "ct2")
    b += "% ---- L1-decode characterisation (round g9)\n" + "".join(f"fof(i_{k}, axiom, {fmt(v, OLD8, '')}).\n" for k, v in DCHAR.items())
    b += "% ---- historical step lemmas (round g9)\n" + "".join(
        f"fof(i_hist_{k}, axiom, {hist(k).format(bth='bth')}).\n" for k in g5.L1)
    if with_lemmas:
        b += "% ---- layer-1 lemmas\n" + g5.ax(g5.L1, "l1") + "% ---- layer-2 lemmas\n" + g5.ax(g5.L2, "l2")
    return b


def hist2(Lname):
    """the historical lemma for S' (suffix 2 relations)."""
    s = hist(Lname).format(bth="bth2")
    for nm in ("pT", "bthT", "yyT", "fvT", "rtpT", "rtT", "upT"):
        s = re.sub(rf"(?<![A-Za-z0-9_]){nm}\(", f"{nm}2(", s)
    return s


def main():
    out = HERE / "g9"; out.mkdir(exist_ok=True)
    b0, b1 = base9(False), base9(True)
    todo = [k for k in g5.L1 if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g9: step lemma {k} from INV + CT + DCHAR + HIST\n" + b0 + f"fof({k}, conjecture, {g5.L1[k]}).\n")
    conj = {k: v.format(**g8.NEW8) for k, v in g8.CT.items()}
    conj.update({k: fmt(v, g8.NEW8, "2") for k, v in DCHAR.items()})
    conj.update({f"hist_{k}": hist2(k) for k in g5.L1})
    for k, f in conj.items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g9: is {k} preserved?\n" + b1 + f"fof(c_{k}, conjecture, {f}).\n")
    (out / "axcons.p").write_text("% E9663 GA round g9: consistency of all axioms; expect Satisfiable\n" + b1)
    print("g9:", len(todo), "lemma problems,", len(conj), "preservation problems")


if __name__ == "__main__":
    main()
