"""E9663 extension lemma, anticipating step, round g5 with LEMMA AXIOMS (assume-guarantee decomposition).
Layer 1 (g5/*.p): step lemmas lx_*, lm_* from the invariants alone.
Layer 2 (g5s/sr_*.p): step-relation lemmas (S' relations in terms of S relations), axioms = invariants + layer-1 lemmas.
Layer 3 (g5m/c_*.p): preservation of each invariant, axioms = invariants + layer 1 + layer 2.
A layer-3 proof counts only when every lemma it uses as an axiom is itself proved (dependencies recorded in NOTEBOOK).
  python3 gen_ext5.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402

L1 = {
 "lx_fww": "~(yy(a) & fv(a,b,b))",
 "lm_M5": "~yy(a)",
 "lm_M1": "~yy(b)",
 "lx_rt": "![Y1,C,Y2,X2,F,U]: ((yy(Y1) & fv(Y1,C,b) & yy(Y2) & fv(Y2,X2,b) & p(Y2,X2,F) & p(C,F,U)) => C = X2)",
 "lx_up": "![C,Y2,X2,F,U]: ((p(C,a,b) & yy(Y2) & fv(Y2,X2,b) & p(Y2,X2,F) & p(C,F,U)) => C = X2)",
 "lm_R2": "![S,Y]: ~(p(a,S,b) & yy(Y) & rtp(S,Y))",
 "lm_M2": "![Y,XY,Y2,XY2,Q]: ~(yy(Y) & fv(Y,XY,b) & yy(Y2) & fv(Y2,XY2,b) & p(Y2,XY2,Q) & p(XY2,Q,XY))",
 "lm_M7": "![Y,XY,Q,U]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & yy(U))",
 "lm_M3": "![Y,XY,Q,U,S,Y2,XY2,Q2,U2,Z]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & p(U,Y,S) & yy(Y2) & fv(Y2,XY2,b) & p(Y2,XY2,Q2) & p(XY2,Q2,U2) & fv(S,Z,U2))",
 "lm_ubirth": "![Y,XY,Q,U]: ((yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U)) => bth(XY,Q,U))",
 "lm_uyy": "![Y,XY,Q,U,S]: ((yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & p(U,Y,S)) => bth(U,Y,S))",
 "lm_injw": "![Y,XY,Y2,XY2,F]: ((yy(Y) & fv(Y,XY,b) & yy(Y2) & fv(Y2,XY2,b) & p(Y,XY,F) & p(Y2,XY2,F)) => Y = Y2)",
 "lm_uinj": "![Y,XY,Q,Y2,XY2,Q2,U]: ((yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & yy(Y2) & fv(Y2,XY2,b) & p(Y2,XY2,Q2) & p(XY2,Q2,U)) => Y = Y2)",
 "lm_ub": "![Y,XY,Q,U,Z]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & fv(b,Z,U))",
 "lm_ww": "~((?[Y1]: (yy(Y1) & fv(Y1,a,b)) | p(a,a,b)) & ?[Y,XY]: (yy(Y) & fv(Y,XY,b) & p(Y,XY,b)))",
 "lm_corner": "![Y,XY,Q,U,S]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & p(U,Y,S) & p(a,S,b))",
}
L2 = {
 "sr_rt": "![S,C]: ((old(S) & rt2(S,C) & C != w) => rtp(S,C))",
 "sr_up": "![S,C]: ((old(S) & up2(S,C) & C != w) => rtp(S,C))",
 "sr_fv": "![S,X,F]: ((old(S) & fv2(S,X,F) & F != w) => fv(S,X,F))",
 "sr_code": "![S,T]: ((old(S) & old(T) & code2(S,T)) => code(S,T))",
 "sr_codew": "![S]: ((old(S) & code2(S,w)) => yy(S))",
 "sr_wcode": "![T]: (code2(w,T) => ?[Y,XY,Q]: (yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,T)))",
 "sr_p2": "![X,Y,Z]: (p2(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b)) | (X = w & ?[XZ,Q]: (yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(XZ,Q,Y)))))",
}


def ax(d, tag):
    return "".join(f"fof({tag}_{k}, axiom, {v}).\n" for k, v in d.items())


def main():
    base = g.build(g.INV)
    s_dir, m_dir = HERE / "g5s", HERE / "g5m"
    s_dir.mkdir(exist_ok=True); m_dir.mkdir(exist_ok=True)
    for k, f in L2.items():
        (s_dir / f"{k}.p").write_text(f"% E9663 GA step-relation lemma {k}; axioms: invariants + layer-1 step lemmas\n"
                                      + base + "% ---- layer-1 lemmas (proved separately)\n" + ax(L1, "l1") + f"fof({k}, conjecture, {f}).\n")
    conj = {k: v.format(**g.NEW) for k, v in g.INV.items()}
    for k, f in conj.items():
        (m_dir / f"c_{k}.p").write_text(f"% E9663 GA: is '{k}' preserved? axioms: invariants + layer-1 + layer-2 lemmas\n"
                                        + base + "% ---- layer-1 lemmas\n" + ax(L1, "l1") + "% ---- layer-2 lemmas\n" + ax(L2, "l2")
                                        + f"fof(c_{k}, conjecture, {f}).\n")
    print("g5s:", len(L2), "g5m:", len(conj))


if __name__ == "__main__":
    main()
