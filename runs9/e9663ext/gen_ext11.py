"""E9663 extension lemma, round g11 = round g10 with a LARGER lemma family, so that the induction closes.
Observation (round g10): lm_ww(a,b) was proved from INV+CT+DCHAR+HIST using hist_lm_M1, hist_lm_M5, hist_lm_M7, i.e.
a lemma at the current step needs OTHER lemmas at earlier births. Hand analysis (lm_ww, sub-case b born as (x,q))
reduces it to "y*x_y in Y only if y*x_y = y" at the birth of y. New family members, all mined from simulation
(scratch mine1.py, 1,354,171 instances y in Y over 601 random orders: each configuration NEVER occurs):
  for y in Y with x = x_y, q = x*y, F = y*x, U = x*F, S = U*y:
  lm_qY  q not in Y            lm_aRU  a not in Rt+(U)     lm_bFq  b not in F(q)     lm_bFU  b not in F(U)
  lm_bFS b not in F(S)         lm_Fb   F != b              lm_Sb   S != b            lm_FY   F in Y => F = y
Outputs (g11/): q_<L>.p slim layer-1 lemma problems (INV+CT+DCHAR+HIST of the whole family), c_hist_<N>.p and the
layer-1 lemma axioms for the new members, t_sr_yyT{o,w}.p with the other time-transfer lemmas as axioms.
  python3 gen_ext11.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext10 as g10  # noqa: E402

N = {
    "lm_qY": "![Y,X,Q]: ~(yy(Y) & fv(Y,X,b) & p(X,Y,Q) & yy(Q))",
    "lm_aRU": "![Y,X,F,U]: ~(yy(Y) & fv(Y,X,b) & p(Y,X,F) & p(X,F,U) & rtp(U,a))",
    "lm_bFq": "![Y,X,Q,Z]: ~(yy(Y) & fv(Y,X,b) & p(X,Y,Q) & fv(Q,Z,b))",
    "lm_bFU": "![Y,X,F,U,Z]: ~(yy(Y) & fv(Y,X,b) & p(Y,X,F) & p(X,F,U) & fv(U,Z,b))",
    "lm_bFS": "![Y,X,F,U,S,Z]: ~(yy(Y) & fv(Y,X,b) & p(Y,X,F) & p(X,F,U) & p(U,Y,S) & fv(S,Z,b))",
    "lm_Fb": "![Y,X]: ~(yy(Y) & fv(Y,X,b) & p(Y,X,b))",
    "lm_Sb": "![Y,X,F,U]: ~(yy(Y) & fv(Y,X,b) & p(Y,X,F) & p(X,F,U) & p(U,Y,b))",
    "lm_FY": "![Y,X,F]: ((yy(Y) & fv(Y,X,b) & p(Y,X,F) & yy(F)) => F = Y)",
}
FAM = dict(g10.L1X); FAM.update(N)
DROP = set("d_rt2 d_up2 d_rtp2 d_fv2 d_code2 d_p1 d_rtw d_fvw d_l2 d_p2 d_bth2 d_old2 d_lt2 d_ct2 d_pT2 d_bthT2 d_rtT2 d_upT2 d_rtpT2 d_fvT2 d_yyT2".split())


def hist(L):
    return f"![TT,TA,TB]: (bth(TA,TB,TT) => ({g9.relativise(FAM[L])}))"


def hist2(L):
    s = f"![TT,TA,TB]: (bth2(TA,TB,TT) => ({g9.relativise(FAM[L])}))"
    for nm in ("pT", "bthT", "yyT", "fvT", "rtpT", "rtT", "upT"):
        s = re.sub(rf"(?<![A-Za-z0-9_]){nm}\(", f"{nm}2(", s)
    return s


def base11(level):
    OLD8 = g8.OLD8
    b = g.build(g.INV) + g8.D_CT2
    b += "% ---- creation-time typing (round g8)\n" + "".join(f"fof(i_{k}, axiom, {v.format(**OLD8)}).\n" for k, v in g8.CT.items())
    b += g9.TIMEDEFS.replace("{s}", "").replace("{T}", "TT").replace("{p}", "p").replace("{bth}", "bth").replace("{ct}", "ct")
    b += g9.TIMEDEFS.replace("{s}", "2").replace("{T}", "TT").replace("{p}", "p2").replace("{bth}", "bth2").replace("{ct}", "ct2")
    b += "% ---- L1-decode characterisation (round g9)\n" + "".join(f"fof(i_{k}, axiom, {g9.fmt(v, OLD8, '')}).\n" for k, v in g9.DCHAR.items())
    b += "% ---- historical step lemmas (rounds g9-g11)\n" + "".join(f"fof(i_hist_{k}, axiom, {hist(k)}).\n" for k in FAM)
    if level >= 1:
        b += "% ---- layer-1 lemmas\n" + g5.ax(FAM, "l1") + "% ---- layer-2 lemmas\n" + g5.ax(g5.L2, "l2")
    if level >= 2:
        b += "% ---- layer-2T time-transfer lemmas\n" + g5.ax(g10.T2, "l2")
    return b


def slim(text):
    out = []
    for line in text.splitlines():
        m = re.match(r"fof\(([A-Za-z0-9_]+),", line)
        if m and m.group(1) in DROP:
            continue
        out.append(line)
    return "\n".join(out) + "\n"


def main():
    out = HERE / "g11"; out.mkdir(exist_ok=True)
    b0, b2 = base11(0), base11(2)
    todo = [k for k in FAM if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g11 (slim): step lemma {k} from INV + CT + DCHAR + HIST(family)\n"
                                      + slim(b0) + f"fof({k}, conjecture, {FAM[k]}).\n")
    for k in N:
        (out / f"c_hist_{k}.p").write_text(f"% E9663 GA round g11: is hist_{k} preserved?\n" + b2 + f"fof(c_hist_{k}, conjecture, {hist2(k)}).\n")
    T2o = {k: v for k, v in g10.T2.items() if k not in ("sr_yyTo", "sr_yyTw")}
    b0t = b0 + "% ---- other time-transfer lemmas (proved)\n" + g5.ax(T2o, "l2")
    for k in ("sr_yyTo", "sr_yyTw"):
        (out / f"t_{k}.p").write_text(f"% E9663 GA round g11: time-transfer lemma {k}, other transfer lemmas as axioms\n" + b0t + f"fof({k}, conjecture, {g10.T2[k]}).\n")
    print("g11:", len(todo), "lemma problems,", len(N), "hist preservation, 2 transfer")


if __name__ == "__main__":
    main()
