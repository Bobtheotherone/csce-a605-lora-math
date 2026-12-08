"""E9663 extension lemma, round g10 = round g9 + (i) three step lemmas for codesep preservation, (ii) time-transfer
lemmas (layer 2T) that make the preservation of DCHAR/HIST routine.
  lm_cs1: no y, z in Y with u_z*z = y      (else w in Up'(y) while w is a code for y)
  lm_cs2: no y, z in Y with u_y = x_z      (else u_y in Rt'(w) while u_y is a code for w)
  lm_cs3: no y in Y with u_y*a = b         (else u_y in Up'(w))
(machine-tested at every step: 1,524,006 steps with Y nonempty, 0 failures; scratch cslem.py)
Outputs (g10/): q_<L>.p layer-1 lemma from INV+CT+DCHAR+HIST; t_<sr>.p time-transfer lemmas from the base;
c_<inv>.p preservation of CT, DCHAR, HIST and of codesep, axioms = base + layer 1 + layer 2 + layer 2T.
  python3 gen_ext10.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402

CS = {
    "lm_cs1": "![Z,XZ,Q,U,Y]: ~(yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(XZ,Q,U) & p(U,Z,Y) & yy(Y))",
    "lm_cs2": "![Y,XY,Q,U,Z]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & yy(Z) & fv(Z,U,b))",
    "lm_cs3": "![Y,XY,Q,U]: ~(yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(XY,Q,U) & p(U,a,b))",
}
L1X = dict(g5.L1); L1X.update(CS)
T2 = {
    "sr_ct2w": "![X]: (ct2(X,w) <=> old(X))",
    "sr_ct2o": "![X,TT]: (old(TT) => (ct2(X,TT) <=> ct(X,TT)))",
    "sr_pTw": "![X,Y,Z]: (pT2(X,Y,Z,w) <=> p(X,Y,Z))",
    "sr_pTo": "![X,Y,Z,TT]: (old(TT) => (pT2(X,Y,Z,TT) <=> pT(X,Y,Z,TT)))",
    "sr_bthTw": "![X,Y,Z]: (bthT2(X,Y,Z,w) <=> bth(X,Y,Z))",
    "sr_bthTo": "![X,Y,Z,TT]: (old(TT) => (bthT2(X,Y,Z,TT) <=> bthT(X,Y,Z,TT)))",
    "sr_rtpTw": "![S,C]: (rtpT2(S,C,w) <=> rtp(S,C))",
    "sr_rtpTo": "![S,C,TT]: (old(TT) => (rtpT2(S,C,TT) <=> rtpT(S,C,TT)))",
    "sr_rtTw": "![S,C]: (rtT2(S,C,w) <=> rt(S,C))",
    "sr_rtTo": "![S,C,TT]: (old(TT) => (rtT2(S,C,TT) <=> rtT(S,C,TT)))",
    "sr_upTw": "![S,C]: (upT2(S,C,w) <=> up(S,C))",
    "sr_upTo": "![S,C,TT]: (old(TT) => (upT2(S,C,TT) <=> upT(S,C,TT)))",
    "sr_fvTw": "![S,X,F]: (fvT2(S,X,F,w) <=> fv(S,X,F))",
    "sr_fvTo": "![S,X,F,TT]: (old(TT) => (fvT2(S,X,F,TT) <=> fvT(S,X,F,TT)))",
    "sr_yyTw": "![Y]: (yyT2(Y,w) <=> yy(Y))",
    "sr_yyTo": "![Y,TT]: (old(TT) => (yyT2(Y,TT) <=> yyT(Y,TT)))",
    "sr_bth2w": "![X,Y]: (bth2(X,Y,w) <=> (X = a & Y = b))",
    "sr_l1new": "![S,V]: ((p2(S,w,V) & ~bth2(S,w,V) & ct2(S,w)) <=> (yy(S) & fv(S,V,b)))",
    "sr_l1old": "![S,TT,V]: (old(TT) => ((p2(S,TT,V) & ~bth2(S,TT,V) & ct2(S,TT)) <=> (p(S,TT,V) & ~bth(S,TT,V) & ct(S,TT))))",
}


def hist(L):
    return f"![TT,TA,TB]: (bth(TA,TB,TT) => ({g9.relativise(L1X[L])}))"


def hist2(L):
    import re
    s = f"![TT,TA,TB]: (bth2(TA,TB,TT) => ({g9.relativise(L1X[L])}))"
    for nm in ("pT", "bthT", "yyT", "fvT", "rtpT", "rtT", "upT"):
        s = re.sub(rf"(?<![A-Za-z0-9_]){nm}\(", f"{nm}2(", s)
    return s


def base10(level):
    """level 0: INV+CT+DCHAR+HIST; 1: + layer-1 + layer-2 lemmas; 2: + time-transfer lemmas."""
    OLD8 = g8.OLD8
    b = g.build(g.INV) + g8.D_CT2
    b += "% ---- creation-time typing (round g8)\n" + "".join(f"fof(i_{k}, axiom, {v.format(**OLD8)}).\n" for k, v in g8.CT.items())
    b += g9.TIMEDEFS.replace("{s}", "").replace("{T}", "TT").replace("{p}", "p").replace("{bth}", "bth").replace("{ct}", "ct")
    b += g9.TIMEDEFS.replace("{s}", "2").replace("{T}", "TT").replace("{p}", "p2").replace("{bth}", "bth2").replace("{ct}", "ct2")
    b += "% ---- L1-decode characterisation (round g9)\n" + "".join(f"fof(i_{k}, axiom, {g9.fmt(v, OLD8, '')}).\n" for k, v in g9.DCHAR.items())
    b += "% ---- historical step lemmas (rounds g9, g10)\n" + "".join(f"fof(i_hist_{k}, axiom, {hist(k)}).\n" for k in L1X)
    if level >= 1:
        b += "% ---- layer-1 lemmas\n" + g5.ax(L1X, "l1") + "% ---- layer-2 lemmas\n" + g5.ax(g5.L2, "l2")
    if level >= 2:
        b += "% ---- layer-2T time-transfer lemmas\n" + g5.ax(T2, "l2")
    return b


def main():
    out = HERE / "g10"; out.mkdir(exist_ok=True)
    b0, b1, b2 = base10(0), base10(1), base10(2)
    todo = [k for k in L1X if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g10: step lemma {k} from INV + CT + DCHAR + HIST\n" + b0 + f"fof({k}, conjecture, {L1X[k]}).\n")
    for k, f in T2.items():
        (out / f"t_{k}.p").write_text(f"% E9663 GA round g10: time-transfer lemma {k}\n" + b0 + f"fof({k}, conjecture, {f}).\n")
    conj = {k: v.format(**g8.NEW8) for k, v in g8.CT.items()}
    conj.update({k: g9.fmt(v, g8.NEW8, "2") for k, v in g9.DCHAR.items()})
    conj.update({f"hist_{k}": hist2(k) for k in L1X})
    conj["codesep"] = g.INV["codesep"].format(**g.NEW)
    for k, f in conj.items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g10: is {k} preserved?\n" + b2 + f"fof(c_{k}, conjecture, {f}).\n")
    print("g10:", len(todo), "lemma problems,", len(T2), "time-transfer problems,", len(conj), "preservation problems")


if __name__ == "__main__":
    main()
