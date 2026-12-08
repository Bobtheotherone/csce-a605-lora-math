"""Round g27m: the time-free invariant st_M3G behind the whole lm_M3 family (2026-12-02, clock ~10:35; agent-derived).
  st_M3G: there are no A, B, Y, Y2 with A in Rt+(Y), A in Rt+(Y2), XY*(XY*Y) = B = XY2*(XY2*Y2),
          U = CU*(Y*XY), S = U*Y, U2 = CU2*(Y2*XY2), U2 = Z*(Z*S), where each coefficient CU, CU2 is virtual
          (CU*A = B) or cross (CU*(CU*W) = B for some W with A in Rt+(W); W = Y gives the regular CU = XY).
  A and B are ANY elements (not the pending pair).  GA evidence (m3g_fast.py): 0 matches in 6,225 GA states
  (8.9 M drive steps); with the A-condition dropped, 100 of 6,225 states match (control).
  lm_M3, lm_M3V01, lm_M3X01, lm_M3V0X1, lm_M3X0V1 are its instances with A = a, B = b.
Modes:
  c OUTDIR CANDS_TSV   preservation problem c_st_M3G (x2 base + i_st_M3G) and its split by the position of w
                       (h_st_M3G__w<V> for each universal V, h_st_M3G__now), plus the combining problem c_st_M3G
                       from the case axioms case_st_M3G__*
  cf OUTDIR CANDS_TSV  the same split on the FLAT form: every existential witness of the links pulled out as a
                       universal (valid: they occur positively under the negation), so that the cases cover the
                       position of w among ALL variables; h_st_M3G__f<V>, h_st_M3G__fnow, combining c_st_M3G
  q OUTDIR CANDS_TSV   q_<member> for the five members: each from the y-base plus i_st_M3G
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27x2  # noqa: E402,F401  (patches g27 with ct_noage_x)
import gen_ext27 as g27  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext11 as g11  # noqa: E402

VARS = ["A", "B", "Y", "XY", "Q", "CU", "U", "S", "Y2", "XY2", "Q2", "CU2", "U2", "Z", "P"]
BODY = ("{rtp}(Y,A) & {fv}(Y,XY,B) & {p}(Y,XY,Q) & {p}(CU,Q,U) & "
        "({p}(CU,A,B) | ?[W1]: ({rtp}(W1,A) & {fv}(W1,CU,B))) & {p}(U,Y,S) & "
        "{rtp}(Y2,A) & {fv}(Y2,XY2,B) & {p}(Y2,XY2,Q2) & {p}(CU2,Q2,U2) & "
        "({p}(CU2,A,B) | ?[W2]: ({rtp}(W2,A) & {fv}(W2,CU2,B))) & {p}(Z,S,P) & {p}(Z,P,U2)")
PRE = dict(p="p", rtp="rtp", fv="fv")
POST = dict(p="p2", rtp="rtp2", fv="fv2")
DEFS2 = [("d_rt2", "![S,C]: (rt2(S,C) <=> ?[R]: p2(R,S,C))"),
         ("d_up2", "![S,C]: (up2(S,C) <=> ?[X,Q]: (p2(C,X,Q) & p2(X,Q,S)))"),
         ("d_rtp2", "![S,C]: (rtp2(S,C) <=> (rt2(S,C) | up2(S,C)))"),
         ("d_fv2", "![S,X,F]: (fv2(S,X,F) <=> ?[P]: (p2(X,S,P) & p2(X,P,F)))")]
MEMBERS = ["lm_M3", "lm_M3V01", "lm_M3X01", "lm_M3V0X1", "lm_M3X0V1"]


def inv(fmt, extra=""):
    return f"![{','.join(VARS)}]: ~({BODY.format(**fmt)}{extra})"


# flat form (2026-12-02 ~10:40): the existential witnesses as universals; RTP/FV/COEF written out
FVARS = VARS + ["R1", "X1", "K1", "P1", "W1", "R3", "X3", "K3", "P3", "R2", "X2", "K2", "P2", "W2", "R4", "X4", "K4", "P4"]


def _rtp(s, c, r, x, k, p):
    return f"({p}({r},{s},{c}) | ({p}({c},{x},{k}) & {p}({x},{k},{s})))"


def flat_body(p, extra=""):
    def side(y, xy, q, cu, u, r, x, k, pp, w, r3, x3, k3, p3):
        return (f"{_rtp(y, 'A', r, x, k, p)} & {p}({xy},{y},{pp}) & {p}({xy},{pp},B) & {p}({y},{xy},{q}) & {p}({cu},{q},{u}) & "
                f"({p}({cu},A,B) | ({_rtp(w, 'A', r3, x3, k3, p)} & {p}({cu},{w},{p3}) & {p}({cu},{p3},B)))")
    b = (side("Y", "XY", "Q", "CU", "U", "R1", "X1", "K1", "P1", "W1", "R3", "X3", "K3", "P3") + f" & {p}(U,Y,S) & " +
         side("Y2", "XY2", "Q2", "CU2", "U2", "R2", "X2", "K2", "P2", "W2", "R4", "X4", "K4", "P4") +
         f" & {p}(Z,S,P) & {p}(Z,P,U2)")
    return f"![{','.join(FVARS)}]: ~({b}{extra})"

TAG = "% E9663 GA round g27m (g27x2 base + time-free st_M3G)"


def main():
    mode, out = sys.argv[1], HERE / sys.argv[2]
    g27.patch(sys.argv[3])
    out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra() + f"fof(i_st_M3G, axiom, {inv(PRE)}).\n"
    idx = []
    if mode == "c":
        b2 = g11.base11(2) + stat
        g27.check(b2)
        (out / "c_st_M3G__mono.p").write_text(f"{TAG}: is st_M3G preserved? (monolithic)\n" + b2 + f"fof(c_st_M3G__mono, conjecture, {inv(POST)}).\n")
        cases = []
        for v in VARS:
            cases.append((f"st_M3G__w{v}", f" & {v} = w"))
        cases.append(("st_M3G__now", " & " + " & ".join(f"{v} != w" for v in VARS)))
        for nm, extra in cases:
            (out / f"h_{nm}.p").write_text(f"{TAG}: case of the preservation of st_M3G ({extra.strip(' &')[:60]})\n" + b2 +
                                           f"fof(h_{nm}, conjecture, {inv(POST, extra)}).\n")
            idx.append(f"h_{nm}")
        comb = "".join(f"fof(case_{nm}, axiom, {inv(POST, extra)}).\n" for nm, extra in cases)
        (out / "c_st_M3G.p").write_text(f"{TAG}: st_M3G preserved, from its cases\n" + comb +
                                        f"fof(c_st_M3G, conjecture, {inv(POST)}).\n")
        idx.append("c_st_M3G")
    elif mode == "cf":
        b2 = g11.base11(2) + stat
        g27.check(b2)
        cases = [(f"st_M3G__f{v}", f" & {v} = w") for v in FVARS]
        cases.append(("st_M3G__fnow", " & " + " & ".join(f"{v} != w" for v in FVARS)))
        for nm, extra in cases:
            (out / f"h_{nm}.p").write_text(f"{TAG}: case of the preservation of st_M3G, flat form ({extra.strip(' &')[:60]})\n" + b2 +
                                           f"fof(h_{nm}, conjecture, {flat_body('p2', extra)}).\n")
            idx.append(f"h_{nm}")
        comb = "".join(f"fof(case_{nm}, axiom, {flat_body('p2', extra)}).\n" for nm, extra in cases)
        (out / "c_st_M3G.p").write_text(f"{TAG}: st_M3G preserved, from the cases of its flat form\n" + comb +
                                        f"fof(c_st_M3G, conjecture, {inv(POST)}).\n" +
                                        "".join(f"fof({d}, axiom, {f}).\n" for d, f in DEFS2))
        idx.append("c_st_M3G")
    elif mode == "q":
        b0 = g11.slim(g11.base11(0)) + stat
        g27.check(b0)
        for L in MEMBERS:
            (out / f"q_{L}.p").write_text(f"{TAG}: member {L} directly from i_st_M3G\n" + b0 + f"fof(q_{L}, conjecture, {g11.FAM[L]}).\n")
            idx.append(f"q_{L}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(mode, len(idx), "problems:", " ".join(idx))


if __name__ == "__main__":
    main()
