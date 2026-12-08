"""Round g27tf: time-free invariants for the open member families (2026-12-02, clock ~10:50; agent-derived).
Each family's member statement, with the pending pair (a, b) replaced by ARBITRARY elements (A, B) and old() dropped,
written in FLAT form (every existential witness of the Rt+/fv/coefficient links is a universal; valid because those
witnesses occur positively under the negation).  GA evidence: tf_fast.py, 0 time-free counterexamples in 4,267 GA
states for every family below (sameq, which has 3, is not included); st_M3T: m3g_fast.py, 0 in 6,225 states.
  st_<F>T   time-free invariant (pre-step axiom i_st_<F>T in every base of this round)
  q_<member>                 the member from i_st_<F>T (instance A = a, B = b)
  h_st_<F>T__f<V>, __fnow    preservation split by the position of w (complete: every new product involves w)
  c_st_<F>T                  preservation from the case axioms case_st_<F>T__*
  python3 gen_ext27tf.py OUTDIR CANDS_TSV [FAMILY...]
  python3 gen_ext27tf.py OUTDIR CANDS_TSV tq [FAMILY...]   compact pre-step forms i_st_<F>Tc (q-problems) and
                                                         c_st_<F>Tc from lem_c_st_<F>T
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27x2  # noqa: E402,F401
import gen_ext27 as g27  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext11 as g11  # noqa: E402

PRE = dict(p="p", bth="bth", rtp="rtp")
POST = dict(p="p2", bth="bth2", rtp="rtp2")
PREC = dict(p="p", bth="bth", rtp="rtp", fv="fv", compact=True)
POSTC = dict(p="p2", bth="bth2", rtp="rtp2", fv="fv2", compact=True)
DEFS2 = [("d_rt2", "![S,C]: (rt2(S,C) <=> ?[R]: p2(R,S,C))"),
         ("d_up2", "![S,C]: (up2(S,C) <=> ?[X,Q]: (p2(C,X,Q) & p2(X,Q,S)))"),
         ("d_rtp2", "![S,C]: (rtp2(S,C) <=> (rt2(S,C) | up2(S,C)))"),
         ("d_fv2", "![S,X,F]: (fv2(S,X,F) <=> ?[P]: (p2(X,S,P) & p2(X,P,F)))")]


class Bld:
    def __init__(self, fmt):
        self.p, self.bth, self.rtp = fmt["p"], fmt["bth"], fmt["rtp"]
        self.compact, self.fvp = fmt.get("compact", False), fmt.get("fv", "fv")
        self.vars, self.n = [], 0

    def main(self, *names):
        for nm in names:
            if nm not in self.vars:
                self.vars.append(nm)

    def v(self, base):
        self.n += 1
        nm = f"V{base}{self.n}"
        self.vars.append(nm)
        return nm

    def RTP(self, s, c):
        if self.compact:
            return f"{self.rtp}({s},{c})"
        r, x, k = self.v("R"), self.v("X"), self.v("K")
        p = self.p
        return f"({p}({r},{s},{c}) | ({p}({c},{x},{k}) & {p}({x},{k},{s})))"

    def FV(self, s, x, f):
        if self.compact:
            return f"{self.fvp}({s},{x},{f})"
        pp = self.v("P")
        return f"{self.p}({x},{s},{pp}) & {self.p}({x},{pp},{f})"

    def YY(self, y, x):
        return f"{self.RTP(y, 'A')} & {self.FV(y, x, 'B')}"

    def COEF(self, cu):
        if self.compact:
            self.n += 1
            w = f"VW{self.n}"
            return f"({self.p}({cu},A,B) | ?[{w}]: ({self.RTP(w, 'A')} & {self.FV(w, cu, 'B')}))"
        w = self.v("W")
        return f"({self.p}({cu},A,B) | ({self.RTP(w, 'A')} & {self.FV(w, cu, 'B')}))"

    def LEV2(self, y, xy, q, cu, u):
        return f"{self.YY(y, xy)} & {self.p}({y},{xy},{q}) & {self.p}({cu},{q},{u}) & {self.COEF(cu)}"


def fam(name, fmt):
    b = Bld(fmt)
    p, bth, rtp = b.p, b.bth, b.rtp
    if name == "M3":
        b.main("A", "B", "Y", "XY", "Q", "CU", "U", "S", "Y2", "XY2", "Q2", "CU2", "U2", "Z")
        body = (f"{b.LEV2('Y', 'XY', 'Q', 'CU', 'U')} & {p}(U,Y,S) & {b.LEV2('Y2', 'XY2', 'Q2', 'CU2', 'U2')} & "
                f"{b.FV('S', 'Z', 'U2')}")
    elif name == "M7":
        b.main("A", "B", "Y", "XY", "Q", "CU", "U", "XU")
        body = f"{b.LEV2('Y', 'XY', 'Q', 'CU', 'U')} & {b.YY('U', 'XU')}"
    elif name == "M2":
        b.main("A", "B", "Y", "XY", "Y2", "XY2", "Q", "CU")
        body = f"{b.YY('Y', 'XY')} & {b.LEV2('Y2', 'XY2', 'Q', 'CU', 'XY')}"
    elif name == "ub":
        b.main("A", "B", "Y", "XY", "Q", "CU", "U", "Z")
        body = f"{b.LEV2('Y', 'XY', 'Q', 'CU', 'U')} & {b.FV('B', 'Z', 'U')}"
    elif name == "cs3":
        b.main("A", "B", "Y", "XY", "Q", "CU", "U")
        body = f"{b.LEV2('Y', 'XY', 'Q', 'CU', 'U')} & {p}(U,A,B)"
    elif name == "aUb":
        b.main("A", "B", "Z", "XZ", "Q", "C", "U")
        body = f"{b.LEV2('Z', 'XZ', 'Q', 'C', 'U')} & {p}(A,U,B)"
    elif name == "uyy":
        b.main("A", "B", "Y", "XY", "Q", "CU", "U", "S")
        body = f"{b.LEV2('Y', 'XY', 'Q', 'CU', 'U')} & {p}(U,Y,S) & ~{bth}(U,Y,S)"
    elif name == "Zcode":
        b.main("A", "B", "Z", "XZ", "Q", "C", "U", "C2", "F2", "X2")
        body = (f"{b.LEV2('Z', 'XZ', 'Q', 'C', 'U')} & {bth}(C2,F2,Z) & {p}(C2,F2,Z) & {b.RTP('U', 'C2')} & "
                f"{b.FV('U', 'X2', 'F2')}")
    elif name == "ZFrt":
        b.main("A", "B", "Z", "XZ", "Q", "C", "U", "X", "F", "V")
        body = f"{b.LEV2('Z', 'XZ', 'Q', 'C', 'U')} & {b.FV('U', 'X', 'F')} & {p}(Z,F,V) & ~{rtp}(U,Z)"
    elif name == "YRt":
        b.main("A", "B", "Y1", "X1", "Y2", "X2")
        body = f"{b.YY('Y1', 'X1')} & {b.YY('Y2', 'X2')} & {b.RTP('Y2', 'Y1')}"
    elif name == "R2":
        b.main("A", "B", "S", "Y", "XY")
        body = f"{p}(A,S,B) & {b.YY('Y', 'XY')} & {b.RTP('S', 'Y')}"
    elif name == "rtwb":
        b.main("A", "B", "Y1", "C", "Y2", "X2", "F", "U")
        body = f"{b.YY('Y1', 'C')} & {b.YY('Y2', 'X2')} & {p}(Y2,X2,F) & {p}(C,F,U) & C != X2 & ~{bth}(C,F,U)"
    elif name == "upb":
        b.main("A", "B", "C", "Y2", "X2", "F", "U")
        body = f"{p}(C,A,B) & {b.YY('Y2', 'X2')} & {p}(Y2,X2,F) & {p}(C,F,U) & C != X2 & ~{bth}(C,F,U)"
    else:
        raise KeyError(name)
    return b.vars, body


def formula(name, fmt, extra=""):
    vs, body = fam(name, fmt)
    return f"![{','.join(vs)}]: ~({body}{extra})"


FAMILIES = {"M3": ["lm_M3", "lm_M3V01", "lm_M3X01", "lm_M3V0X1", "lm_M3X0V1"],
            "M7": ["lm_M7", "lm_M7V0", "lm_M7X0"], "M2": ["lm_M2", "lm_M2V0", "lm_M2X0"],
            "ub": ["lm_ub", "lm_ubV0", "lm_ubX0"], "cs3": ["lm_cs3", "lm_cs3V0", "lm_cs3X0"],
            "aUb": ["lm_aUbV0", "lm_aUbX0"], "uyy": ["lm_uyy", "lm_uyyV0", "lm_uyyX0"],
            "Zcode": ["lm_ZcodeV0", "lm_ZcodeX0"], "ZFrt": ["lm_ZFrtV0", "lm_ZFrtX0"], "YRt": ["lm_YRt"],
            "R2": ["lm_R2"], "rtwb": ["lx_rtwb"], "upb": ["lx_upb"]}
TAG = "% E9663 GA round g27tf (g27x2 base + time-free st_*T)"


def main_tq(out, fams):
    """compact pre-step forms i_st_<F>Tc; q-problems from them; c_st_<F>Tc from lem_c_st_<F>T (flat, post-step)"""
    tfc = "".join(f"fof(i_st_{F}Tc, axiom, {formula(F, PREC)}).\n" for F in FAMILIES)
    stat = g16.stat_axioms() + g19.extra() + "% ---- time-free invariants, compact form (round g27tq)\n" + tfc
    b0 = g11.slim(g11.base11(0)) + stat
    g27.check(b0)
    idx = []
    for F in fams:
        for L in FAMILIES[F]:
            (out / f"q_{L}.p").write_text(f"{TAG}: member {L} from i_st_{F}Tc (compact form)\n" + b0 + f"fof(q_{L}, conjecture, {g11.FAM[L]}).\n")
            idx.append(f"q_{L}")
        (out / f"c_st_{F}Tc.p").write_text(f"{TAG}: compact form of st_{F}T after the step, from the flat form\n" +
                                           "".join(f"fof({d}, axiom, {f}).\n" for d, f in DEFS2) +
                                           f"fof(lem_c_st_{F}T, axiom, {formula(F, POST)}).\n" +
                                           f"fof(c_st_{F}Tc, conjecture, {formula(F, POSTC)}).\n")
        idx.append(f"c_st_{F}Tc")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g27tq: {len(idx)} problems")


def main():
    out = HERE / sys.argv[1]
    g27.patch(sys.argv[2])
    fams = sys.argv[3:] or list(FAMILIES)
    if fams and fams[0] == "tq":
        out.mkdir(exist_ok=True)
        return main_tq(out, fams[1:] or list(FAMILIES))
    out.mkdir(exist_ok=True)
    tf = "".join(f"fof(i_st_{F}T, axiom, {formula(F, PRE)}).\n" for F in FAMILIES)
    stat = g16.stat_axioms() + g19.extra() + "% ---- time-free invariants (round g27tf)\n" + tf
    b2 = g11.base11(2) + stat
    b0 = g11.slim(g11.base11(0)) + stat
    g27.check(b2)
    g27.check(b0)
    idx_q, idx_h, idx_c = [], [], []
    for F in fams:
        for L in FAMILIES[F]:
            (out / f"q_{L}.p").write_text(f"{TAG}: member {L} from i_st_{F}T\n" + b0 + f"fof(q_{L}, conjecture, {g11.FAM[L]}).\n")
            idx_q.append(f"q_{L}")
        vs, _ = fam(F, POST)
        cases = [(f"st_{F}T__f{v}", f" & {v} = w") for v in vs]
        cases.append((f"st_{F}T__fnow", " & " + " & ".join(f"{v} != w" for v in vs)))
        for nm, extra in cases:
            (out / f"h_{nm}.p").write_text(f"{TAG}: case of the preservation of st_{F}T ({extra.strip(' &')[:50]})\n" + b2 +
                                           f"fof(h_{nm}, conjecture, {formula(F, POST, extra)}).\n")
            idx_h.append(f"h_{nm}")
        comb = "".join(f"fof(case_{nm}, axiom, {formula(F, POST, extra)}).\n" for nm, extra in cases)
        (out / f"c_st_{F}T.p").write_text(f"{TAG}: st_{F}T preserved, from its cases\n" + comb +
                                          f"fof(c_st_{F}T, conjecture, {formula(F, POST)}).\n")
        idx_c.append(f"c_st_{F}T")
    (out / "index.txt").write_text("\n".join(idx_q + idx_c + idx_h) + "\n")
    print(f"g27tf: {len(idx_q)} q-problems, {len(idx_c)} combining problems, {len(idx_h)} case problems")


if __name__ == "__main__":
    main()
