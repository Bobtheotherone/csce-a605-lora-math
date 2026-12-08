"""Round g27k3: strengthening st_M3G by the smaller time-free invariant st_K3 (2026-12-02, clock ~11:00; agent-derived).
  st_K3: no C, Y, Y2, Z with C*Y = C*Y2, U = C*(Y*C), S = U*Y, U2 = C*(Y2*C), U2 = Z*(Z*S)
         (Y2 = Y gives st_K2).  GA evidence (m3bw.py): 0 matches in 3,380 GA states; st_K2: 0 in about 12,000.
  The position B = w of st_M3G forces XY = XY2 = CU = CU2 = a and a*Y = b = a*Y2, i.e. a K3 configuration before the
  step.  Problems: the 25 positions of the flat st_M3G split not proved in round g27mf, now with i_st_K3 in the base;
  st_K3's own preservation split (h_st_K3__f<V>, h_st_K3__fnow) and its combining problem c_st_K3.
  python3 gen_ext27k3.py OUTDIR CANDS_TSV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27m as gm  # noqa: E402  (imports gen_ext27x2: patches g27 with ct_noage_x)
import gen_ext27 as g27  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext11 as g11  # noqa: E402

K3V = ["C", "Y", "Y2", "D", "Q", "U", "S", "Q2", "U2", "Z", "P"]
K3B = "{p}(C,Y,D) & {p}(C,Y2,D) & {p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Y2,C,Q2) & {p}(C,Q2,U2) & {p}(Z,S,P) & {p}(Z,P,U2)"
HARD = ["A", "B", "Q", "CU", "U", "S", "Q2", "CU2", "U2", "R1", "X1", "K1", "W1", "R3", "X3", "K3", "P3",
        "R2", "X2", "K2", "W2", "R4", "X4", "K4", "P4"]
TAG = "% E9663 GA round g27k3 (g27x2 base + st_M3G + st_K3)"


def k3(p, extra=""):
    return f"![{','.join(K3V)}]: ~({K3B.format(p=p)}{extra})"


def main():
    out = HERE / sys.argv[1]
    g27.patch(sys.argv[2])
    out.mkdir(exist_ok=True)
    stat = (g16.stat_axioms() + g19.extra() + f"fof(i_st_M3G, axiom, {gm.inv(gm.PRE)}).\n" +
            f"fof(i_st_K3, axiom, {k3('p')}).\n")
    b2 = g11.base11(2) + stat
    g27.check(b2)
    idx = []
    for v in HARD:
        assert v in gm.FVARS, v
        nm = f"h_st_M3G__f{v}"
        (out / f"{nm}.p").write_text(f"{TAG}: case {v} = w of the flat st_M3G split, with st_K3\n" + b2 +
                                     f"fof({nm}, conjecture, {gm.flat_body('p2', f' & {v} = w')}).\n")
        idx.append(nm)
    cases = [(f"st_K3__f{v}", f" & {v} = w") for v in K3V]
    cases.append(("st_K3__fnow", " & " + " & ".join(f"{v} != w" for v in K3V)))
    for nm, extra in cases:
        (out / f"h_{nm}.p").write_text(f"{TAG}: case of the preservation of st_K3 ({extra.strip(' &')[:50]})\n" + b2 +
                                       f"fof(h_{nm}, conjecture, {k3('p2', extra)}).\n")
        idx.append(f"h_{nm}")
    (out / "c_st_K3.p").write_text(f"{TAG}: st_K3 preserved, from its cases\n" +
                                   "".join(f"fof(case_{nm}, axiom, {k3('p2', extra)}).\n" for nm, extra in cases) +
                                   f"fof(c_st_K3, conjecture, {k3('p2')}).\n")
    idx.append("c_st_K3")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g27k3:", len(idx), "problems")


if __name__ == "__main__":
    main()
