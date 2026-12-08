"""Round g23d: the level-2 characterisation without lx_rt.  sr_p2u's round-g20 proof used lx_rt (false), so:
  s_sr_p2u   from the g23b base (lx_rtwa available)
  s_sr_p2g   member-free general form: w*(C*(Z*x_Z)) = Z for every C in Rt+(w) = {x_Y : Y in Y} u {C : C*a = b}
  s_sr_rtg, s_sr_wcodeg   the matching general forms of sr_rtv / sr_wcodev
Base: g23b's layer-1 base (INV + CT(ct_l2v) + STAT + members incl. lx_rtwa/b, without lm_W1).
  python3 gen_ext23d.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23b as g23b  # noqa: E402

RTW = "(p(C,a,b) | ?[Y1]: (yy(Y1) & fv(Y1,C,b)))"
SR_P2G = ("![X,Y,Z]: (p2(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b)) | "
          f"(X = w & ?[C,XZ,Q]: (yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(C,Q,Y) & {RTW}))))")
SR_RTG = ("![S,C]: ((old(S) & rt2(S,C) & C != w) => (rtp(S,C) | "
          "?[CU,X,Q]: (yy(C) & fv(C,X,b) & p(C,X,Q) & p(CU,Q,S) & (p(CU,a,b) | ?[Y1]: (yy(Y1) & fv(Y1,CU,b))))))")
SR_WCODEG = ("![T]: (code2(w,T) => ?[Y,XY,Q,CU]: (yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & p(CU,Q,T) & "
             "(p(CU,a,b) | ?[Y1]: (yy(Y1) & fv(Y1,CU,b)))))")


def main():
    g23b.patch(["lm_W1"])
    out = HERE / "g23d"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members)\n" + g5.ax(g11.FAM, "l1")
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lm_W1,", "st_PP"):
        assert bad not in b1, bad
    probs = {"s_sr_p2u": g5.L2["sr_p2u"], "s_sr_p2g": SR_P2G, "s_sr_rtg": SR_RTG, "s_sr_wcodeg": SR_WCODEG}
    for k, f in probs.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g23d: level-2 lemma {k[2:]} without lx_rt\n" + b1 + f"fof({k}, conjecture, {f}).\n")
    (out / "index.txt").write_text("\n".join(probs) + "\n")
    print("g23d:", len(probs), "problems,", len(g11.FAM), "members")


if __name__ == "__main__":
    main()
