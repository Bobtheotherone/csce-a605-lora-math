"""E9663 extension lemma, round g23: the CORRECTED base (NOTEBOOK 2026-12-02 05:10) and every core problem whose
proof used a false statement.
Corrections (all Python-validated on adverse and ordinary steps, l2check.py / axcheck.py / advmem.py):
  members   lx_up -> lx_upb;  lm_samexb, lm_W1dA withdrawn (false on ordinary drives)
  layer 2   sr_p2 -> sr_p2u;  sr_rt -> sr_rtv;  sr_wcode -> sr_wcodev  (virtual level-2 products w*(CU*(Z*x_Z)) = Z)
  CT        ct_l2 -> ct_l2v
  STAT      C1 C1b C1c C1d S1 W2 J I   (no pending-pair invariants: the PP family is withdrawn)
Problems (g23/):
  s_*  layer-2 lemmas that are not yet proved on a sound base: sr_rtv sr_up sr_fv sr_code sr_wcodev
  c_*  preservation problems whose round-g20 proof used a false statement or timed out
  q_ct_yv, q_lm_ww   (their proofs used ct_l2)
  python3 gen_ext23.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext20 as g20  # noqa: E402
import gen_ext22 as g22  # noqa: E402

FALSE_MEMBERS = ["lm_samexb", "lm_W1dA"]
SR_RTV = ("![S,C]: ((old(S) & rt2(S,C) & C != w) => (rtp(S,C) | "
          "?[CU,X,Q]: (p(CU,a,b) & yy(C) & fv(C,X,b) & p(C,X,Q) & p(CU,Q,S))))")
SR_WCODEV = ("![T]: (code2(w,T) => ?[Y,XY,Q]: (yy(Y) & fv(Y,XY,b) & p(Y,XY,Q) & "
             "(p(XY,Q,T) | ?[CU]: (p(CU,a,b) & p(CU,Q,T)))))")


def patch(drop=()):
    g20.patch()                                   # lx_upb, sr_p2u, STAT + J, I
    del g8.CT["ct_l2"]; g8.CT["ct_l2v"] = g22.CT_L2V
    new = {}
    for k, v in g5.L2.items():
        if k == "sr_rt": new["sr_rtv"] = SR_RTV
        elif k == "sr_wcode": new["sr_wcodev"] = SR_WCODEV
        elif k == "sr_p2": new["sr_p2u"] = v
        else: new[k] = v
    g5.L2 = new
    for k in list(FALSE_MEMBERS) + list(drop):
        g11.FAM.pop(k, None)


def main():
    patch(sys.argv[1:])
    out = HERE / "g23"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members)\n" + g5.ax(g11.FAM, "l1")
    idx = []
    for k in ("sr_rtv", "sr_up", "sr_fv", "sr_code", "sr_wcodev"):
        (out / f"s_{k}.p").write_text(f"% E9663 GA round g23 (corrected base): layer-2 lemma {k}\n" + b1 + f"fof(s_{k}, conjecture, {g5.L2[k]}).\n")
        idx.append(f"s_{k}")
    b2 = g11.base11(2) + stat
    for bad in ("fof(i_ct_l2,", "fof(l2_sr_rt,", "fof(l2_sr_wcode,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "st_PP"):
        assert bad not in b2, bad
    conj = {f"c_{k}": g.INV[k].format(**g.NEW) for k in ("closed", "codesep", "nolfp", "noswap", "codebirth", "dec")}
    conj["c_ct_l2v"] = g8.CT["ct_l2v"].format(**g8.NEW8)
    conj.update({f"c_{k}": v.format(p="p2") for k, v in g16.STAT.items()})
    conj["c_hist_lx_upb"] = g11.hist2("lx_upb")
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g23 (corrected base): is {k[2:]} preserved?\n" + b2 + f"fof({k}, conjecture, {f}).\n")
        idx.append(k)
    b0 = g11.slim(g11.base11(0)) + stat
    (out / "q_ct_yv.p").write_text("% E9663 GA round g23: ct_yv from the corrected base\n" + b0.replace(g19.extra(), "") +
                                   f"fof(q_ct_yv, conjecture, {g19.CTYV.format(p='p', ct='ct', bth='bth')}).\n")
    (out / "q_lm_ww.p").write_text("% E9663 GA round g23: member lm_ww from INV + CT + DCHAR + HIST (corrected base)\n" + b0 +
                                   f"fof(lm_ww, conjecture, {g11.FAM['lm_ww']}).\n")
    idx += ["q_ct_yv", "q_lm_ww"]
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g23:", len(idx), "problems;", len(g11.FAM), "members;", "L2:", list(g5.L2))


if __name__ == "__main__":
    main()
