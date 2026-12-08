"""Round g23e: the MEMBER-LIGHT route.  Layer 2 uses the general forms (C ranging over all of Rt+(w)), which round
g23d proved without the delicate cross-product members:
  sr_rtv -> sr_rtg,  sr_wcodev -> sr_wcodeg,  sr_p2u -> sr_p2g
and lx_rtwa (cross products are virtual; behind it the candidate lm_xUp) is REMOVED from the base.  lx_rtwb (a cross
product C*F is a birth) and lx_upb stay.  Problems:
  s_sr_p2g   sr_p2g without lx_rtwa/lx_rtwb (round g23d's proof used lx_rtwa)
  c_*        the preservation problems of round g23b on this base
  python3 gen_ext23e.py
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
import gen_ext23d as g23d  # noqa: E402

GENERAL = {"sr_rtv": ("sr_rtg", g23d.SR_RTG), "sr_wcodev": ("sr_wcodeg", g23d.SR_WCODEG), "sr_p2u": ("sr_p2g", g23d.SR_P2G)}


def patch():
    g23b.patch(["lm_W1"])
    g5.L2 = {GENERAL[k][0] if k in GENERAL else k: (GENERAL[k][1] if k in GENERAL else v) for k, v in g5.L2.items()}
    g11.FAM.pop("lx_rtwa")


def main():
    patch()
    out = HERE / "g23e"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    idx = []
    # s_sr_p2g without lx_rtwa AND without lx_rtwb
    rtwb = g11.FAM.pop("lx_rtwb")
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members)\n" + g5.ax(g11.FAM, "l1")
    (out / "s_sr_p2g.p").write_text("% E9663 GA round g23e: sr_p2g without lx_rtwa, lx_rtwb\n" + b1 + f"fof(s_sr_p2g, conjecture, {g5.L2['sr_p2g']}).\n")
    idx.append("s_sr_p2g")
    g11.FAM["lx_rtwb"] = rtwb
    b2 = g11.base11(2) + stat
    for bad in ("fof(i_ct_l2,", "fof(l2_sr_rt,", "fof(l2_sr_wcode,", "fof(l2_sr_rtv,", "fof(l2_sr_wcodev,", "fof(l2_sr_p2u,",
                "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lx_rtwa,", "fof(l1_lm_W1,", "st_PP"):
        assert bad not in b2, bad
    assert "fof(l2_sr_p2g," in b2 and "fof(l1_lx_rtwb," in b2 and "fof(l1_lx_upb," in b2
    conj = {f"c_{k}": g.INV[k].format(**g.NEW) for k in ("closed", "codesep", "nolfp", "noswap", "codebirth", "dec")}
    conj["c_ct_l2v"] = g8.CT["ct_l2v"].format(**g8.NEW8)
    conj.update({f"c_{k}": v.format(p="p2") for k, v in g16.STAT.items()})
    conj["c_hist_lx_upb"] = g11.hist2("lx_upb")
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g23e (general level 2, no lx_rtwa): is {k[2:]} preserved?\n" + b2 + f"fof({k}, conjecture, {f}).\n")
        idx.append(k)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g23e:", len(idx), "problems;", len(g11.FAM), "members; L2:", list(g5.L2))


if __name__ == "__main__":
    main()
