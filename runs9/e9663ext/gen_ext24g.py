"""E9663 extension lemma, round g24g (= g24b with lx_rtwa also dropped: the general level-2 route; run as gen_ext24g.py lm_W1 lx_rtwa): every typed sub-case of every member that has no direct proof, on the CORRECTED
base of round g23 (ct_l2v, lx_upb, no false members), with the corrected typing (ycase.CT_L2V: Rt-membership by a
non-birth r*s = c with s older than r is its own case).  y_<member>__<k><t>.p : sub-case conjecture (youngest t,
max constraints) from INV + CT + TIMEDEFS + DCHAR1-3 + ct_yv + HIST(family) + STAT.
  python3 gen_ext24.py [DROP_MEMBER ...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext12  # noqa: E402,F401
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23b as g23  # noqa: E402  (lx_rt -> lx_rtwa, lx_rtwb)
import ycase  # noqa: E402

DIRECT = ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww")   # whole-member proofs exist (q_lm_ww: round g23)


def main():
    g23.patch(sys.argv[1:])
    for k in sys.argv[1:]: g11.FAM.pop(k, None)   # gen_ext23b adds lx_rtwa after its own drops
    ycase.TYPED[0] = True; ycase.CT_L2V[0] = True
    out = HERE / "g24g"; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g16.stat_axioms() + g19.extra()
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(i_hist_lx_up,", "fof(i_hist_lx_rt,", "st_PP"):
        assert bad not in b0, bad
    idx = []
    for L, f in g11.FAM.items():
        if L in DIRECT:
            continue
        for nm, k, t, conj in ycase.subproblems(L, f):
            (out / f"y_{nm}.p").write_text(f"% E9663 GA round g24g (general route: no lx_rtwa, no lm_W1): sub-case of {L} (pattern {k}, youngest {t})\n" + b0 + f"fof(y_{nm}, conjecture, {conj}).\n")
            idx.append(f"y_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g24:", len(idx), "sub-case problems for", len([L for L in g11.FAM if L not in DIRECT]), "members")


if __name__ == "__main__":
    main()
