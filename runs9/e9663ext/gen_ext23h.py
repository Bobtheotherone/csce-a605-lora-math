"""Round g23h: CASE SPLIT of the three preservation problems that time out on the corrected base (c_codebirth, c_dec,
c_codesep), on the general-route base (gen_ext23e.patch).  Each case is its own conjecture; a glue problem derives
the invariant from its cases (cases as axioms) + sr_p2g + definitions.
  codebirth'  (rtp2(Y,C) & fv2(Y,X,F) & p2(C,F,V)) => bth2(C,F,V), by the product C*F (old / level 1 / level 2 /
              the birth a*b) and by Y (old / w) and by which membership is new
  dec'        by the product (old / level 1 / level 2)
  codesep'    by T = w, S = w, or both old (code old / code new)
  python3 gen_ext23h.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23e as g23e  # noqa: E402

CASES = {
    "codebirth": {
        "cb_w_old": "![C,X,F,V]: ((rtp2(w,C) & fv2(w,X,F) & p(C,F,V)) => bth(C,F,V))",
        "cb_o_rn":  "![Y,C,X,F,V]: ((old(Y) & rtp(Y,C) & fv2(Y,X,F) & p(C,F,V)) => bth(C,F,V))",
        "cb_o_nr":  "![Y,C,X,F,V]: ((old(Y) & rtp2(Y,C) & ~rtp(Y,C) & fv2(Y,X,F) & p(C,F,V)) => bth(C,F,V))",
        "cb_l1":    "![Y,C,X,V]: ~(rtp2(Y,C) & fv2(Y,X,w) & yy(C) & fv(C,V,b))",
        "cb_l2":    "![Y,X,U,Z]: ~(rtp2(Y,w) & fv2(Y,X,U) & old(U) & p2(w,U,Z))",
    },
    "dec": {
        "dec_old": "![A,B,V]: ((p(A,B,V) & ~bth(A,B,V)) => ?[C,F]: (bth2(C,F,B) & rtp2(A,C) & fv2(A,V,F)))",
        "dec_l1":  "![Y,X]: ((yy(Y) & fv(Y,X,b)) => ?[C,F]: (bth2(C,F,w) & rtp2(Y,C) & fv2(Y,X,F)))",
        "dec_l2":  "![U,Z]: ((old(U) & p2(w,U,Z)) => ?[C,F]: (bth2(C,F,U) & rtp2(w,C) & fv2(w,Z,F)))",
    },
    "codesep": {
        "cs_T_w":   "![S]: ~(code2(S,w) & rtp2(S,w))",
        "cs_S_w":   "![T]: ~(old(T) & code2(w,T) & rtp2(w,T))",
        "cs_old_c": "![S,T]: ((old(S) & old(T) & code(S,T)) => ~rtp2(S,T))",
        "cs_old_n": "![S,T]: ((old(S) & old(T) & ~code(S,T) & code2(S,T)) => ~rtp2(S,T))",
    },
}


def main():
    g23e.patch()
    out = HERE / "g23h"; out.mkdir(exist_ok=True)
    b2 = g11.base11(2) + g16.stat_axioms() + g19.extra()
    assert "fof(l2_sr_p2g," in b2 and "fof(l1_lx_rtwa," not in b2 and "fof(l1_lm_W1," not in b2
    idx = []
    for inv, cases in CASES.items():
        for k, f in cases.items():
            (out / f"h_{k}.p").write_text(f"% E9663 GA round g23h: case {k} of the preservation of {inv} (general level 2)\n" + b2 + f"fof(h_{k}, conjecture, {f}).\n")
            idx.append(f"h_{k}")
        glue = "".join(f"fof(case_{k}, axiom, {f}).\n" for k, f in cases.items())
        (out / f"glue_{inv}.p").write_text(f"% E9663 GA round g23h: {inv} preserved, from its cases\n" + b2 + glue +
                                           f"fof(c_{inv}, conjecture, {g.INV[inv].format(**g.NEW)}).\n")
        idx.append(f"glue_{inv}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g23h:", len(idx), "problems")


if __name__ == "__main__":
    main()
