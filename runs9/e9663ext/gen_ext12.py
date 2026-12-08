"""E9663 extension lemma, round g12 = round g11 + pairwise family members, mined from simulation (scratch mine2.py:
57,550 ordered pairs y1 != y2 in Y(a,b) over 620 random orders; each configuration NEVER occurs):
  lm_sameq : x_y1*y1 = x_y2*y2 for all y1, y2 in Y   (holds even in the generator cases where x_y1 != x_y2)
  lm_samexb: if b is born (not a generator), x_y1 = x_y2
  lm_YRt   : no y1 in Rt+(y2) for y1, y2 in Y
  lm_F2x1  : y2*x_y2 != x_y1 for y1, y2 in Y
Outputs (g12/): q_<L>.p slim layer-1 problems for the whole family, c_hist_<P>.p for the new members.
  python3 gen_ext12.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402

P = {
    "lm_sameq": "![Y1,X1,Y2,X2,Q1,Q2]: ((yy(Y1) & fv(Y1,X1,b) & yy(Y2) & fv(Y2,X2,b) & p(X1,Y1,Q1) & p(X2,Y2,Q2)) => Q1 = Q2)",
    "lm_samexb": "![Y1,X1,Y2,X2,C,F]: ((yy(Y1) & fv(Y1,X1,b) & yy(Y2) & fv(Y2,X2,b) & bth(C,F,b)) => X1 = X2)",
    "lm_YRt": "![Y1,Y2]: ~(yy(Y1) & yy(Y2) & rtp(Y2,Y1))",
    "lm_F2x1": "![Y1,X1,Y2,X2]: ~(yy(Y1) & fv(Y1,X1,b) & yy(Y2) & fv(Y2,X2,b) & p(Y2,X2,X1))",
}
g11.FAM.update(P)


def main():
    out = HERE / "g12"; out.mkdir(exist_ok=True)
    b0, b2 = g11.base11(0), g11.base11(2)
    todo = [k for k in g11.FAM if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g12 (slim): step lemma {k} from INV + CT + DCHAR + HIST(family)\n"
                                      + g11.slim(b0) + f"fof({k}, conjecture, {g11.FAM[k]}).\n")
    for k in P:
        (out / f"c_hist_{k}.p").write_text(f"% E9663 GA round g12: is hist_{k} preserved?\n" + b2 + f"fof(c_hist_{k}, conjecture, {g11.hist2(k)}).\n")
    print("g12:", len(todo), "lemma problems,", len(P), "hist preservation; family size", len(g11.FAM))


if __name__ == "__main__":
    main()
