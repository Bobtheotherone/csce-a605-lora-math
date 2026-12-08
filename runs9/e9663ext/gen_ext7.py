"""E9663 extension lemma, round g7: g5 invariants PLUS two pending-pair invariants found in simulation
(0 failures on 74,061 pending pairs with |Y| >= 2, 1,015 random orders + mixed order, 2026-12-02):
  pp_samex: for a pending pair (A,B), all y in Y(A,B) have the same x_y = f_y^{-1}(B);
  pp_sameq: ... and the same q_y = x_y*y.
Outputs: g7/q_<lemma>.p   layer-1 step lemmas from the g7 invariants (quick checks);
         g7/c_pp_samex.p, g7/c_pp_sameq.p   preservation, axioms = g7 invariants + layer-1 + layer-2 lemmas.
  python3 gen_ext7.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext4 as g4  # noqa: E402
import gen_ext5 as g5  # noqa: E402


def pp7(n):
    p = n["p"]
    P = lambda A, B: g4.pend(n, A, B)
    Yp = lambda A, B, Y, X: g4.yyp(n, A, B, Y, X)
    return {
        "pp_samex": f"![A,B,Y1,X1,Y2,X2]: (({P('A','B')} & {Yp('A','B','Y1','X1')} & {Yp('A','B','Y2','X2')}) => X1 = X2)",
        "pp_sameq": (f"![A,B,Y1,X1,Y2,X2,Q1,Q2]: (({P('A','B')} & {Yp('A','B','Y1','X1')} & {Yp('A','B','Y2','X2')} & "
                     f"{p}(X1,Y1,Q1) & {p}(X2,Y2,Q2)) => Q1 = Q2)"),
    }


def main():
    out = HERE / "g7"; out.mkdir(exist_ok=True)
    base = g.build(g.INV) + "% ---- pending-pair invariants of S (round g7)\n" + "".join(
        f"fof(i_{k}, axiom, {v}).\n" for k, v in pp7(g.OLD).items())
    todo = [k for k in g5.L1 if k not in ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy")]
    for k in todo:
        (out / f"q_{k}.p").write_text(f"% E9663 GA round g7: step lemma {k} from invariants + pp_samex/pp_sameq\n"
                                      + base + f"fof({k}, conjecture, {g5.L1[k]}).\n")
    full = base + "% ---- layer-1 lemmas\n" + g5.ax(g5.L1, "l1") + "% ---- layer-2 lemmas\n" + g5.ax(g5.L2, "l2")
    for k, f in pp7(g.NEW).items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g7: is {k} preserved?\n" + full + f"fof(c_{k}, conjecture, {f}).\n")
    print("g7:", len(todo), "quick lemma problems + 2 preservation problems")


if __name__ == "__main__":
    main()
