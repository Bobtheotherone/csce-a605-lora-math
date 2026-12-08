"""E9663 extension lemma, round g6: g5 invariants PLUS pending-pair versions of the step lemmas that the layered proofs
use (pp_rt, pp_up, pp_M2, pp_M7, pp_ww, pp_uinj, pp_injw). The layer-1 lemmas are instances of these (A:=a, B:=b), so
they are included as axioms; layer-2 lemmas (proved from layer 1) too. Conjectures: each pp invariant for S', plus the
open layer-3 obligations (codebirth, codesep) and the open layer-2 lemma sr_code.
  python3 gen_ext6.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext4 as g4  # noqa: E402
import gen_ext5 as g5  # noqa: E402

KEEP = ["pp_rt", "pp_up", "pp_M2", "pp_M7", "pp_ww", "pp_injw"]


def pp(n):
    d = {k: v for k, v in g4.PP(n).items() if k in KEEP}
    P = lambda A, B: g4.pend(n, A, B)
    Yp = lambda A, B, Y, X: g4.yyp(n, A, B, Y, X)
    p = n["p"]
    d["pp_uinj"] = (f"![A,B,Y,X,Q,Y2,X2,Q2,U]: (({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U) & "
                    f"{Yp('A','B','Y2','X2')} & {p}(Y2,X2,Q2) & {p}(X2,Q2,U)) => Y = Y2)")
    return d


def main():
    out = HERE / "g6"; out.mkdir(exist_ok=True)
    base = g.build(g.INV)
    base += "% ---- pending-pair invariants of S\n" + "".join(f"fof(i_{k}, axiom, {v}).\n" for k, v in pp(g.OLD).items())
    base += "% ---- layer-1 lemmas (instances of the pp invariants, or proved)\n" + g5.ax(g5.L1, "l1")
    base_l2 = base + "% ---- layer-2 lemmas\n" + g5.ax({k: v for k, v in g5.L2.items() if k != "sr_code"}, "l2")
    conj = dict(pp(g.NEW))
    for k in ("codebirth", "codesep"):
        conj["c_" + k] = g.INV[k].format(**g.NEW)
    n = 0
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g6 (pending-pair invariants): {k}\n" + base_l2 + f"fof({k}, conjecture, {f}).\n"); n += 1
    (out / "sr_code.p").write_text("% E9663 GA round g6: step-relation lemma sr_code\n" + base_l2 + f"fof(sr_code, conjecture, {g5.L2['sr_code']}).\n"); n += 1
    print("wrote", n, "problems to", out)


if __name__ == "__main__":
    main()
