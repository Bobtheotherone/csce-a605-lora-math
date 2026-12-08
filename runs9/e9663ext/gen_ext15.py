"""E9663 extension lemma, round g15: typed youngest-element case split + static anti-identities.
(1) Typed expansion (ycase.TYPED): a in Rt+(y) is split into: a born as r*y | r*y = a an L1 decode (r < y) | a in
    Up(y). An L2 witness r*y = a gives a in Up(y) by ct_l2, so this is exhaustive, and the witness r is never the
    youngest element (round g14: the "witness youngest" sub-cases were the commonest open ones).
(2) Static anti-identities (0 occurrences in 37,419 cases over 563 final structures, scratch static1.py, anti2.py),
    used as invariants of S, each with its preservation problem c_<name>.p:
      C1  x*(x*(y*x)) != x*y      C1b x*(x*(y*x)) != y      C1c x*(x*(y*x)) != x      C1d x*(x*(y*x)) != y*x
      S1  x*(y*x) != x
  python3 gen_ext15.py [LEMMA ...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext12 as g12  # noqa: E402,F401
import ycase  # noqa: E402

STAT = {
    "st_C1": "![X,Y,Q,F,U]: ~({p}(X,Y,Q) & {p}(Y,X,F) & {p}(X,F,U) & {p}(X,U,Q))",
    "st_C1b": "![X,Y,F,U]: ~({p}(Y,X,F) & {p}(X,F,U) & {p}(X,U,Y))",
    "st_C1c": "![X,Y,F,U]: ~({p}(Y,X,F) & {p}(X,F,U) & {p}(X,U,X))",
    "st_C1d": "![X,Y,F,U]: ~({p}(Y,X,F) & {p}(X,F,U) & {p}(X,U,F))",
    "st_S1": "![X,Y,F]: ~({p}(Y,X,F) & {p}(X,F,X))",
}
KEY = ["lx_rt", "lx_up", "lm_YRt", "lm_M2", "lm_injw", "lm_samexb", "lm_sameq", "lm_M3"]


def stat_axioms():
    return "% ---- static anti-identities (round g15)\n" + "".join(f"fof(i_{k}, axiom, {v.format(p='p')}).\n" for k, v in STAT.items())


def main():
    want = sys.argv[1:] or KEY
    out = HERE / "g15"; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + stat_axioms()
    ycase.TYPED[0] = True
    idx = []
    for L in want:
        subs = ycase.subproblems(L, g11.FAM[L])
        for nm, k, t, f in subs:
            (out / f"y_{nm}.p").write_text(f"% E9663 GA round g15 (typed): lemma {L}, pattern {k}, youngest element {t}\n" + b0 + f"fof(y_{nm}, conjecture, {f}).\n")
            idx.append(f"{L}\t{k}\t{t}\ty_{nm}")
        print(f"{L}: {len(subs)} typed sub-problems")
    (out / "index.tsv").write_text("\n".join(idx) + "\n")
    b2 = g11.base11(2) + stat_axioms()
    for k, v in STAT.items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g15: is the static invariant {k} preserved by the step?\n" + b2 + f"fof(c_{k}, conjecture, {v.format(p='p2')}).\n")
    print("total", len(idx), "+", len(STAT), "preservation problems")


if __name__ == "__main__":
    main()
