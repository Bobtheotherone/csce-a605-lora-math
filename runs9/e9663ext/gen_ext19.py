"""E9663 extension lemma, round g19: LEVEL-2 COMPLETENESS (dchar3) and the youngest-value lemma (ct_yv).
The base so far characterised level-2 products (ct_l2: a non-birth s*t with t older than s has the L2 shape) and
level-1 products both ways (dchar1, dchar2), but never said that level 2 is COMPLETE: at t's birth (pair (C,F)),
for every S in Y(C,F) with x_S = X whose u_S = X*(S*X) is already defined, t*u_S = S. (Formal step, gen_ext2
d_l2 with Z = X: l2(u_X, X).) Without it the prover cannot use "a*b undefined" when a is the youngest element
(b is then no u_S of a's birth step), which is the typical open youngest-a sub-case.
    dchar3: ![TT,C,F,S,X,Q,U]: ((bth(C,F,TT) & yyT(S,TT) & fvT(S,X,F,TT) & pT(S,X,Q,TT) & pT(X,Q,U,TT)) => p(TT,U,S))
    ct_yv:  ![X,Y,Z]: ((p(X,Y,Z) & ct(X,Z) & ct(Y,Z)) => bth(X,Y,Z))      (derivable from CT; stated for search)
Outputs (g19/): c_dchar3.p  preservation of dchar3 (S -> S');  q_ct_yv.p  ct_yv from INV + CT;
                y_*.p       the open sub-cases again, base + dchar3 + ct_yv;
                xs_*.p      strict translation checks (other elements strictly older than t), base + dchar3 + ct_yv.
  python3 gen_ext19.py SCRATCH_DIR OPEN_NAMES_FILE
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext18 as g18  # noqa: E402
import ycase  # noqa: E402

DCHAR3 = "![TT,C,F,S,X,Q,U]: (({bth}(C,F,TT) & yyT{s}(S,TT) & fvT{s}(S,X,F,TT) & pT{s}(S,X,Q,TT) & pT{s}(X,Q,U,TT)) => {p}(TT,U,S))"
CTYV = "![X,Y,Z]: (({p}(X,Y,Z) & {ct}(X,Z) & {ct}(Y,Z)) => {bth}(X,Y,Z))"


def extra():
    return ("% ---- level-2 completeness and youngest-value births (round g19)\n"
            f"fof(i_dchar3, axiom, {g9.fmt(DCHAR3, g8.OLD8, '')}).\n" + f"fof(i_ct_yv, axiom, {CTYV.format(**g8.OLD8)}).\n")


def strict(f):
    return re.sub(r"\(ct\(([A-Za-z0-9_]+),([A-Za-z0-9_]+)\) \| \1 = \2\)", r"ct(\1,\2)", f)


def main():
    SP, names = Path(sys.argv[1]), Path(sys.argv[2])
    ycase.TYPED[0] = True
    out = HERE / "g19"; out.mkdir(exist_ok=True)
    b2 = g11.base11(2) + g16.stat_axioms() + extra()
    (out / "c_dchar3.p").write_text("% E9663 GA round g19: is level-2 completeness (dchar3) preserved?\n" + b2 +
                                    f"fof(c_dchar3, conjecture, {g9.fmt(DCHAR3, g8.NEW8, '2')}).\n")
    bq = g11.slim(g11.base11(0))
    bq = "\n".join(ln for ln in bq.splitlines() if not ln.startswith("fof(i_hist_")) + "\n"
    (out / "q_ct_yv.p").write_text("% E9663 GA round g19: ct_yv from INV + CT\n" + bq + f"fof(q_ct_yv, conjecture, {CTYV.format(**g8.OLD8)}).\n")
    b0 = g11.slim(g11.base11(0)) + g16.stat_axioms() + extra()
    bx = g18.xbase() + extra()
    tr = dict(ln.split("\t", 1) for ln in (SP / "trans16_open.tsv").read_text().splitlines() if ln.strip())
    want = [ln.strip() for ln in names.read_text().splitlines() if ln.strip()]
    subs, idx_y, idx_x = {}, [], []
    for nm in want:
        L = nm.split("__")[0]
        if L not in subs:
            subs[L] = {n: f for n, k, t, f in ycase.subproblems(L, g11.FAM[L])}
        f = subs[L][nm]
        (out / f"y_{nm}.p").write_text(f"% E9663 GA round g19: open sub-case {nm} with dchar3 + ct_yv\n" + b0 + f"fof(y_{nm}, conjecture, {f}).\n")
        idx_y.append(f"y_{nm}")
        if nm in tr:
            (out / f"xs_{nm}.p").write_text(f"% E9663 GA round g19: strict translation check for {nm}\n" + bx +
                                            f"fof(hist_T, axiom, {g18.histT(tr[nm])}).\n" + f"fof(xs_{nm}, conjecture, {strict(f)}).\n")
            idx_x.append(f"xs_{nm}")
    (out / "index_y.txt").write_text("\n".join(idx_y) + "\n")
    (out / "index_x.txt").write_text("\n".join(idx_x) + "\n")
    print("g19:", len(idx_y), "y-problems,", len(idx_x), "xs-problems, + c_dchar3, q_ct_yv")


if __name__ == "__main__":
    main()
