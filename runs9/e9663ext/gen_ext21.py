"""E9663 extension lemma, round g21 (after the lx_up repair of round g20):
  PENDING-PAIR static invariants (mined 2026-12-02, statcheck2.py on final structures, 0 violations):
    st_PPX1*  for every pending pair (A0,B0), all members Y of Y(A0,B0) (A0 in Rt(Y) or Up(Y), B0 = x*(x*Y)) have
              the same x            (254,780 non-trivial instances for the Rt/Rt variant)
    st_PPQ1*  ... and the same x*Y  (1,665,270 instances incl. trivial)
    variants: both Rt (no suffix), one Up (u), both Up (uu)
  Problems (g21/):
    c_st_PP*.p   preservation of the six, base11(2) as repaired in round g20 + all static invariants
    t_*.p        translation obligations of the open sub-cases (round g16 list without lx_up's), now with
                 J, I and the PP family as static invariants and lx_upb for lx_up
    y_lx_upb__*  every typed sub-case of the new member lx_upb (+ index), base11(0) + STAT + dchar3 + ct_yv
  python3 gen_ext21.py SCRATCH_DIR
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext17 as g17  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext20 as g20  # noqa: E402
import ycase  # noqa: E402

RT1 = "{p}(R1,Y1,A0)"
UP1 = "{p}(A0,Xa,Qa) & {p}(Xa,Qa,Y1)"
RT2 = "{p}(R2,Y2,A0)"
UP2 = "{p}(A0,Xb,Qb) & {p}(Xb,Qb,Y2)"
CORE = "{p}(C,Y1,P1) & {p}(C,P1,B0) & {p}(X2,Y2,P2) & {p}(X2,P2,B0) & ~?[V]: {p}(A0,B0,V)"
PP = {}
for suf, m1, m2, vs in (("", RT1, RT2, "R1,R2"), ("u", UP1, RT2, "Xa,Qa,R2"), ("uu", UP1, UP2, "Xa,Qa,Xb,Qb")):
    PP[f"st_PPX1{suf}"] = f"![{vs},Y1,A0,C,P1,B0,X2,Y2,P2]: (({m1} & {m2} & {CORE}) => C = X2)"
    PP[f"st_PPQ1{suf}"] = f"![{vs},Y1,A0,C,P1,B0,X2,Y2,P2]: (({m1} & {m2} & {CORE}) => P1 = P2)"


def main():
    SP = Path(sys.argv[1])
    g20.patch()
    g16.STAT.update(PP)
    ycase.TYPED[0] = True
    out = HERE / "g21"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b2 = g11.base11(2) + stat
    idx_c = []
    for k, v in PP.items():
        (out / f"c_{k}.p").write_text(f"% E9663 GA round g21: is the pending-pair invariant {k} preserved?\n" + b2 + f"fof(c_{k}, conjecture, {v.format(p='p2')}).\n")
        idx_c.append(f"c_{k}")
    tb = g11.slim(g11.base11(1))
    tb = "\n".join(ln for ln in tb.splitlines() if not g17.HISTLIKE.match(ln)) + "\n" + stat
    rows = [ln.split("\t", 1) for ln in (SP / "trans16_open.tsv").read_text().splitlines() if ln.strip()]
    idx_t = []
    for nm, f in rows:
        if nm.startswith("lx_up__"):
            continue
        (out / f"t_{nm}.p").write_text(f"% E9663 GA round g21: translation obligation of {nm}\n" + tb + f"fof(t_{nm}, conjecture, {f}).\n")
        idx_t.append(f"t_{nm}")
    b0 = g11.slim(g11.base11(0)) + stat
    idx_y, trs = [], []
    for nm, k, t, f in ycase.subproblems("lx_upb", g11.FAM["lx_upb"]):
        (out / f"y_{nm}.p").write_text(f"% E9663 GA round g21: sub-case of lx_upb (pattern {k}, youngest {t})\n" + b0 + f"fof(y_{nm}, conjecture, {f}).\n")
        idx_y.append(f"y_{nm}")
    for nm, f in ycase.subcase_translations("lx_upb", g11.FAM["lx_upb"]):
        trs.append(f"{nm}\t{f}")
    (SP / "trans21_lxupb.tsv").write_text("\n".join(trs) + "\n")
    for nm, lst in (("index_c.txt", idx_c), ("index_t.txt", idx_t), ("index_y.txt", idx_y)):
        (out / nm).write_text("\n".join(lst) + "\n")
    print("g21:", len(idx_c), "PP preservation,", len(idx_t), "t-problems,", len(idx_y), "lx_upb sub-cases")


if __name__ == "__main__":
    main()
