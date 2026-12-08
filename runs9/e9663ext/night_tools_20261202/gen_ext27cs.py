"""Round g27cs: the g27r base plus STATIC creation-time step lemmas (2026-12-02 ~09:12 by the clock; agent-derived).

Every member L(a,b) is proved from the y-base, whose only facts about the pair are s_new (a, b old) and s_undef (a*b
undefined).  So each member holds in every GA state for EVERY undefined pair of existing elements, not only for the pair
processed next.  The induction (on time) may therefore use, at every earlier time TT, the member for every pair that was
undefined just before TT's step:

  i_cts_L: ![TT,TA,TB]: ((ct(TA,TT) & ct(TB,TT) & ~?[V]: (p(TA,TB,V) & ct(V,TT))) => L at time TT for (TA,TB))

with yy relativised to the pair, yyP(Y,TA,TB,TT).  i_hist_L is the special case bth(TA,TB,TT).  Purpose: the open
sub-cases mix the youngest element's pair with the current pair (diagnosis 08:15); with TT = the youngest element and
(TA,TB) = (a,b), i_cts gives the members for the current pair in the state before that element existed.
  python3 gen_ext27cs.py y OUTDIR NAMES_FILE CANDS_TSV [MEMBERS_FILE]   (default: cts for every member in FAM)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27r  # noqa: E402,F401  (g27 + ct_noage2 + ct_noage_rl)
import gen_ext27 as g27  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402

D_YYP = "fof(d_yyP, axiom, ![Y,A,B,TT]: (yyP(Y,A,B,TT) <=> (ct(Y,TT) & rtpT(Y,A,TT) & ?[X]: fvT(Y,X,B,TT)))).\n"
UNDEF = "(ct(TA,TT) & ct(TB,TT) & ~?[V]: (p(TA,TB,V) & ct(V,TT)))"


def cts(L):
    body = g9.relativise(g11.FAM[L])
    body = re.sub(r"yyT\(([A-Za-z0-9_]+),TT\)", r"yyP(\1,TA,TB,TT)", body)
    assert "yyT(" not in body, body
    return f"fof(i_cts_{L}, axiom, ![TT,TA,TB]: ({UNDEF} => ({body}))).\n"


def main():
    mode, outdir = sys.argv[1], g27.HERE / sys.argv[2]
    assert mode == "y"
    names = [l.strip() for l in Path(sys.argv[3]).read_text().splitlines() if l.strip()]
    g27.patch(sys.argv[4])
    mem = ([l.strip() for l in Path(sys.argv[5]).read_text().splitlines() if l.strip()] if len(sys.argv) > 5
           else list(g11.FAM))
    outdir.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g27.g16.stat_axioms() + g27.g19.extra()
    g27.check(b0)
    extra = "% ---- static creation-time step lemmas (round g27cs)\n" + D_YYP + "".join(cts(L) for L in mem)
    sc = g27.subcases(names)
    idx = []
    for nm, (L, k, t, conj) in sc.items():
        (outdir / f"y_{nm}.p").write_text(f"% E9663 GA round g27cs (g27r base + static creation-time members): sub-case of {L} (pattern {k}, youngest {t})\n"
                                          + b0 + extra + f"fof(y_{nm}, conjecture, {conj}).\n")
        idx.append(f"y_{nm}")
    (outdir / "index.txt").write_text("\n".join(idx) + "\n")
    print("g27cs y:", len(idx), "sub-case problems;", len(mem), "static members")


if __name__ == "__main__":
    main()
