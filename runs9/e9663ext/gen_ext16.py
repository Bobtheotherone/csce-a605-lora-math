"""E9663 extension lemma, round g16: closing lemma M2 (round g15 left 9 of its 87 typed sub-cases open).
The open sub-cases' step patterns (ycase.translate) share a core: a member S of Y whose F-value S*x_S coincides
with the F-value x2*(x2*y2) of an element y2 while S is the u-shape x2*(y2*x2). Mined (pateval.py, scratch
static3.py; 0 violations each):
  lm_W1   (2,317,248 steps)  ~(S in Y, S*x_S = G, S = x2*(y2*x2), G = x2*(x2*y2), x2 != y2)
  lm_W1dA (2,788,536 steps)  degenerate x2 = y2, with some A0*a = b:   ~(S in Y, S*x_S = S, S = y2*(y2*y2))
  lm_W1dB (2,788,536 steps)  degenerate, with R2 in Y, x_R2 = A0 in Rt+(y2)
  st_W2   static (8,274 non-degenerate configurations in 731 final structures): if S = x*(y*x), G = x*(x*y),
          x != y, then G is not S*(S*z) for any z
  (without x2 != y2 / the context, W1 fails 6 times in 1.3M steps, W1dB 10 times in 2.8M, W2 18 times: x = y)
Outputs (g16/): y_*.p  all 179 open typed sub-cases of round g15 again, with the new members;
                n_*.p  typed sub-cases of the new members (their own current-step proofs);
                c_*.p  preservation of st_W2 and of the new members' historical versions.
  python3 gen_ext16.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext12 as g12  # noqa: E402,F401
import gen_ext15 as g15  # noqa: E402
import ycase  # noqa: E402

NEW = {
    "lm_W1": "![S,X,G,Y2,X2,F,P]: ~(yy(S) & fv(S,X,b) & p(S,X,G) & p(Y2,X2,F) & p(X2,F,S) & p(X2,Y2,P) & p(X2,P,G) & X2 != Y2)",
    "lm_W1dA": "![S,X,Y2,F,A0]: ~(yy(S) & fv(S,X,b) & p(S,X,S) & p(Y2,Y2,F) & p(Y2,F,S) & p(A0,a,b))",
    "lm_W1dB": "![S,X,Y2,F,R2,A0]: ~(yy(S) & fv(S,X,b) & p(S,X,S) & p(Y2,Y2,F) & p(Y2,F,S) & yy(R2) & fv(R2,A0,b) & rtp(Y2,A0))",
}
STAT = dict(g15.STAT)
STAT["st_W2"] = "![X,Y,P,G,Q,S,Z,R]: ~({p}(X,Y,P) & {p}(X,P,G) & {p}(Y,X,Q) & {p}(X,Q,S) & {p}(S,Z,R) & {p}(S,R,G) & X != Y)"
g11.FAM.update(NEW)


def stat_axioms():
    return "% ---- static invariants (rounds g15-g16)\n" + "".join(f"fof(i_{k}, axiom, {v.format(p='p')}).\n" for k, v in STAT.items())


def main():
    out = HERE / "g16"; out.mkdir(exist_ok=True)
    SP = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    b0 = g11.slim(g11.base11(0)) + stat_axioms()
    ycase.TYPED[0] = True
    n = 0
    old = {l.split("\t")[3]: l.split("\t")[:3] for l in (HERE / "g15" / "index.tsv").read_text().splitlines() if l.strip()}
    opn = [l.strip() for l in Path(SP / "open15.txt").read_text().splitlines() if l.strip()] if SP else []
    idx = []
    subs_by = {}
    for nm in opn:
        L, k, t = old[nm]
        if L not in subs_by:
            subs_by[L] = {f"y_{a}": f for a, kk, tt, f in ycase.subproblems(L, g11.FAM[L])}
        f = subs_by[L][nm]
        (out / f"{nm}.p").write_text(f"% E9663 GA round g16: open sub-case of {L} (pattern {k}, youngest {t}) with the round-g16 family\n" + b0 + f"fof({nm}, conjecture, {f}).\n")
        idx.append(f"{L}\t{k}\t{t}\t{nm}"); n += 1
    for L in NEW:
        for nm, k, t, f in ycase.subproblems(L, NEW[L]):
            (out / f"n_{nm}.p").write_text(f"% E9663 GA round g16: new member {L}, pattern {k}, youngest {t}\n" + b0 + f"fof(n_{nm}, conjecture, {f}).\n")
            idx.append(f"{L}\t{k}\t{t}\tn_{nm}"); n += 1
    b2 = g11.base11(2) + stat_axioms()
    for L in NEW:
        (out / f"c_hist_{L}.p").write_text(f"% E9663 GA round g16: is hist_{L} preserved?\n" + b2 + f"fof(c_hist_{L}, conjecture, {g11.hist2(L)}).\n")
    (out / "c_st_W2.p").write_text("% E9663 GA round g16: is the static invariant st_W2 preserved?\n" + b2 + f"fof(c_st_W2, conjecture, {STAT['st_W2'].format(p='p2')}).\n")
    (out / "index.tsv").write_text("\n".join(idx) + "\n")
    print("g16:", n, "sub-problems +", len(NEW) + 1, "preservation problems")


if __name__ == "__main__":
    main()
