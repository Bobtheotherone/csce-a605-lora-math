"""Round g27p3 ("preRt"): the g27q2 base (ct_noage2, ct_noage_rl, ct_binj2, members lm_binj2*) plus the creation-time
invariant ct_preRt and its step form lm_preRt (2026-12-02 ~08:35; agent-derived, validated on GA states - NOTEBOOK).
  ct_preRt: for a birth A*B = T and Y1 != Y2 created before T with A*Y1 = A*Y2 = B, Y1 is not in Rt+(Y2) as it stood at
            T's step  (rt: R*Y2 = Y1; up: Y1*X = Q, X*Q = Y2; witnesses created before T).
  lm_preRt*: the same at the current pending pair (a, b) - the T = w case of the preservation.
Use: in a sub-case of lm_YRt with youngest b, Y1 and Y2 are preimages of B_b under A_b (b's birth pair), so ct_preRt
(with nolfp / nosemi for Y1 = Y2) refutes it whether or not a = B_b.
Modes as gen_ext27.py; CANDS_TSV: all_cands_p3.tsv.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27q  # noqa: E402,F401  (ct_noage2, ct_noage_rl, ct_binj2, lm_binj2*)
import gen_ext27 as g27  # noqa: E402
import gen_ext8 as g8  # noqa: E402

CT = {
    "ct_preRtr": "![A,B,T,Y1,Y2,R]: ~({bth}(A,B,T) & {p}(A,Y1,B) & {p}(A,Y2,B) & {p}(R,Y2,Y1) & Y1 != Y2 & "
                 "{ct}(Y1,T) & {ct}(Y2,T) & {ct}(R,T))",
    "ct_preRtu": "![A,B,T,Y1,Y2,X,Q]: ~({bth}(A,B,T) & {p}(A,Y1,B) & {p}(A,Y2,B) & {p}(Y1,X,Q) & {p}(X,Q,Y2) & "
                 "Y1 != Y2 & {ct}(Y1,T) & {ct}(Y2,T) & {ct}(X,T) & {ct}(Q,T))",
}
MEMBERS = {
    "lm_preRtr": "![Y1,Y2,R]: ~(p(a,Y1,b) & p(a,Y2,b) & p(R,Y2,Y1) & Y1 != Y2)",
    "lm_preRtu": "![Y1,Y2,X,Q]: ~(p(a,Y1,b) & p(a,Y2,b) & p(Y1,X,Q) & p(X,Q,Y2) & Y1 != Y2)",
}
g27.TAG = "% E9663 GA round g27p3 (g27 base + ct_noage2, ct_noage_rl, ct_binj2, ct_preRt; members lm_binj2*, lm_preRt*)"
g27.HYPS |= set(MEMBERS)
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    g8.CT.update(CT)


g27.patch = patch

if __name__ == "__main__":
    g27.main()
