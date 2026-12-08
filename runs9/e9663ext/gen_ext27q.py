"""Round g27q2 ("binj2"): the g27r base (ct_noage2, ct_noage_rl) plus the creation-time invariant ct_binj2 and its step
form lm_binj2 as new members (2026-12-02 ~08:20; agent-derived, validated on GA states before use - see NOTEBOOK).
  ct_binj2: for a birth A*B = T and Y1 != Y2 created before T with A*Y1 = A*Y2 = B, the sets Rt+(Y1), Rt+(Y2) as they
            stood at T's step share no element other than B.   (Rt+(Y) = {R*Y} u {C : X*(C*X) = Y})
  forms rr / ru / uu by the kind of the two memberships (ur is ru with Y1, Y2 swapped).
  lm_binj2*: the same at the current pending pair (a, b) - the T = w case of the preservation of ct_binj2.
Use in the sub-cases with youngest b: all Y-variables Y then satisfy A_b*Y = B_b and share a in Rt+(Y), so they are
equal unless a = B_b.
Modes as gen_ext27.py:  c OUTDIR NAMES_FILE CANDS_TSV  /  y OUTDIR NAMES_FILE CANDS_TSV  (CANDS_TSV: all_cands_b2.tsv)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27r  # noqa: E402,F401  (ct_noage2, ct_noage_rl)
import gen_ext27 as g27  # noqa: E402
import gen_ext8 as g8  # noqa: E402

CT = {
    "ct_binj2rr": "![A,B,T,Y1,Y2,C,R1,R2]: ~({bth}(A,B,T) & {p}(A,Y1,B) & {p}(A,Y2,B) & {p}(R1,Y1,C) & {p}(R2,Y2,C) & "
                  "Y1 != Y2 & C != B & {ct}(Y1,T) & {ct}(Y2,T) & {ct}(C,T) & {ct}(R1,T) & {ct}(R2,T))",
    "ct_binj2ru": "![A,B,T,Y1,Y2,C,R1,X2,Q2]: ~({bth}(A,B,T) & {p}(A,Y1,B) & {p}(A,Y2,B) & {p}(R1,Y1,C) & {p}(C,X2,Q2) & "
                  "{p}(X2,Q2,Y2) & Y1 != Y2 & C != B & {ct}(Y1,T) & {ct}(Y2,T) & {ct}(C,T) & {ct}(R1,T) & {ct}(X2,T) & "
                  "{ct}(Q2,T))",
    "ct_binj2uu": "![A,B,T,Y1,Y2,C,X1,Q1,X2,Q2]: ~({bth}(A,B,T) & {p}(A,Y1,B) & {p}(A,Y2,B) & {p}(C,X1,Q1) & "
                  "{p}(X1,Q1,Y1) & {p}(C,X2,Q2) & {p}(X2,Q2,Y2) & Y1 != Y2 & C != B & {ct}(Y1,T) & {ct}(Y2,T) & "
                  "{ct}(C,T) & {ct}(X1,T) & {ct}(Q1,T) & {ct}(X2,T) & {ct}(Q2,T))",
}
MEMBERS = {
    "lm_binj2rr": "![Y1,Y2,C,R1,R2]: ~(p(a,Y1,b) & p(a,Y2,b) & p(R1,Y1,C) & p(R2,Y2,C) & Y1 != Y2 & C != b)",
    "lm_binj2ru": "![Y1,Y2,C,R1,X2,Q2]: ~(p(a,Y1,b) & p(a,Y2,b) & p(R1,Y1,C) & p(C,X2,Q2) & p(X2,Q2,Y2) & Y1 != Y2 & C != b)",
    "lm_binj2uu": "![Y1,Y2,C,X1,Q1,X2,Q2]: ~(p(a,Y1,b) & p(a,Y2,b) & p(C,X1,Q1) & p(X1,Q1,Y1) & p(C,X2,Q2) & "
                  "p(X2,Q2,Y2) & Y1 != Y2 & C != b)",
}
g27.TAG = "% E9663 GA round g27q2 (g27 base + ct_noage2, ct_noage_rl, ct_binj2; members lm_binj2*)"
g27.HYPS |= set(MEMBERS)
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    g8.CT.update(CT)


g27.patch = patch

if __name__ == "__main__":
    g27.main()
