"""Round g27n: the g27 base plus the creation-time invariant ct_noage2.  Motivation (NOTEBOOK 2026-12-02 07:4x): if
the youngest element X of a configuration occurs as fv(S,X,F) (X*S = P, X*P = F, all older), both products are
level-2 products of X's own step, so P is a level-2 value (P in Y) AND a level-2 argument there.  "No element of Y(a,b)
is a level-2 argument" is exactly the existing member family lm_M7 / lm_M7V0 / lm_M7X0 (regular / virtual / cross
argument), so ct_noage2 is preserved from them; validated again by l2chain.py (0 violations; see NOTEBOOK).
Same modes as gen_ext27.py (y / t / c) with the usual CANDS_TSV (all_cands.tsv).
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27 as g27  # noqa: E402

import gen_ext8 as g8  # noqa: E402

# creation-time invariant ct_noage2: no element X is younger than S, P and F while X*S = P and X*P = F (X a "decoder"
# of F = X*(X*S)).  Preserved at a step: old X - all four old, old products; X = w - both products are level-2
# products of the step, so P is a level-2 value (P in Y(a,b)) and a level-2 argument: excluded by lm_M7, V0, X0.
CT_NOAGE2 = "![X,S,P,F]: ~({p}(X,S,P) & {p}(X,P,F) & {ct}(S,X) & {ct}(P,X) & {ct}(F,X))"
g27.TAG = "% E9663 GA round g27n (g27 base + invariant ct_noage2)"
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    g8.CT["ct_noage2"] = CT_NOAGE2


g27.patch = patch

if __name__ == "__main__":
    g27.main()
