"""Round g27r: the g27n base (ct_noage2) plus the mirrored creation-time invariant ct_noage_rl:
  ct_noage_rl: ![X,Z,V,P]: ~(p(Z,X,V) & p(X,Z,P) & ct(Z,X) & ct(V,X) & ct(P,X))
In such a configuration both products were made at X's own step: Z*X = V at level 1 (Z in Y), X*Z = P at level 2 (Z a
level-2 argument) - forbidden by lm_M7 / lm_M7V0 / lm_M7X0 at that step, exactly as for ct_noage2.  (Found on the
sub-case y_lm_Fb__1Y; 582 open sub-cases contain the pattern for their youngest element, 2026-12-02 07:56.)
Same modes as gen_ext27.py; the c mode with NAMES_FILE "ct_noage_rl" writes its preservation problem.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27n  # noqa: E402,F401  (ct_noage2)
import gen_ext27 as g27  # noqa: E402
import gen_ext8 as g8  # noqa: E402

CT_NOAGE_RL = "![X,Z,V,P]: ~({p}(Z,X,V) & {p}(X,Z,P) & {ct}(Z,X) & {ct}(V,X) & {ct}(P,X))"
g27.TAG = "% E9663 GA round g27r (g27 base + invariants ct_noage2, ct_noage_rl)"
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    g8.CT["ct_noage_rl"] = CT_NOAGE_RL


g27.patch = patch

if __name__ == "__main__":
    g27.main()
