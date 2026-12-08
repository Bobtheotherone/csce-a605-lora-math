"""Round g27x2: the g27r base (ct_noage2, ct_noage_rl) plus ct_noage_x (2026-12-02 ~08:55; agent-derived, found by
ctmine.py: never matched on GA states):
  ct_noage_x: ![X,Z,V,P]: ~(p(Z,X,V) & p(X,V,P) & ct(Z,X) & ct(V,X) & ct(P,X))
At X's step, Z*X = V is a level-1 product (V = x_Z) and X*V = P a level-2 product (V a level-2 argument): an x-value that
is also a level-2 argument, which lm_M2 / lm_M2V0 / lm_M2X0 forbid.  Modes as gen_ext27.py.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27r  # noqa: E402,F401
import gen_ext27 as g27  # noqa: E402
import gen_ext8 as g8  # noqa: E402

CT_NOAGE_X = "![X,Z,V,P]: ~({p}(Z,X,V) & {p}(X,V,P) & {ct}(Z,X) & {ct}(V,X) & {ct}(P,X))"
g27.TAG = "% E9663 GA round g27x2 (g27 base + ct_noage2, ct_noage_rl, ct_noage_x)"
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    g8.CT["ct_noage_x"] = CT_NOAGE_X


g27.patch = patch

if __name__ == "__main__":
    g27.main()
