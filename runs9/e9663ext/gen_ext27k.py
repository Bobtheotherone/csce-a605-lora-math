"""Round g27k: the g27x2 base plus TIME-FREE invariants found by pattern search on GA states (2026-12-02, clock
~10:15; agent-derived, pm.py / m3core.py in night_tools_20261202):
  st_K2   no C, Y, Z with U = C*(Y*C), S = U*Y, U = Z*(Z*S)
          (0 matches in 3,867 GA states; each one-atom weakening occurs in thousands: a minimal never-occurring pattern)
  st_M3TF no C, Y, E, Y2, Z with C*(C*Y) = E*(E*Y2) = B, U = C*(Y*C), S = U*Y, U2 = E*(Y2*E), U2 = Z*(Z*S)
          (the lm_M3 configuration, regular form, WITHOUT the pending pair: B is any element, a is dropped;
          0 matches in 460 GA states; without the B-link it occurs (K4: 145 of 3,407 states))
If st_M3TF is preserved, lm_M3 (regular form) is an instance of it for the pending pair, with no sub-cases.
Modes as gen_ext27.py; the static invariants are added to g16.STAT, so they enter every base as axioms i_st_K2,
i_st_M3TF, and mode c with NAMES_FILE listing st_K2 / st_M3TF writes their preservation problems.
  env K_ONLY=st_K2 (comma list) restricts the added invariants.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import os
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27x2  # noqa: E402,F401  (patches g27 with ct_noage_x)
import gen_ext27 as g27  # noqa: E402
import gen_ext16 as g16  # noqa: E402

NEW_STAT = {
    "st_K2": "![Y,C,Q,U,S,Z,P]: ~({p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Z,S,P) & {p}(Z,P,U))",
    "st_M3TF": ("![C,Y,D,B,Q,U,S,E,Y2,D2,Q2,U2,Z,P]: ~({p}(C,Y,D) & {p}(C,D,B) & {p}(Y,C,Q) & {p}(C,Q,U) & "
                "{p}(U,Y,S) & {p}(E,Y2,D2) & {p}(E,D2,B) & {p}(Y2,E,Q2) & {p}(E,Q2,U2) & {p}(Z,S,P) & {p}(Z,P,U2))"),
}
ONLY = [k for k in os.environ.get("K_ONLY", "").split(",") if k]
g27.TAG = "% E9663 GA round g27k (g27x2 base + time-free " + ",".join(ONLY or NEW_STAT) + ")"
_patch = g27.patch


def patch(cands=None):
    _patch(cands)
    for k, v in NEW_STAT.items():
        if not ONLY or k in ONLY:
            g16.STAT[k] = v


g27.patch = patch

if __name__ == "__main__":
    g27.main()
