"""E9663 extension lemma, round g13: dependency analysis among the CURRENT-STEP lemmas of the round-g12 family.
For each family member B: problem d_<B>.p = slim INV + CT + DCHAR + HIST(family) + the current-step lemmas of all
OTHER members (l1_*) |- B. A proof shows which current-step lemmas B needs; if the resulting graph has an acyclic
part whose roots are proved from HIST alone (round g12 q_ problems), those members are discharged in that order.
  python3 gen_ext13.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext5 as g5  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext12 as g12  # noqa: E402,F401  (extends g11.FAM)

SKIP = ("lx_fww", "lm_M5", "lm_M1", "lm_ubirth", "lm_uyy", "lm_ww")


def main():
    out = HERE / "g13"; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0))
    n = 0
    for k in g11.FAM:
        if k in SKIP:
            continue
        others = {j: v for j, v in g11.FAM.items() if j != k}
        (out / f"d_{k}.p").write_text(f"% E9663 GA round g13: current-step lemma {k} from HIST(family) + the other current-step lemmas\n"
                                      + b0 + "% ---- current-step lemmas of the other family members\n" + g5.ax(others, "l1")
                                      + f"fof({k}, conjecture, {g11.FAM[k]}).\n")
        n += 1
    print("g13:", n, "dependency problems")


if __name__ == "__main__":
    main()
