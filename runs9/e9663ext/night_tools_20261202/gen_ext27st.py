"""Round g27st: the STRICT part of open sub-cases (every other variable strictly older than the youngest), on the g27r
base (ct_noage2, ct_noage_rl), to locate the difficulty: core configuration vs. the equality branches (2026-12-02).
  python3 gen_ext27st.py OUTDIR NAMES_FILE CANDS_TSV    -> s_<sub-case>.p
A sub-case is the disjunction of its strict part (s_) and its equality remainder (e_, gen_ext27e.py).
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27r  # noqa: E402,F401
import gen_ext27 as g27  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402


def main():
    outdir = HERE / sys.argv[1]
    names = [l.strip() for l in Path(sys.argv[2]).read_text().splitlines() if l.strip()]
    g27.patch(sys.argv[3])
    outdir.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g16.stat_axioms() + g19.extra()
    g27.check(b0)
    idx = []
    for nm, (L, k, t, conj) in g27.subcases(names).items():
        (outdir / f"s_{nm}.p").write_text(f"{g27.TAG}: STRICT part of sub-case {nm} (youngest {t})\n" + b0 +
                                          f"fof(s_{nm}, conjecture, {g19.strict(conj)}).\n")
        idx.append(f"s_{nm}")
    (outdir / "index.txt").write_text("\n".join(idx) + "\n")
    print("g27st:", len(idx), "strict problems")


if __name__ == "__main__":
    main()
