"""Round g27cx: the g27x2 base (g27r + ct_noage_x, whose preservation c_ct_noage_x is proved in round g27x2c) plus the
static creation-time members i_cts_L of gen_ext27cs.py (2026-12-02, clock ~09:36; agent-derived).
  python3 gen_ext27cx.py y OUTDIR NAMES_FILE CANDS_TSV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext27x2  # noqa: E402,F401  (patches g27: ct_noage2, ct_noage_rl, ct_noage_x)
import gen_ext27cs as cs  # noqa: E402
import gen_ext27 as g27  # noqa: E402
import gen_ext11 as g11  # noqa: E402


def main():
    outdir = g27.HERE / sys.argv[2]
    names = [l.strip() for l in Path(sys.argv[3]).read_text().splitlines() if l.strip()]
    g27.patch(sys.argv[4])
    assert "ct_noage_x" in g27.g8.CT
    outdir.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g27.g16.stat_axioms() + g27.g19.extra()
    g27.check(b0)
    assert "fof(i_ct_noage_x," in b0
    extra = "% ---- static creation-time step lemmas (round g27cx)\n" + cs.D_YYP + "".join(cs.cts(L) for L in g11.FAM)
    sc = g27.subcases(names)
    idx = []
    for nm, (L, k, t, conj) in sc.items():
        (outdir / f"y_{nm}.p").write_text(f"% E9663 GA round g27cx (g27x2 base + static creation-time members): sub-case of {L} (pattern {k}, youngest {t})\n"
                                          + b0 + extra + f"fof(y_{nm}, conjecture, {conj}).\n")
        idx.append(f"y_{nm}")
    (outdir / "index.txt").write_text("\n".join(idx) + "\n")
    print("g27cx y:", len(idx), "sub-case problems")


if __name__ == "__main__":
    assert sys.argv[1] == "y"
    main()
