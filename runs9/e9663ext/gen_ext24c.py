"""Round g24c: re-run of sub-cases of round g24b that were not proved, with the base EXTENDED by validated candidate
members (virtual analogs, lm_xUp, lm_vcode2: their histories become axioms; their own sub-case proofs are separate
obligations).  Same conjectures as g24b (same typing, same names).
  python3 gen_ext24c.py NAMES_FILE EXTRA_MEMBERS_TSV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext12  # noqa: E402,F401
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23b as g23  # noqa: E402
import ycase  # noqa: E402


def main():
    names = [l.strip() for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
    names = [n[2:] if n.startswith("y_") else n for n in names]
    g23.patch(["lm_W1"])
    ycase.TYPED[0] = True; ycase.CT_L2V[0] = True
    # the conjectures come from the ORIGINAL family (before extra members are added)
    want = set(names); conj = {}
    for L in sorted({n.split("__")[0] for n in names}):
        for nm, k, t, f in ycase.subproblems(L, g11.FAM[L]):
            if nm in want: conj[nm] = (L, k, t, f)
    for line in Path(sys.argv[2]).read_text().splitlines():
        if line.strip():
            k, f = line.split("\t", 1); g11.FAM[k] = f
    out = HERE / "g24c"; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g16.stat_axioms() + g19.extra()
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(i_hist_lx_up,", "fof(i_hist_lx_rt,", "fof(i_hist_lm_W1,", "st_PP"):
        assert bad not in b0, bad
    idx = []
    for nm in names:
        L, k, t, f = conj[nm]
        (out / f"y_{nm}.p").write_text(f"% E9663 GA round g24c (g24b + candidate members' histories): sub-case of {L} (pattern {k}, youngest {t})\n" + b0 + f"fof(y_{nm}, conjecture, {f}).\n")
        idx.append(f"y_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g24c:", len(idx), "sub-case problems;", len(g11.FAM), "members in the base")


if __name__ == "__main__":
    main()
