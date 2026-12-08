"""Round g24x: typed sub-cases (ycase, as rounds g24b/g24g) of NEW members on the general-route base: the analogs
that general-route proofs cite (lm_M7V0, lm_M7X0, lm_M2V0, lm_M2X0 for sr_fv/sr_up, ...).  The new members are
added to the family, so their histories are induction hypotheses for every sub-case.
  python3 gen_ext24x2.py CANDIDATES_TSV OUTDIR NAME...  (all 22 candidates are hypotheses; sub-cases for NAME...)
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
HYPS = set("lm_M7V0 lm_M7X0 lm_M2V0 lm_M2X0 lm_ZFrtV0 lm_ZFrtX0 lm_aUbV0 lm_aUbX0 lm_M3V01 lm_M3V0X1 lm_M3X01 lm_M3X0V1 lm_ubV0 lm_ubX0 lm_uinjV01 lm_uinjV0X1 lm_uinjX01 lm_uinjX0V1 lm_cs3V0 lm_cs3X0 lm_ZcodeV0 lm_ZcodeX0".split())


def main():
    tsv, outname, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    hyps = [l.split("\t", 1)[0] for l in Path(tsv).read_text().splitlines() if l.strip() and l.split("\t", 1)[0] in HYPS]
    g23.patch(["lm_W1"])
    for k in ("lm_W1", "lx_rtwa"): g11.FAM.pop(k, None)
    an = dict(l.split("\t", 1) for l in Path(tsv).read_text().splitlines() if l.strip())
    for n in hyps: g11.FAM[n] = an[n]
    ycase.TYPED[0] = True; ycase.CT_L2V[0] = True
    out = HERE / outname; out.mkdir(exist_ok=True)
    b0 = g11.slim(g11.base11(0)) + g16.stat_axioms() + g19.extra()
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(i_hist_lx_up,", "fof(i_hist_lx_rt,", "i_hist_lx_rtwa", "fof(i_hist_lm_W1,", "st_PP"):
        assert bad not in b0, bad
    idx = []
    for L in names:
        for nm, k, t, conj in ycase.subproblems(L, g11.FAM[L]):
            (out / f"y_{nm}.p").write_text(f"% E9663 GA round {outname} (general route + 22 candidate members as hypotheses): {' '.join(names)}): sub-case of {L} (pattern {k}, youngest {t})\n" + b0 + f"fof(y_{nm}, conjecture, {conj}).\n")
            idx.append(f"y_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g24x:", len(idx), "sub-case problems for", names)


if __name__ == "__main__":
    main()
