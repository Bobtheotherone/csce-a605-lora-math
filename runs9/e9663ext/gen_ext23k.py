"""Round g23k: layer-2 lemmas sr_up, sr_fv, sr_code on the general-route layer-1 base (INV + CT + STAT + members,
no lx_rtwa, no lm_W1), whose earlier proofs used the false lx_rt/lx_up.  The analysis (NOTEBOOK 2026-12-02 06:05)
says each needs, besides the regular member, its analogs for VIRTUAL level-2 arguments (C*a = b) and CROSS ones
(C = x_W, W in Y): e.g. sr_fv needs lm_M7, lm_M7V0, lm_M7X0.  The analogs are added as extra layer-1 axioms
(l1_*V*, l1_*X*); any analog a proof uses becomes a member obligation.
  python3 gen_ext23k.py ANALOGS_TSV...      -> g23k/s_<k>.p (full base + analogs)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23e as g23e  # noqa: E402


def main():
    g23e.patch()
    extra = {}
    for f in sys.argv[1:]:
        for line in Path(f).read_text().splitlines():
            if line.strip() and not line.split("\t")[0].endswith("_COUNT") and not line.split("\t")[0].startswith(("lx_", "cnt_")):
                k, v = line.split("\t", 1); extra[k] = v
    out = HERE / "g23k"; out.mkdir(exist_ok=True)
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 += g16.stat_axioms() + g19.extra() + "% ---- layer-1 lemmas (members)\n" + g5.ax(g11.FAM, "l1")
    b1 += "% ---- candidate members: virtual (V) and cross (X) analogs\n" + g5.ax(extra, "l1")
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lx_rtwa,", "fof(l1_lm_W1,", "st_PP"):
        assert bad not in b1, bad
    for k in ("sr_up", "sr_fv", "sr_code"):
        (out / f"s_{k}.p").write_text(f"% E9663 GA round g23k: layer-2 lemma {k}, general route + V/X analogs\n" + b1 + f"fof(s_{k}, conjecture, {g5.L2[k]}).\n")
    print("g23k: 3 problems;", len(g11.FAM), "members +", len(extra), "analogs")


if __name__ == "__main__":
    main()
