"""Round g27c: the candidate-heavy CASES of codebirth'/codesep' again, now with the proved new-structure invariants as
lemmas (lem_c_<inv>: dec, wf, bthinj, bthp, fun, inj, nolfp, noswap, dom and the creation-time facts; each is proved
on the g27 base without the case being attacked) plus case cb_w_old (every level-2 argument is a birth).  Aim: replace
candidate families (lm_M3*, lm_ub*, lm_aUb*, lm_ZFrt*, lm_Zcode*, lm_cs3*, lm_M2*) as c_fun__cb replaced lm_uinj*.
  python3 gen_ext27c.py OUTDIR
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23h as g23h  # noqa: E402
import gen_ext27 as g27  # noqa: E402

LEM_INV = ("fun", "inj", "dec", "wf", "bthinj", "bthp", "nolfp", "noswap", "dom")
LEM_CT = ("ct_irr", "ct_tr", "ct_tot", "ct_dom", "ct_bth", "ct_ss", "ct_l1", "ct_l2g")
CASES = {"cb_l1": "codebirth", "cb_l2": "codebirth", "cb_o_nr": "codebirth", "cs_S_w": "codesep", "cs_old_c": "codesep"}


def main():
    out = HERE / sys.argv[1]; out.mkdir(exist_ok=True)
    g27.patch()
    b2 = g11.base11(2) + g16.stat_axioms() + g19.extra()
    g27.check(b2)
    lem = "".join(f"fof(lem_c_{k}, axiom, {g.INV[k].format(**g.NEW)}).\n" for k in LEM_INV)
    lem += "".join(f"fof(lem_c_{k}, axiom, {g8.CT[k].format(**g8.NEW8)}).\n" for k in LEM_CT)
    lem += f"fof(case_cb_w_old, axiom, {g23h.CASES['codebirth']['cb_w_old']}).\n"
    idx = []
    for c, inv in CASES.items():
        f = g23h.CASES[inv][c]
        (out / f"h_{c}__bl.p").write_text(f"{g27.TAG}: case {c} of {inv}' from births and the proved new invariants\n" + b2 + lem + f"fof(h_{c}__bl, conjecture, {f}).\n")
        idx.append(f"h_{c}__bl")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g27c:", idx)


if __name__ == "__main__":
    main()
