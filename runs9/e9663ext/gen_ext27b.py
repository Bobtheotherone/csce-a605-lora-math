"""Round g27b: single problems on the g27 base (ct_l2g; see gen_ext27.py).
  q_ct_yv     youngest-value births, static (ct_l1, ct_l2g, ct_ss); the round g23b proof cited i_ct_l2v
  c_st_S1__cb, c_st_I__cb  the static invariants S1, I preserved, with the same lemmas (case cb_w_old, c_inj, c_fun)
  c_fun__cb   fun preserved WITHOUT the lm_uinj family: a level-2 argument is a birth (case cb_w_old, proved as
              h_cb_w_old), births are injective (i_bthinj) and f_w is one-to-one (c_inj, proved): two level-2
              arguments U = C1*F1 = C2*F2 give (C1,F1) = (C2,F2), F1 = f_w(Z1) = f_w(Z2), so Z1 = Z2
  python3 gen_ext27b.py OUTDIR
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


def main():
    out = HERE / sys.argv[1]; out.mkdir(exist_ok=True)
    g27.patch()
    stat = g16.stat_axioms() + g19.extra()
    b0 = g11.slim(g11.base11(0)) + stat
    b0 = "\n".join(ln for ln in b0.splitlines() if not ln.startswith(("fof(i_ct_yv,", "fof(i_hist_"))) + "\n"
    g27.check(b0)
    probs = {"q_ct_yv": (b0, g19.CTYV.format(**g8.OLD8))}
    b2 = g11.base11(2) + stat
    g27.check(b2)
    b2 += (f"fof(case_cb_w_old, axiom, {g23h.CASES['codebirth']['cb_w_old']}).\n"
           f"fof(lem_c_inj, axiom, {g.INV['inj'].format(**g.NEW)}).\n")
    probs["c_fun__cb"] = (b2, g.INV["fun"].format(**g.NEW))
    # st_S1, st_I: the same idea - every level-2 argument is a birth (case cb_w_old), then wf/dec/bthinj
    b3 = b2 + f"fof(lem_c_fun, axiom, {g.INV['fun'].format(**g.NEW)}).\n"
    for k in ("st_S1", "st_I"):
        probs[f"c_{k}__cb"] = (b3, g16.STAT[k].format(p="p2"))
    for k, (b, f) in probs.items():
        (out / f"{k}.p").write_text(f"{g27.TAG}: {k}\n" + b + f"fof({k}, conjecture, {f}).\n")
    (out / "index.txt").write_text("\n".join(probs) + "\n")
    print("g27b:", list(probs))


if __name__ == "__main__":
    main()
