"""Round g23g: the COMPLETE set of preservation problems on the general-route base (gen_ext23e.patch: layer 2 =
sr_rtg sr_up sr_fv sr_code sr_codew sr_wcodeg sr_p2g; no lx_rtwa, no lm_W1): every invariant (INV), creation-time
axiom (CT), level-1/level-2 characterisation (dchar1-3), member history (hist) and static invariant (STAT).
  python3 gen_ext23g.py        -> g23g/<c_name>.p (full base, 164+ statements) and g23g/index.txt
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23e as g23e  # noqa: E402


def main():
    g23e.patch()
    out = HERE / "g23g"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b2 = g11.base11(2) + stat
    for bad in ("fof(i_ct_l2,", "fof(l2_sr_rt,", "fof(l2_sr_wcode,", "fof(l2_sr_rtv,", "fof(l2_sr_wcodev,", "fof(l2_sr_p2u,",
                "fof(l2_sr_p2,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lx_rtwa,", "fof(l1_lm_W1,", "st_PP"):
        assert bad not in b2, bad
    conj = {f"c_{k}": v.format(**g.NEW) for k, v in g.INV.items()}
    conj.update({f"c_{k}": v.format(**g8.NEW8) for k, v in g8.CT.items()})
    conj.update({f"c_{k}": g9.fmt(v, g8.NEW8, "2") for k, v in g9.DCHAR.items()})
    conj["c_dchar3"] = g9.fmt(g19.DCHAR3, g8.NEW8, "2")
    conj.update({f"c_hist_{k}": g11.hist2(k) for k in g11.FAM})
    conj.update({f"c_{k}": v.format(p="p2") for k, v in g16.STAT.items()})
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g23g (general level 2, no lx_rtwa): is {k[2:]} preserved?\n" + b2 + f"fof({k}, conjecture, {f}).\n")
    (out / "index.txt").write_text("\n".join(conj) + "\n")
    print("g23g:", len(conj), "preservation problems;", len(g11.FAM), "members")


if __name__ == "__main__":
    main()
