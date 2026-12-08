"""E9663 extension lemma, round g26g (general route: no lx_rtwa, no lm_W1): the sub-cases that round g24 did not prove directly go through TRANSLATIONS
(corrected: every level-2 product of the youngest element's step regular OR virtual, ycase.subcase_translations_v).
For an open sub-case  y_<L>__<k><t>  with translation variants T_1..T_m:
  t_<L>__<k><t><v>.p  T_v at the current step from INV + CT + STAT + all members (layer 1) + layer 2   (g17 base)
  x_<L>__<k><t>.p     the STRICT sub-case from INV + CT + TIMEDEFS + DCHAR + STAT + hist(T_1..T_m)   (g18/g19 base)
A sub-case is covered when its x-problem and all its t-problems are proved; degenerate merges (e = t) are the
remaining part of the non-strict sub-case (round g19's split).
  python3 gen_ext26.py OPEN_LIST [EXTRA_MEMBERS_TSV]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext12  # noqa: E402,F401
import gen_ext16 as g16  # noqa: E402
import gen_ext17 as g17  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23b as g23  # noqa: E402  (lx_rt -> lx_rtwa, lx_rtwb)
import ycase  # noqa: E402


def sub_index(L, f):
    """name -> (conj, eqs, head, t) for every sub-case of member L (same enumeration as ycase.subproblems)"""
    vs, atoms, head = ycase.parse(f)
    fresh = ycase.Fresh(); out = {}
    for k, conj in enumerate(ycase.expand(atoms, fresh)):
        r = ycase.normalise(conj, set(vs))
        if r is None:
            continue
        conj, eqs = r
        for t in ycase.elements(conj):
            out[f"{L}__{k}{t}"] = (conj, eqs, head, t)
    return out


def main():
    open_list = [l.strip() for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
    open_list = [n[2:] if n.startswith("y_") else n for n in open_list]
    g23.patch(["lm_W1"])
    g11.FAM.pop("lx_rtwa", None)   # general route: no lx_rtwa
    if len(sys.argv) > 2:
        for line in Path(sys.argv[2]).read_text().splitlines():
            if line.strip():
                k, f = line.split("\t", 1); g11.FAM[k] = f
    ycase.TYPED[0] = True; ycase.CT_L2V[0] = True
    out = HERE / "g26g"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    tb = g11.slim(g11.base11(1))
    tb = "\n".join(ln for ln in tb.splitlines() if not g17.HISTLIKE.match(ln)) + "\n" + stat
    xb = g11.slim(g11.base11(0))
    xb = "\n".join(ln for ln in xb.splitlines() if not ln.startswith("fof(i_hist_")) + "\n" + stat
    for bad in ("fof(i_ct_l2,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lm_W1,", "lx_rtwa", "st_PP"):
        assert bad not in tb and bad not in xb, bad
    idx = {}
    for L in sorted({n.split("__")[0] for n in open_list}):
        idx.update(sub_index(L, g11.FAM[L]))
    it, ix, triv = [], [], 0
    for y in open_list:
        nm = y[2:] if y.startswith("y_") else y
        conj, eqs, head, t = idx[nm]
        hl = ycase.l2_left(conj, t)
        hists, any_none = [], False
        for m in range(1 << len(hl)):
            virt = {hl[j] for j in range(len(hl)) if m >> j & 1}
            suf = "" if not virt else "v" + "_".join(str(i) for i in sorted(virt))
            T = ycase.translate(conj, eqs, head, t, virt)
            if T is None or T == "TRUE":
                triv += 1; continue
            (out / f"t_{nm}{suf}.p").write_text(f"% E9663 GA round g26g (general route: no lx_rtwa, no lm_W1): translation {suf or 'regular'} of sub-case {nm}\n" + tb + f"fof(t_{nm}{suf}, conjecture, {T}).\n")
            it.append(f"t_{nm}{suf}")
            hists.append(f"fof(i_histT{suf or 'r'}, axiom, ![TT,TA,TB]: (bth(TA,TB,TT) => ({g9.relativise(T)}))).")
        sp = [s for s in ycase.subproblems(nm.split("__")[0], g11.FAM[nm.split("__")[0]]) if s[0] == nm]
        if not sp:
            continue
        conj_f = g19.strict(sp[0][3])
        (out / f"x_{nm}.p").write_text(f"% E9663 GA round g26g (general route: no lx_rtwa, no lm_W1): strict sub-case {nm} from the histories of its translations\n" + xb + "\n".join(hists) + "\n" + f"fof(x_{nm}, conjecture, {conj_f}).\n")
        ix.append(f"x_{nm}")
    (out / "index_t.txt").write_text("\n".join(it) + "\n"); (out / "index_x.txt").write_text("\n".join(ix) + "\n")
    print("g26:", len(it), "t-problems,", len(ix), "x-problems,", triv, "trivial translations")


if __name__ == "__main__":
    main()
