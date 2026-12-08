"""E9663 extension lemma, round g27: the general level-2 route made CONSISTENT (2026-12-02, about 06:50).

The general route (rounds g23d-g23n, g24g, g24x, g24y, g26g) dropped the doubtful member lx_rtwa (a cross level-2
product is virtual) but kept the creation-time axiom ct_l2v (every level-2 product S*T = V, T older than S, has the
regular or the virtual shape) and translations whose level-2 products are regular or virtual only. Preserving ct_l2v
at a step is exactly the claim that the step makes no non-virtual cross level-2 product - lx_rtwa again (open
obligation c_ct_l2v). 615 of round g24g's sub-case proofs cite i_ct_l2v. Round g27 replaces it by

  ct_l2g: a level-2 product S*T = V (T older than S, not a birth) has V older than S and T = C*(V*x_V) with C = x_V
          (regular), C = R*S a level-1 decode (R older than S: cross) or C*TA = TB for S's birth pair (virtual).

ct_l2g is implied by ct_l2v (so all validation of ct_l2v carries over) and holds by construction of the general step
(layer-2 lemma sr_p2g); the translations get a third, cross, variant per level-2 product (ycase.variants_g).
A proof is g27-sound when its used axioms avoid the withdrawn statements, lx_rtwa, the exact level-2 forms and
i_ct_l2v / i_ct_l2.

  python3 gen_ext27.py c OUTDIR                          c_ct_l2g: is ct_l2g preserved (general base)?
  python3 gen_ext27.py y OUTDIR NAMES_FILE [CANDS_TSV]   y_<sub-case>.p on the g27 base; every candidate in CANDS_TSV
                                                         (the 22 of round g24y) is a member, so an induction hypothesis
  python3 gen_ext27.py t OUTDIR NAMES_FILE [CANDS_TSV]   t_/x_ translation problems (regular/virtual/cross variants)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext12  # noqa: E402,F401
import gen_ext16 as g16  # noqa: E402
import gen_ext17 as g17  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext23e as g23e  # noqa: E402
import gen_ext26g as g26  # noqa: E402  (sub_index: name -> (conj, eqs, head, youngest))
import ycase  # noqa: E402

CT_L2G = ("![S,T,V]: (({p}(S,T,V) & ~{bth}(S,T,V) & {ct}(T,S)) => ({ct}(V,S) & ?[X,Q,C]: ({p}(V,S,X) & {p}(V,X,Q) & "
          "{p}(C,Q,T) & (C = X | ?[R]: ({p}(R,S,C) & ~{bth}(R,S,C) & {ct}(R,S)) | ?[TA,TB]: ({bth}(TA,TB,S) & {p}(C,TA,TB))))))")
HYPS = set(("lm_M7V0 lm_M7X0 lm_M2V0 lm_M2X0 lm_ZFrtV0 lm_ZFrtX0 lm_aUbV0 lm_aUbX0 lm_M3V01 lm_M3V0X1 lm_M3X01 "
            "lm_M3X0V1 lm_ubV0 lm_ubX0 lm_uinjV01 lm_uinjV0X1 lm_uinjX01 lm_uinjX0V1 lm_cs3V0 lm_cs3X0 lm_ZcodeV0 "
            "lm_ZcodeX0 lm_uyyV0 lm_uyyX0").split())
BAD = ("fof(i_ct_l2,", "fof(i_ct_l2v,", "lm_samexb", "lm_W1dA", "fof(l1_lx_up,", "fof(l1_lx_rt,", "fof(l1_lx_rtwa,",
       "fof(l1_lm_W1,", "fof(i_hist_lx_up,", "fof(i_hist_lx_rt,", "i_hist_lx_rtwa", "fof(i_hist_lm_W1,", "st_PP",
       "fof(l2_sr_p2,", "fof(l2_sr_p2u,", "fof(l2_sr_rt,", "fof(l2_sr_rtv,", "fof(l2_sr_wcode,", "fof(l2_sr_wcodev,")
TAG = "% E9663 GA round g27 (general route, ct_l2g instead of ct_l2v, cross translations)"


def patch(cands=None):
    g23e.patch()                                  # general layer 2, no lm_W1, no lx_rtwa
    del g8.CT["ct_l2v"]
    g8.CT["ct_l2g"] = CT_L2G
    if cands:
        an = dict(l.split("\t", 1) for l in Path(cands).read_text().splitlines() if l.strip())
        for n in an:
            if n in HYPS:
                g11.FAM[n] = an[n]
    ycase.TYPED[0] = True; ycase.CT_L2V[0] = True   # typing: Rt-membership by a level-2 product is its own case


def check(txt):
    for bad in BAD:
        assert bad not in txt, bad
    assert "fof(i_ct_l2g," in txt


def subcases(names):
    want = {n[2:] if n.startswith("y_") else n for n in names}
    out = {}
    for L in sorted({n.split("__")[0] for n in want}):
        for nm, k, t, conj in ycase.subproblems(L, g11.FAM[L]):
            if nm in want:
                out[nm] = (L, k, t, conj)
    return out


def main():
    mode, outdir = sys.argv[1], HERE / sys.argv[2]
    names = [l.strip() for l in Path(sys.argv[3]).read_text().splitlines() if l.strip()] if len(sys.argv) > 3 else []
    patch(sys.argv[4] if len(sys.argv) > 4 else None)
    outdir.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    if mode == "c":
        b2 = g11.base11(2) + stat
        check(b2)
        conj = {"c_ct_l2g": g8.CT["ct_l2g"].format(**g8.NEW8)}
        for k in names:                            # optional NAMES_FILE: further preservation problems
            if k in g.INV: conj[f"c_{k}"] = g.INV[k].format(**g.NEW)
            elif k in g8.CT: conj[f"c_{k}"] = g8.CT[k].format(**g8.NEW8)
            elif k in g9.DCHAR: conj[f"c_{k}"] = g9.fmt(g9.DCHAR[k], g8.NEW8, "2")
            elif k == "dchar3": conj["c_dchar3"] = g9.fmt(g19.DCHAR3, g8.NEW8, "2")
            elif k in g16.STAT: conj[f"c_{k}"] = g16.STAT[k].format(p="p2")
            elif k.startswith("hist_"): conj[f"c_{k}"] = g11.hist2(k[5:])
            else: raise KeyError(k)
        for k, f in conj.items():
            (outdir / f"{k}.p").write_text(f"{TAG}: is {k[2:]} preserved?\n" + b2 + f"fof({k}, conjecture, {f}).\n")
        (outdir / "index.txt").write_text("\n".join(conj) + "\n")
        print("g27 c:", list(conj))
    elif mode == "y":
        b0 = g11.slim(g11.base11(0)) + stat
        check(b0)
        sc = subcases(names)
        idx = []
        for nm, (L, k, t, conj) in sc.items():
            (outdir / f"y_{nm}.p").write_text(f"{TAG}: sub-case of {L} (pattern {k}, youngest {t})\n" + b0 + f"fof(y_{nm}, conjecture, {conj}).\n")
            idx.append(f"y_{nm}")
        (outdir / "index.txt").write_text("\n".join(idx) + "\n")
        print("g27 y:", len(idx), "sub-case problems of", len(names), "requested; missing", sorted(set(n[2:] if n.startswith("y_") else n for n in names) - set(sc))[:5])
    elif mode == "t":
        tb = g11.slim(g11.base11(1))
        tb = "\n".join(ln for ln in tb.splitlines() if not g17.HISTLIKE.match(ln)) + "\n" + stat
        xb = g11.slim(g11.base11(0))
        xb = "\n".join(ln for ln in xb.splitlines() if not ln.startswith("fof(i_hist_")) + "\n" + stat
        check(tb); check(xb)
        sc = subcases(names)
        si = {}
        for L in sorted({v[0] for v in sc.values()}):
            si.update(g26.sub_index(L, g11.FAM[L]))
        it, ix, triv = [], [], 0
        for nm, (L, k, t, conj0) in sc.items():
            conj, eqs, head, tt = si[nm]
            hists = []
            for suf, virt, cross in ycase.variants_g(ycase.l2_left(conj, tt)):
                T = ycase.translate(conj, eqs, head, tt, virt, cross)
                if T is None or T == "TRUE":
                    triv += 1; continue
                (outdir / f"t_{nm}{suf}.p").write_text(f"{TAG}: translation {suf or 'regular'} of sub-case {nm}\n" + tb + f"fof(t_{nm}{suf}, conjecture, {T}).\n")
                it.append(f"t_{nm}{suf}")
                hists.append(f"fof(i_histT{suf or 'r'}, axiom, ![TT,TA,TB]: (bth(TA,TB,TT) => ({g9.relativise(T)}))).")
            (outdir / f"x_{nm}.p").write_text(f"{TAG}: strict sub-case {nm} from the histories of its translations\n" + xb + "\n".join(hists) + "\n" + f"fof(x_{nm}, conjecture, {g19.strict(conj0)}).\n")
            ix.append(f"x_{nm}")
        (outdir / "index_t.txt").write_text("\n".join(it) + "\n"); (outdir / "index_x.txt").write_text("\n".join(ix) + "\n")
        print("g27 t:", len(it), "t-problems,", len(ix), "x-problems,", triv, "trivial translations")


if __name__ == "__main__":
    main()
