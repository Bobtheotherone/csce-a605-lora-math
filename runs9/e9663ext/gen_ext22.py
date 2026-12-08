"""E9663 extension lemma, round g22: second repair - the creation-time axiom ct_l2 is FALSE at adverse steps.
ct_l2 said: a non-birth s*t = v with t older than s has the regular level-2 shape t = x*(v*x), x = v*s. The
Up-anticipated level-2 products of round g20 (w*(C*Q) = Z, C*a = b, Q = Z*x_Z) break it: checked on 12 adverse
states (ctl2check.py), 12 violations, all covered by the weakening
  ct_l2v: ... => (ct(v,s) & ?[X,Q]: (p(v,s,X) & p(v,X,Q) & (p(X,Q,t) | ?[C,TA,TB]: (bth(TA,TB,s) & p(C,TA,TB) & p(C,Q,t)))))
(pool drives: 9,611 level-2 products, 0 violations of ct_l2 itself).
This round = round g20's repair (lx_upb, sr_p2u) + ct_l2v for ct_l2 in every base, everything regenerated:
  s_*.p (7 layer-2 lemmas), c_*.p (INV, CT incl. c_ct_l2v, DCHAR1-3, all histories, all static invariants incl. J, I
  and the pending-pair family of round g21).
NOTE: ycase's typed split pruned level-2 witnesses using ct_l2; with ct_l2v that pruning is no longer valid, so the
y_/t_/x_ sub-case rounds must be regenerated with a fourth witness type before they count.
  python3 gen_ext22.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext20 as g20  # noqa: E402
import gen_ext21 as g21  # noqa: E402

CT_L2V = ("![S,T,V]: (({p}(S,T,V) & ~{bth}(S,T,V) & {ct}(T,S)) => ({ct}(V,S) & ?[X,Q]: ({p}(V,S,X) & {p}(V,X,Q) & "
          "({p}(X,Q,T) | ?[C,TA,TB]: ({bth}(TA,TB,S) & {p}(C,TA,TB) & {p}(C,Q,T))))))")


def patch():
    g20.patch()
    g16.STAT.update(g21.PP)
    del g8.CT["ct_l2"]
    g8.CT["ct_l2v"] = CT_L2V


def main():
    patch()
    out = HERE / "g22"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members, lx_upb for lx_up)\n" + g5.ax(g11.FAM, "l1")
    idx = []
    for k, f in g5.L2.items():
        (out / f"s_{k}.p").write_text(f"% E9663 GA round g22: layer-2 lemma {k} (lx_up, sr_p2, ct_l2 repaired)\n" + b1 + f"fof(s_{k}, conjecture, {f}).\n")
        idx.append(f"s_{k}")
    b2 = g11.base11(2) + stat
    assert "i_ct_l2v" in b2 and "fof(i_ct_l2," not in b2
    conj = {f"c_{k}": v.format(**g.NEW) for k, v in g.INV.items()}
    conj.update({f"c_{k}": v.format(**g8.NEW8) for k, v in g8.CT.items()})
    conj.update({f"c_{k}": g9.fmt(v, g8.NEW8, "2") for k, v in g9.DCHAR.items()})
    conj["c_dchar3"] = g9.fmt(g19.DCHAR3, g8.NEW8, "2")
    conj.update({f"c_hist_{k}": g11.hist2(k) for k in g11.FAM})
    conj.update({f"c_{k}": v.format(p="p2") for k, v in g16.STAT.items()})
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g22: is {k[2:]} preserved? (lx_up, sr_p2, ct_l2 repaired)\n" + b2 + f"fof({k}, conjecture, {f}).\n")
        idx.append(k)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g22:", len(g5.L2), "layer-2 problems,", len(conj), "preservation problems")


if __name__ == "__main__":
    main()
