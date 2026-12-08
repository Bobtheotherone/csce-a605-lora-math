"""E9663 extension lemma, round g20: REPAIR after the lx_up finding (NOTEBOOK 2026-12-02 ~04:20).
lx_up (C*a = b, Y2 in Y(a,b), C*(Y2*x_Y2) = U defined => C = x_Y2) is FALSE at reachable steps (adverse order:
(C, Y2*X2) processed while (A0,B0) is pending). The formal step itself is fine (d_l2 ranges over rtw = Rt(w) or Up(w),
so it sets w*U := Y2 like the Python GA), but the layer-2 characterisation sr_p2 relied on lx_up to say that every
level-2 product is a regular one, w*u_Z = Z. Repair:
  lx_upb  (replaces lx_up): ... => (C = X2 | bth(C,F,U))      (in the counterexamples U is born as (C,F))
  sr_p2u  (replaces sr_p2): sr_p2 plus the Up-anticipated level-2 products
          (X = w & ?[C,XZ,Q]: (p(C,a,b) & yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(C,Q,Y)))
Everything that used l1_lx_up or l2_sr_p2 is re-proved here:
  s_*.p  layer-2 lemmas (L2 with sr_p2u) from INV + CT + STAT + l1 (members, lx_upb instead of lx_up)
  c_*.p  preservation of INV, CT, DCHAR1-3, every member's history, every static invariant (base11(2) patched)
  python3 gen_ext20.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext3 as g  # noqa: E402
import gen_ext5 as g5  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import gen_ext9 as g9  # noqa: E402
import gen_ext10 as g10  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext12 as g12  # noqa: E402,F401
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402

LX_UPB = "![C,Y2,X2,F,U]: ((p(C,a,b) & yy(Y2) & fv(Y2,X2,b) & p(Y2,X2,F) & p(C,F,U)) => (C = X2 | bth(C,F,U)))"
SR_P2U = ("![X,Y,Z]: (p2(X,Y,Z) <=> (p(X,Y,Z) | (X = a & Y = b & Z = w) | (Y = w & yy(X) & fv(X,Z,b)) | "
          "(X = w & ?[XZ,Q]: (yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(XZ,Q,Y))) | "
          "(X = w & ?[C,XZ,Q]: (p(C,a,b) & yy(Z) & fv(Z,XZ,b) & p(Z,XZ,Q) & p(C,Q,Y)))))")
NEWST = {
    "st_J": "![X,Y1,Y2,B,F]: (({p}(X,Y1,B) & {p}(X,Y2,B) & {p}(Y1,X,F) & {p}(Y2,X,F)) => Y1 = Y2)",
    "st_I": "![X1,Y1,X2,Y2,P1,P2,B,F]: (({p}(X1,Y1,P1) & {p}(X1,P1,B) & {p}(X2,Y2,P2) & {p}(X2,P2,B) & {p}(Y1,X1,F) & {p}(Y2,X2,F)) => Y1 = Y2)",
}


def patch():
    del g11.FAM["lx_up"]
    g11.FAM["lx_upb"] = LX_UPB
    g5.L2["sr_p2"] = SR_P2U
    g16.STAT.update(NEWST)


def main():
    patch()
    out = HERE / "g20"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    # layer 2: from INV + CT + STAT + members (as in round g5s, with the larger family)
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members, lx_upb for lx_up)\n" + g5.ax(g11.FAM, "l1")   # NOT slimmed: needs d_p1, d_l2, d_p2
    idx = []
    for k, f in g5.L2.items():
        (out / f"s_{k}.p").write_text(f"% E9663 GA round g20: layer-2 lemma {k} (lx_up repaired)\n" + b1 + f"fof(s_{k}, conjecture, {f}).\n")
        idx.append(f"s_{k}")
    # layer 3: preservation, base11(2) patched
    b2 = g11.base11(2) + stat
    conj = {f"c_{k}": v.format(**g.NEW) for k, v in g.INV.items()}
    conj.update({f"c_{k}": v.format(**g8.NEW8) for k, v in g8.CT.items()})
    conj.update({f"c_{k}": g9.fmt(v, g8.NEW8, "2") for k, v in g9.DCHAR.items()})
    conj["c_dchar3"] = g9.fmt(g19.DCHAR3, g8.NEW8, "2")
    conj.update({f"c_hist_{k}": g11.hist2(k) for k in g11.FAM})
    conj.update({f"c_{k}": v.format(p="p2") for k, v in g16.STAT.items()})
    for k, f in conj.items():
        (out / f"{k}.p").write_text(f"% E9663 GA round g20: is {k[2:]} preserved? (lx_up repaired)\n" + b2 + f"fof({k}, conjecture, {f}).\n")
        idx.append(k)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g20:", len(g5.L2), "layer-2 problems,", len(conj), "preservation problems")


if __name__ == "__main__":
    main()
