"""E9663 extension lemma, round g25: the corrected base of round g23 PLUS validated virtual analogs of members
(each regular level-2 code pattern p(X,Q,U) of a member replaced by p(CU,Q,U) & p(CU,a,b); NOTEBOOK 2026-12-02).
The analogs enter as members (layer-1 lemmas and histories); their own sub-case proofs are a later obligation.
  s_*.p  the five layer-2 lemmas without a sound proof (sr_rtv sr_up sr_fv sr_code sr_wcodev)
  c_*.p  preservation problems given as further arguments (names as in round g23, e.g. c_dec)
  python3 gen_ext25.py ANALOGS_TSV [c_NAME ...]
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
import gen_ext23b as g23  # noqa: E402  (lx_rt -> lx_rtwa, lx_rtwb)


def main():
    tsv, extra_c = Path(sys.argv[1]), sys.argv[2:]
    g23.patch(["lm_W1"])
    for line in tsv.read_text().splitlines():
        if line.strip():
            k, f = line.split("\t", 1); g11.FAM[k] = f
    out = HERE / "g25b"; out.mkdir(exist_ok=True)
    stat = g16.stat_axioms() + g19.extra()
    b1 = g.build(g.INV) + g8.D_CT2 + "".join(f"fof(i_{k}, axiom, {v.format(**g8.OLD8)}).\n" for k, v in g8.CT.items())
    b1 = b1 + stat + "% ---- layer-1 lemmas (members incl. virtual analogs)\n" + g5.ax(g11.FAM, "l1")
    idx = []
    for k in ("sr_rtv", "sr_up", "sr_fv", "sr_code", "sr_wcodev"):
        (out / f"s_{k}.p").write_text(f"% E9663 GA round g25b (corrected base, lx_rtw, no lm_W1, + validated candidate members): layer-2 lemma {k}\n" + b1 + f"fof(s_{k}, conjecture, {g5.L2[k]}).\n")
        idx.append(f"s_{k}")
    if extra_c:
        b2 = g11.base11(2) + stat
        for c in extra_c:
            src = (HERE / "g23b" / f"{c}.p").read_text().splitlines()
            conj = [l for l in src if l.startswith(f"fof({c}, conjecture,")][0]
            (out / f"{c}.p").write_text(f"% E9663 GA round g25b (corrected base, lx_rtw, no lm_W1, + validated candidate members): {c}\n" + b2 + conj + "\n")
            idx.append(c)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g25:", len(idx), "problems;", len(g11.FAM), "members")


if __name__ == "__main__":
    main()
