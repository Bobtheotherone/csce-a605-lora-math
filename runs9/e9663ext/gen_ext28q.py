"""Round g28q: the level-2 completion core Lq (2026-12-02 ~13:20; agent-derived).

Diagnosis (NOTEBOOK 13:10-13:20): in every family built on the level-2 structure LEV2(Y,XY,Q,CU,U) (M3, M7, M2, ub,
cs3, aUb, uyy, Zcode, ZFrt) the position Q is open in EVERY conjunct. At Q = w we have Y = a, XY = b, and the exact
pre-image always contains
  Lq:  B = b*(b*a), A in Rt+(a)          (a is a yy-element of the pair (A,B), with partner b)
       b = U*(U*CU), a in Rt+(CU)        (CU is a yy-element of the pending pair (a,b), with partner U)
       coef_{A,B}(CU)                    (CU*A = B, or B = CU*(CU*W) with A in Rt+(W))
i.e. the pending pair is the (yy-element, partner) pair of a second pair (A,B), and a yy-element of the pending pair
is a coefficient of (A,B). GA evidence: all 12 variants (rt/up x rt/up x 3 coefficient forms) 0 hits in 2,910 + 1,230
fresh states (pretest.py); dropping the coefficient: 2,419 hits; dropping a in Rt(CU): 5 hits.
Time-free form (a, b replaced by arbitrary Aa, Bb), pre-state axioms i_st_Lq_<v>.
This round: base = g28r base + the 12 Lq axioms;
  (1) every open g28d case at position Q or Q2, unchanged conjecture, on the new base;
  (2) the generic positions of each Lq variant (V = w, all other variables != w) and its "now" case.
  python3 gen_ext28q.py G28D_DIR G28R_DIR OUTDIR OPEN_Q_LIST
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

TAG = "% E9663 GA round g28q (level-2 completion core Lq)"
YYA = {"r": [("R1", "Aa", "A")], "u": [("A", "X1", "K1"), ("X1", "K1", "Aa")]}
YYC = {"r": [("R", "CU", "Aa")], "u": [("Aa", "X2", "K2"), ("X2", "K2", "CU")]}
COEF = {"1": [("CU", "A", "B")],
        "2r": [("R3", "W", "A"), ("CU", "W", "P3"), ("CU", "P3", "B")],
        "2u": [("A", "X3", "K3"), ("X3", "K3", "W"), ("CU", "W", "P3"), ("CU", "P3", "B")]}
CORE = [("Bb", "Aa", "P"), ("Bb", "P", "B"), ("U", "CU", "P2"), ("U", "P2", "Bb")]


def variants():
    for a, fa in YYA.items():
        for c, fc in YYC.items():
            for k, fk in COEF.items():
                atoms = CORE + fa + fc + fk
                vs = []
                for t in atoms:
                    for v in t:
                        if v not in vs:
                            vs.append(v)
                yield f"Lq_{a}{c}{k}", atoms, vs


def body(atoms, p):
    return " & ".join(f"{p}({x},{y},{z})" for (x, y, z) in atoms)


def main():
    d28, d28r, out, qlist = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]).read_text().split()
    out.mkdir(exist_ok=True)
    ax = "".join(f"fof(i_st_{n}, axiom, ![{','.join(vs)}]: ~({body(at, 'p')})).\n" for n, at, vs in variants())
    (out / "base.ax").write_text((d28r / "base.ax").read_text() + "% ---- level-2 completion core Lq (round g28q)\n" + ax)
    idx = []
    for nm in qlist:
        txt = (d28 / f"{nm}.p").read_text()
        m = re.search(r"(fof\(\w+, conjecture, .*\)\.)\s*$", txt, re.S)
        (out / f"{nm}.p").write_text(f"{TAG}: {nm} on base + Lq\ninclude('base.ax').\n{m.group(1)}\n")
        idx.append(nm)
    for n, at, vs in variants():
        for v in vs + ["now"]:
            if v == "now":
                ex = " & ".join(f"{u} != w" for u in vs)
            else:
                ex = f"{v} = w & " + " & ".join(f"{u} != w" for u in vs if u != v)
            nm = f"q_st_{n}__g{v}"
            (out / f"{nm}.p").write_text(f"{TAG}: st_{n} generic position {v}\ninclude('base.ax').\n"
                                         f"fof({nm}, conjecture, ![{','.join(vs)}]: ~({body(at, 'p2')} & {ex})).\n")
            idx.append(nm)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g28q: {len(qlist)} Q-cases + {len(idx) - len(qlist)} Lq generic cases")


if __name__ == "__main__":
    main()
