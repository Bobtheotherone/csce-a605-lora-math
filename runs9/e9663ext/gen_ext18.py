"""E9663 extension lemma, round g18: TRANSLATION CHECKS ("x-problems").
For an open sub-case (member L, pattern k, youngest t) with translation T = ycase.translate(...):
    INV + CT + TIMEDEFS + DCHAR + STAT + hist(T)  |-  the sub-case (the y_ conjecture of rounds g14-g16)
where hist(T) = "T held at every past step" (relativised exactly like the members' historical versions).
Together with the t-problem (round g17: INV + CT + STAT + members |- T, valid at every step, so hist(T) holds by
strong induction on the step number) this closes the sub-case without trusting the translator: the prover checks
the backward translation itself.
  python3 gen_ext18.py SCRATCH_DIR NAMES_FILE     (NAMES_FILE: lines L__kt; reads SCRATCH_DIR/trans16_open.tsv)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext9 as g9  # noqa: E402
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import ycase  # noqa: E402


def xbase():
    b = g11.slim(g11.base11(0))
    keep = [ln for ln in b.splitlines() if not ln.startswith("fof(i_hist_")]
    return "\n".join(keep) + "\n" + g16.stat_axioms()


def histT(T):
    return f"![TT,TA,TB]: (bth(TA,TB,TT) => ({g9.relativise(T)}))"


def main():
    SP, names = Path(sys.argv[1]), Path(sys.argv[2])
    ycase.TYPED[0] = True
    tr = dict(ln.split("\t", 1) for ln in (SP / "trans16_open.tsv").read_text().splitlines() if ln.strip())
    out = HERE / "g18"; out.mkdir(exist_ok=True)
    b = xbase()
    want = [ln.strip() for ln in names.read_text().splitlines() if ln.strip()]
    subs = {}
    idx = []
    for nm in want:
        L = nm.split("__")[0]
        if L not in subs:
            subs[L] = {n: f for n, k, t, f in ycase.subproblems(L, g11.FAM[L])}
        T = tr[nm]
        (out / f"x_{nm}.p").write_text(f"% E9663 GA round g18: translation check for sub-case {nm}\n" + b +
                                       f"fof(hist_T, axiom, {histT(T)}).\n" + f"fof(x_{nm}, conjecture, {subs[L][nm]}).\n")
        idx.append(f"x_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g18:", len(idx), "x-problems; base", len(b.splitlines()), "lines")


if __name__ == "__main__":
    main()
