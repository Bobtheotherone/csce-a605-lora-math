"""E9663 extension lemma, round g17: TRANSLATION OBLIGATIONS ("t-problems") for the open sub-cases.
A sub-case (member L, pattern k, youngest t) holds now if its translation T(L,k,t) (ycase.translate: the step
pattern at t's birth) held at that step. Every use goes to a strictly earlier step, so by strong induction on the
step number it suffices that T(L,k,t) follows from INV + STAT + the members at the CURRENT step (no acyclicity needed
among members, no time relativisation). The t-problem checks exactly that:
    INV + CT + STAT + l1(all members) |- T(L,k,t)
A proved t-problem means the open y_ sub-case is covered by the family and only the prover's search through the
historical encoding failed; an unproved one marks where a new member is needed.
(Correctness of the translation itself is checked separately: x-problems  y_sub-case <= hist(T).)
  python3 gen_ext17.py SCRATCH_DIR     (reads SCRATCH_DIR/trans16_open.tsv)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext16 as g16  # noqa: E402

HISTLIKE = re.compile(r"fof\((i_hist_|d_pT|d_bthT|d_rtT|d_upT|d_rtpT|d_fvT|d_yyT|i_dchar)")


def tbase():
    b = g11.slim(g11.base11(1))
    keep = [ln for ln in b.splitlines() if not HISTLIKE.match(ln)]
    return "\n".join(keep) + "\n" + g16.stat_axioms()


def main():
    SP = Path(sys.argv[1])
    out = HERE / "g17"; out.mkdir(exist_ok=True)
    b = tbase()
    rows = [ln.split("\t", 1) for ln in (SP / "trans16_open.tsv").read_text().splitlines() if ln.strip()]
    idx = []
    for nm, f in rows:
        (out / f"t_{nm}.p").write_text(f"% E9663 GA round g17: translation obligation of open sub-case {nm}\n" + b + f"fof(t_{nm}, conjecture, {f}).\n")
        idx.append(f"t_{nm}")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g17:", len(idx), "t-problems; base", len(b.splitlines()), "lines")


if __name__ == "__main__":
    main()
