"""Round g28u: time-free invariants RESTRICTED TO UNDEFINED PAIRS (2026-12-02 ~12:55; agent-derived).

Diagnosis (NOTEBOOK 2026-12-02 ~12:50): the members lm_* are needed only at the pending pair (a, b), and a*b is
undefined. Their time-free forms st_<F>T were stated for EVERY pair (A, B), including pairs whose product is defined.
For R2 the pattern is harmful only while A*B is undefined (then the law later forces the product S*XY = A, which
involves no new element). With A*B defined, that product already exists. The all-pairs form asks the induction for
more than the construction needs.
Restricted form st_<F>U:  ![vars]: ~(BODY & ~?[UV]: p(A,B,UV))      (instance A=a, B=b is the member, by s_undef)
Preservation of st_<F>U: in the post-state the pair (A, B) is undefined (~?[UV]: p2(A,B,UV)).
This round rewrites base.ax (every i_st_<F>T of the 13 families -> restricted; FV2, aQb, P3, K2, K3 unchanged) and the
given g28d problems (conjecture gets "& ~(?[UV]: p2(A,B,UV))").
  python3 gen_ext28u.py SRCDIR OUTDIR NAMES_FILE
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

FAMS = ["M3", "M7", "M2", "ub", "cs3", "aUb", "uyy", "Zcode", "ZFrt", "YRt", "R2", "rtwb", "upb"]
TAG = "% E9663 GA round g28u (time-free invariants restricted to undefined pairs)"


def restrict_axiom(line, p):
    m = re.match(r"^fof\((i_st_(\w+)T), axiom, (!\[[^\]]*\]): ~\((.*)\)\)\.$", line.strip())
    if not m or m.group(2) not in FAMS:
        return None
    return f"fof({m.group(1)}, axiom, {m.group(3)}: ~({m.group(4)} & ~(?[UV]: {p}(A,B,UV)))).\n"


def main():
    src, out, names = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]).read_text().split()
    out.mkdir(exist_ok=True)
    nb, lines = 0, []
    for line in (src / "base.ax").read_text().splitlines(keepends=True):
        r = restrict_axiom(line, "p")
        if r:
            nb += 1
            lines.append(r)
        else:
            lines.append(line)
    assert nb == len(FAMS), nb
    (out / "base.ax").write_text("".join(lines))
    idx = []
    for nm in names:
        txt = (src / f"{nm}.p").read_text()
        m = re.search(r"fof\((\w+), conjecture, (!\[[^\]]*\]): ~\((.*)\)\)\.\s*$", txt, re.S)
        assert m, nm
        new = (f"{TAG}: {nm} with the pair (A,B) undefined after the step\ninclude('base.ax').\n"
               f"fof({m.group(1)}, conjecture, {m.group(2)}: ~({m.group(3)} & ~(?[UV]: p2(A,B,UV)))).\n")
        (out / f"{nm}.p").write_text(new)
        idx.append(nm)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g28u: base with {nb} restricted families; {len(idx)} problems")


if __name__ == "__main__":
    main()
