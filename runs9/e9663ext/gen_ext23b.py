"""Round g23b = round g23 with lx_rt replaced (lx_rt is FALSE under the order (Y2,x2), (x1, Y2*x2), (a,b) when two
members of Y(a,b) have different x; NOTEBOOK 2026-12-02 05:2x):
  lx_rtwa: ... => (C = X2 | p(C,a,b))      lx_rtwb: ... => (C = X2 | bth(C,F,U))
Writes g23b/ (same problems as round g23 minus the two proved layer-2 lemmas, which used lx_rt and are redone here).
  python3 gen_ext23b.py
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext11 as g11  # noqa: E402
import gen_ext23 as g23  # noqa: E402

BODY = "(yy(Y1) & fv(Y1,C,b) & yy(Y2) & fv(Y2,X2,b) & p(Y2,X2,F) & p(C,F,U))"
LX_RTWA = f"![Y1,C,Y2,X2,F,U]: ({BODY} => (C = X2 | p(C,a,b)))"
LX_RTWB = f"![Y1,C,Y2,X2,F,U]: ({BODY} => (C = X2 | bth(C,F,U)))"


_ORIG_PATCH = g23.patch


def patch(drop=()):
    _ORIG_PATCH(drop)
    new = {}
    for k, v in g11.FAM.items():
        if k == "lx_rt":
            new["lx_rtwa"] = LX_RTWA; new["lx_rtwb"] = LX_RTWB
        else:
            new[k] = v
    g11.FAM.clear(); g11.FAM.update(new)


def main():
    import gen_ext23
    orig = gen_ext23.patch
    gen_ext23.patch = lambda drop=(): patch(drop)
    old = HERE / "g23"
    tmp = HERE / "g23_keep"
    old.rename(tmp)
    try:
        gen_ext23.main()
        (HERE / "g23").rename(HERE / "g23b")
    finally:
        tmp.rename(old)
        gen_ext23.patch = orig
    print("g23b written; lx_rt replaced by lx_rtwa, lx_rtwb")


if __name__ == "__main__":
    main()
