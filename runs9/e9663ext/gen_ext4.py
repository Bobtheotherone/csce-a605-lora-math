"""E9663 extension lemma, anticipating step, round 4: PENDING-PAIR invariants.

The step lemmas of round g2 (lx_*, lm_*) talk about the step pair (a,b). Here each one is promoted to an invariant over
EVERY pending pair (A,B) of the structure: both old and A*B undefined. Then the step lemma is an instance, and
first-order proofs need no induction on the birth order. Each such invariant must itself be preserved by the step:
it is a conjecture for S' over every pending pair of S', including the new pairs that involve w.
  python3 gen_ext4.py OUTDIR [--only NAME ...] [--pp-only]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ext3 as g3  # noqa: E402


def pend(n, A, B):
    return f"({n['old']}({A}) & {n['old']}({B}) & ~?[V9]: {n['p']}({A},{B},V9))"


def yyp(n, A, B, Y, X):
    return f"({n['old']}({Y}) & {n['rtp']}({Y},{A}) & {n['fv']}({Y},{X},{B}))"


def PP(n):
    p, bth, fv, rtp = n["p"], n["bth"], n["fv"], n["rtp"]
    P = lambda A, B: pend(n, A, B)
    Yp = lambda A, B, Y, X: yyp(n, A, B, Y, X)
    return {
        "pp_ubirth": f"![A,B,Y,X,Q,U]: (({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U)) => {bth}(X,Q,U))",
        "pp_rt": f"![A,B,Y1,C,Y2,X2,F,U]: (({P('A','B')} & {Yp('A','B','Y1','C')} & {Yp('A','B','Y2','X2')} & {p}(Y2,X2,F) & {p}(C,F,U)) => C = X2)",
        "pp_up": f"![A,B,C,Y2,X2,F,U]: (({P('A','B')} & {p}(C,A,B) & {Yp('A','B','Y2','X2')} & {p}(Y2,X2,F) & {p}(C,F,U)) => C = X2)",
        "pp_M2": f"![A,B,Y,X,Y2,X2,Q]: ~({P('A','B')} & {Yp('A','B','Y','X')} & {Yp('A','B','Y2','X2')} & {p}(Y2,X2,Q) & {p}(X2,Q,X))",
        "pp_M7": f"![A,B,Y,X,Q,U,X3]: ~({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U) & {Yp('A','B','U','X3')})",
        "pp_R2": f"![A,B,S,Y,X]: ~({P('A','B')} & {p}(A,S,B) & {Yp('A','B','Y','X')} & {rtp}(S,Y))",
        "pp_M3": f"![A,B,Y,X,Q,U,S,Y2,X2,Q2,U2,Z]: ~({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U) & {p}(U,Y,S) & {Yp('A','B','Y2','X2')} & {p}(Y2,X2,Q2) & {p}(X2,Q2,U2) & {fv}(S,Z,U2))",
        "pp_injw": f"![A,B,Y,X,Y2,X2,F]: (({P('A','B')} & {Yp('A','B','Y','X')} & {Yp('A','B','Y2','X2')} & {p}(Y,X,F) & {p}(Y2,X2,F)) => Y = Y2)",
        "pp_ub": f"![A,B,Y,X,Q,U,Z]: ~({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U) & {fv}(B,Z,U))",
        "pp_ww": f"![A,B,Y1,Y,X]: ~({P('A','B')} & ({Yp('A','B','Y1','A')} | {p}(A,A,B)) & {Yp('A','B','Y','X')} & {p}(Y,X,B))",
        "pp_corner": f"![A,B,Y,X,Q,U,S]: ~({P('A','B')} & {Yp('A','B','Y','X')} & {p}(Y,X,Q) & {p}(X,Q,U) & {p}(U,Y,S) & {p}(A,S,B))",
    }


def main():
    args = sys.argv[1:]
    out = Path(args[0])
    only = args[args.index("--only") + 1:] if "--only" in args else None
    pp_only = "--pp-only" in args
    out.mkdir(parents=True, exist_ok=True)
    base = g3.build(g3.INV)
    ppo, ppn = PP(g3.OLD), PP(g3.NEW)
    base += "% ---------------- pending-pair invariants of S\n" + "\n".join(f"fof(i_{k}, axiom, {v})." for k, v in ppo.items()) + "\n"
    conj = {} if pp_only else {k: v.format(**g3.NEW) for k, v in {**g3.INV, **g3.EXTRA_CONJ}.items()}
    conj.update(ppn)
    n = 0
    for name, f in conj.items():
        if only and name not in only:
            continue
        (out / f"c_{name}.p").write_text(f"% E9663 extension lemma (anticipating step, pending-pair invariants): is '{name}' preserved?\n"
                                         + base + f"fof(c_{name}, conjecture, {f}).\n")
        n += 1
    print("wrote", n, "problems to", out)


if __name__ == "__main__":
    main()
