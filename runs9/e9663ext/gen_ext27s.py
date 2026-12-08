"""Round g27s: STATIC creation-time histories of the members (2,026-12-02, after ct_noage2 proved 2,807 of 2,807).
The relativised histories i_hist_M ("M held at the step of every earlier element TT") are hard for the prover to use.
For an element T born from (A,B), the products of a member's configuration at T's step are, in the current structure:
  Y in Y(A,B) with x_Y = X   <=>  p(Y,T,X) with Y, X created before T   (the level-1 product of T's step)
  any other product           =   a product among elements created before T (it existed at T's step)
So ct_M := ![T,A,B,..]: ~(bth(A,B,T) & <M's configuration with a:=A, b:=B, yy(Y)&fv(Y,X,b) := p(Y,T,X)> & ct(V,T) for
every variable V)  (or "... => head" for implicational members) holds whenever M held at every earlier step.  rtp/rt/up
atoms are expanded (one ct_M variant per rt/up choice).  Preservation c_ct_M: T = w gives M at the current step (l1_M),
T old gives the old ct_M; a proof of c_ct_M is thereby also the check that the transformation is right.
  python3 gen_ext27s.py c OUTDIR MEMBERS_FILE CANDS_TSV        c_ct_<M>* preservation problems
  python3 gen_ext27s.py y OUTDIR NAMES_FILE CANDS_TSV          sub-cases on the base + ct_noage2 + all ct_<M>*
MEMBERS_FILE lists the members whose static histories enter the base (those in the ledger closure).
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import itertools
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27n  # noqa: E402,F401  (ct_noage2 patch)
import gen_ext27 as g27  # noqa: E402
import gen_ext8 as g8  # noqa: E402
import ycase  # noqa: E402

CONST = {"a": "TA0", "b": "TB0"}


def static_forms(name, formula):
    """-> list of (suffix, template) static creation-time forms of member `name`; None if unsupported"""
    vs, atoms, head = ycase.parse(formula)
    A = [ycase.atom(x) for x in atoms]
    n = [0]

    def fresh(p):
        n[0] += 1
        return f"{p}s{n[0]}"
    c = lambda x: CONST.get(x, x)
    yyv = [x[1] for x in A if x[0] == "yy"]
    fvb = {x[1]: x[2] for x in A if x[0] == "fv" and x[3] == "b"}
    base, choices = [], []
    used_fv = set()
    for x in A:
        k = x[0]
        if k == "yy":
            Y = x[1]
            if Y in fvb:
                base.append(("p", c(Y), "TT0", c(fvb[Y]))); used_fv.add(Y)
            else:
                base.append(("p", c(Y), "TT0", fresh("X")))
        elif k == "fv":
            if x[3] == "b" and x[1] in yyv:
                continue
            S, X, F = map(c, x[1:])
            P = fresh("P"); base += [("p", X, S, P), ("p", X, P, F)]
        elif k in ("p", "bth"):
            base.append((k,) + tuple(map(c, x[1:])))
        elif k in ("eq", "neq"):
            base.append((k,) + tuple(map(c, x[1:])))
        elif k == "old":
            continue
        elif k in ("rtp", "rt", "up"):
            S, C = map(c, x[1:])
            R, X, Q = fresh("R"), fresh("X"), fresh("Q")
            rt = [("p", R, S, C)]; up = [("p", C, X, Q), ("p", X, Q, S)]
            choices.append([("r", rt), ("u", up)] if k == "rtp" else ([("r", rt)] if k == "rt" else [("u", up)]))
        else:
            return None
    out = []
    for combo in itertools.product(*choices) if choices else [()]:
        body = list(base) + [a for (_, lst) in combo for a in lst]
        suf = "".join(s for s, _ in combo)
        var = []
        for a in body:
            for v in (a[1:] if a[0] != "bth" else a[1:]):
                if v not in var and v != "TT0" and v[0].isupper():
                    var.append(v)
        for v in ("TA0", "TB0"):
            if v not in var:
                var.append(v)

        def fmt(a):
            if a[0] == "p": return "{p}(%s,%s,%s)" % a[1:]
            if a[0] == "bth": return "{bth}(%s,%s,%s)" % a[1:]
            if a[0] == "eq": return f"{a[1]} = {a[2]}"
            return f"{a[1]} != {a[2]}"
        lits = ["{bth}(TA0,TB0,TT0)"] + [fmt(a) for a in body] + ["{ct}(%s,TT0)" % v for v in var]
        allv = ["TT0"] + var
        if head is None:
            f = f"![{','.join(allv)}]: ~({' & '.join(lits)})"
        else:
            h = head
            for k2, v2 in CONST.items():
                h = __import__("re").sub(rf"\b{k2}\b", v2, h)
            h = h.replace("bth(", "{bth}(")
            f = f"![{','.join(allv)}]: (({' & '.join(lits)}) => ({h}))"
        out.append((suf, f))
    return out


def patch(cands, members):
    g27.patch(cands)
    import gen_ext11 as g11
    added = []
    for L in members:
        if L not in g11.FAM:
            print("not a member:", L); continue
        sf = static_forms(L, g11.FAM[L])
        if sf is None:
            print("unsupported:", L); continue
        for suf, f in sf:
            g8.CT[f"ct_{L}{suf}"] = f; added.append(f"ct_{L}{suf}")
    return added


def main():
    mode, outdir = sys.argv[1], HERE / sys.argv[2]
    names = [l.strip() for l in Path(sys.argv[3]).read_text().splitlines() if l.strip()]
    members = [l.strip() for l in (HERE / "g27s_members.txt").read_text().splitlines() if l.strip()]
    added = patch(sys.argv[4], members)
    g27.TAG = "% E9663 GA round g27s (g27 base + ct_noage2 + static creation-time histories ct_<member>)"
    g27.patch = lambda cands=None: None            # already patched
    if mode == "c":
        sys.argv = [sys.argv[0], "c", sys.argv[2], str(outdir / "_cnames.txt")]
        outdir.mkdir(exist_ok=True); (outdir / "_cnames.txt").write_text("\n".join(added) + "\n")
    else:
        sys.argv = [sys.argv[0], "y", sys.argv[2], sys.argv[3]]
    print(len(added), "static histories:", added[:6], "...")
    g27.main()


if __name__ == "__main__":
    main()
