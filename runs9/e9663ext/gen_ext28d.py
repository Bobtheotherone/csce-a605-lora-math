"""Round g28d: the time-free invariants split into DNF conjuncts, then generic positions (2026-12-02 ~12:15; agent-derived).

Correction of 12:05: in the flat position split, a witness variable is free when its disjunct does not hold, so a
witness case is as strong as the whole invariant on the other branch.  The genuine decomposition first expands the
body of st_<F>T into DNF conjuncts (pure conjunctions; every variable is then constrained), and only then splits by the
position of w.  This round generates, for every family F, every conjunct k and every variable V of conjunct k:
    d_st_<F>T_k__g<V>:  ![vars_k]: ~(CONJ_k(p2) & V = w & U != w for all other U in vars_k)     (generic case)
    d_st_<F>T_k__now:   ![vars_k]: ~(CONJ_k(p2) & U != w for all U)                             (no w)
Merges (two or more variables equal to w) are NOT covered here: they need a second split (round g28m, to come).
Base: g27tf base (x2 base, 13 time-free families) + st_FV2, st_aQb, st_P3, st_K2, st_K3 (round g28).
  python3 gen_ext28d.py OUTDIR CANDS_TSV [FAMILY...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_ext27tf as tf  # noqa: E402
import gen_ext27 as g27  # noqa: E402
import gen_ext16 as g16  # noqa: E402
import gen_ext19 as g19  # noqa: E402
import gen_ext11 as g11  # noqa: E402

NEW = {
    "FV2": (["X1", "S", "P1", "F", "X2", "P2"], "{p}(X1,S,P1) & {p}(X1,P1,F) & {p}(X2,F,P2) & {p}(X2,P2,S)"),
    "aQb": (["A", "B", "Y", "XY", "Q", "R1", "X1", "K1", "P1"],
            "({p}(R1,Y,A) | ({p}(A,X1,K1) & {p}(X1,K1,Y))) & {p}(XY,Y,P1) & {p}(XY,P1,B) & {p}(Y,XY,Q) & {p}(A,Q,B)"),
    "P3": (["A", "S", "B", "X", "P"], "{p}(A,S,B) & {p}(X,S,P) & {p}(X,P,B)"),
    "K2": (["Y", "C", "Q", "U", "S", "Z", "P"], "{p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Z,S,P) & {p}(Z,P,U)"),
    "K3": (["C", "Y", "Y2", "D", "Q", "U", "S", "Q2", "U2", "Z", "P"],
           "{p}(C,Y,D) & {p}(C,Y2,D) & {p}(Y,C,Q) & {p}(C,Q,U) & {p}(U,Y,S) & {p}(Y2,C,Q2) & {p}(C,Q2,U2) & "
           "{p}(Z,S,P) & {p}(Z,P,U2)"),
}
TAG = "% E9663 GA round g28d (DNF conjuncts x generic positions)"


# ---------------------------------------------------------------- a small parser for the flat bodies
def tokens(s):
    return re.findall(r"[A-Za-z][A-Za-z0-9_]*\([^()]*\)|!=|[A-Za-z][A-Za-z0-9_]*|[()&|~=]", s)


def parse(s):
    toks = tokens(s)
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat(t=None):
        x = toks[pos[0]]
        assert t is None or x == t, (t, x, toks[pos[0]:pos[0] + 5])
        pos[0] += 1
        return x

    def disj():
        xs = [conj_()]
        while peek() == "|":
            eat("|")
            xs.append(conj_())
        return ("or", xs) if len(xs) > 1 else xs[0]

    def conj_():
        xs = [unary()]
        while peek() == "&":
            eat("&")
            xs.append(unary())
        return ("and", xs) if len(xs) > 1 else xs[0]

    def unary():
        t = peek()
        if t == "~":
            eat("~")
            return ("not", unary())
        if t == "(":
            eat("(")
            x = disj()
            eat(")")
            return x
        a = eat()
        if peek() in ("=", "!="):
            op = eat()
            b = eat()
            return ("lit", f"{a} {op} {b}")
        return ("lit", a)

    tree = disj()
    assert pos[0] == len(toks), toks[pos[0]:]
    return tree


def dnf(t):
    if t[0] == "lit":
        return [[t[1]]]
    if t[0] == "not":
        assert t[1][0] == "lit", "negation of a compound formula"
        return [["~" + t[1][1]]]
    if t[0] == "or":
        return [c for x in t[1] for c in dnf(x)]
    out = [[]]
    for x in t[1]:
        out = [a + b for a in out for b in dnf(x)]
    return out


def lit_vars(lit):
    m = re.match(r"~?[a-z][A-Za-z0-9_]*\(([^()]*)\)$", lit)
    if m:
        return [v for v in m.group(1).split(",") if v[:1].isupper()]
    return [v for v in re.findall(r"[A-Z][A-Za-z0-9_]*", lit)]


def pos_vars(conj):
    """variables of positive p2-atoms (the positions where w can sit)"""
    out = []
    for lit in conj:
        if lit.startswith("p2("):
            for v in lit_vars(lit):
                if v not in out:
                    out.append(v)
    return out


def all_vars(conj):
    out = []
    for lit in conj:
        for v in lit_vars(lit):
            if v not in out:
                out.append(v)
    return out


def main():
    out = HERE / sys.argv[1]
    tf.g27.patch(sys.argv[2])
    fams = sys.argv[3:] or list(tf.FAMILIES)
    out.mkdir(exist_ok=True)
    tfa = "".join(f"fof(i_st_{F}T, axiom, {tf.formula(F, tf.PRE)}).\n" for F in tf.FAMILIES)
    new = "".join(f"fof(i_st_{n}, axiom, ![{','.join(vs)}]: ~({body.format(p='p')})).\n" for n, (vs, body) in NEW.items())
    b2 = g11.base11(2) + g16.stat_axioms() + g19.extra() + "% ---- time-free invariants (g27tf + g28)\n" + tfa + new
    g27.check(b2)
    (out / "base.ax").write_text(b2)
    idx, summary = [], []
    for F in fams:
        vs, body = tf.fam(F, tf.POST)
        cs = dnf(parse(body))
        summary.append(f"{F}: {len(cs)} conjuncts")
        for k, c in enumerate(cs):
            av = all_vars(c)
            pv = pos_vars(c)
            core = " & ".join(c)
            for v in pv + ["now"]:
                if v == "now":
                    extra = " & ".join(f"{u} != w" for u in av)
                else:
                    extra = f"{v} = w & " + " & ".join(f"{u} != w" for u in av if u != v)
                nm = f"d_st_{F}T_{k}__g{v}"
                (out / f"{nm}.p").write_text(f"{TAG}: st_{F}T conjunct {k}, generic position {v}\ninclude('base.ax').\n" +
                                             f"fof({nm}, conjecture, ![{','.join(av)}]: ~({core} & {extra})).\n")
                idx.append(nm)
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g28d:", len(idx), "problems;", "; ".join(summary))


if __name__ == "__main__":
    main()
