"""Round g28m: COMPLETE preservation splits for small time-free invariants (2026-12-02 ~12:30; agent-derived).

For a pure-conjunction invariant K (variables V1..Vn) the post-step occurrences are split by the exact set W of
variables equal to w:
  W empty                -> m_st_<K>__now      (all variables != w)
  W = {V}                -> m_st_<K>__g<V>     (V = w, all others != w)
  W independent, |W| > 1 -> m_st_<K>__m<V1>_<V2>...  (W = w, all others != w)
  W not independent      -> excluded by the lemma nw (no product of the new state involves w twice), proved
                            separately as m_nw from l2_sr_p2g.
Combining problem c_st_<K>: K after the step, from case_* (all the cases above) and lem_m_nw.  It is complete by
construction: every assignment has some set W, and every W is either listed or not independent.
Base: round g28d base.ax (g27tf base + FV2, aQb, P3, K2, K3) plus the extra invariants of this round.
  python3 gen_ext28m.py OUTDIR BASEFILE NAME=x*y=z,... [NAME=...]
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import itertools
import sys
from pathlib import Path

TAG = "% E9663 GA round g28m (complete W-splits of small time-free invariants)"
NW = "![X]: (~p2(w,w,X) & ~p2(X,w,w) & ~p2(w,X,w))"


def parse(spec):
    name, body = spec.split("=", 1)
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip()))
    vs = []
    for a in atoms:
        for v in a:
            if v not in vs:
                vs.append(v)
    return name, atoms, vs


def body(atoms, p):
    return " & ".join(f"{p}({x},{y},{z})" for (x, y, z) in atoms)


def indep_sets(atoms, vs):
    bad = set()
    for a in atoms:
        for u, v in itertools.combinations(set(a), 2):
            bad.add(frozenset((u, v)))
    for a in atoms:                        # an atom with a repeated variable: that variable can't be w
        if len(set(a)) < 3:
            for v in set(a):
                if list(a).count(v) > 1:
                    bad.add(frozenset((v,)))
    out = []
    for k in range(1, len(vs) + 1):
        for W in itertools.combinations(vs, k):
            if frozenset((W[0],)) in bad and k == 1:
                pass
            if any(frozenset((u, v)) in bad for u, v in itertools.combinations(W, 2)):
                continue
            out.append(W)
    return out


def main():
    out = Path(sys.argv[1])
    base = Path(sys.argv[2]).read_text()
    specs = [parse(s) for s in sys.argv[3:]]
    out.mkdir(exist_ok=True)
    extra = "".join(f"fof(i_st_{n}, axiom, ![{','.join(vs)}]: ~({body(at, 'p')})).\n" for n, at, vs in specs
                    if f"fof(i_st_{n}," not in base)
    (out / "base.ax").write_text(base + extra)
    idx = ["m_nw"]
    (out / "m_nw.p").write_text(f"{TAG}: no product of the new state involves w twice\ninclude('base.ax').\n"
                                f"fof(m_nw, conjecture, {NW}).\n")
    for n, at, vs in specs:
        cases = [("now", " & " + " & ".join(f"{v} != w" for v in vs))]
        for W in indep_sets(at, vs):
            tag = ("g" + W[0]) if len(W) == 1 else ("m" + "_".join(W))
            cases.append((tag, " & " + " & ".join(f"{v} = w" for v in W) + "".join(f" & {v} != w" for v in vs if v not in W)))
        q = f"![{','.join(vs)}]"
        for tag, ex in cases:
            nm = f"m_st_{n}__{tag}"
            (out / f"{nm}.p").write_text(f"{TAG}: st_{n}, case {tag}\ninclude('base.ax').\n"
                                         f"fof({nm}, conjecture, {q}: ~({body(at, 'p2')}{ex})).\n")
            idx.append(nm)
        comb = "".join(f"fof(case_st_{n}__{tag}, axiom, {q}: ~({body(at, 'p2')}{ex})).\n" for tag, ex in cases)
        (out / f"c_st_{n}.p").write_text(f"{TAG}: st_{n} preserved, from its complete W-split\n" + comb +
                                         f"fof(lem_m_nw, axiom, {NW}).\n" +
                                         f"fof(c_st_{n}, conjecture, {q}: ~({body(at, 'p2')})).\n")
        idx.append(f"c_st_{n}")
        print(f"{n}: {len(vs)} variables, {len(cases)} cases ({sum(1 for t, _ in cases if t.startswith('m'))} merges)")
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print("g28m:", len(idx), "problems")


if __name__ == "__main__":
    main()
