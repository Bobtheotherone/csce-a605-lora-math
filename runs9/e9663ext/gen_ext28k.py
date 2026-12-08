"""Round g28k: new time-free cores K<n> from the memory-safe closure (closure2.py) - axioms and generic positions
(2026-12-02 ~14:00; agent-derived).

Input: a spec file of cores ('K<n>: x*y=z, ...' per line, or 'K<n>[X.Y]: ...' for a PENDING core that never
occurs while X*Y is undefined; axiom ![..]: ~(body & ~(?[UV]: p(X,Y,UV))); the names are the axiom names i_st_K<n>). Each core comes
from an open pre-image (time-free form, $a -> Aa, $b -> Bb), minimised greedily, with no match on 2 x ~800 GA states
and validated on >= 4,000 streamed fresh states (closure2.py log).
Writes OUTDIR/cores.ax (axioms i_st_K<n>) and, per core, the generic position cases k_st_K<n>__g<V> (V = w, all other
variables != w) and k_st_K<n>__gnow, in the same conjecture form as g28d, for classification (classify2.py) and
reduced-base problems (gen_ext28x.py).
  python3 gen_ext28k.py CORES_SPEC OUTDIR
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

TAG = "% E9663 GA round g28k (time-free cores from the closure)"


def parse(line):
    """'K<n>: atoms' (time-free core) or 'K<n>[X.Y]: atoms' (pending core: never while X*Y is undefined)"""
    n, body = line.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
    und = [tuple(q.split(".")) for q in (m.group(2) or "").split(",") if q.strip()]
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip()))
    return m.group(1), atoms, und


def main():
    spec, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(exist_ok=True)
    ax, idx = [], []
    for line in spec.read_text().splitlines():
        if ":" not in line:
            continue
        n, atoms, und = parse(line)
        vs = list(dict.fromkeys(v for a in atoms for v in a))
        pend1 = "".join(f" & ~(?[UV]: p({x},{y},UV))" for x, y in und)
        pend2 = "".join(f" & ~(?[UV]: p2({x},{y},UV))" for x, y in und)
        ax.append(f"fof(i_st_{n}, axiom, ![{','.join(vs)}]: ~({' & '.join(f'p({x},{y},{z})' for x, y, z in atoms)}{pend1})).\n")
        for v in vs + ["now"]:
            ex = " & ".join(f"{u} != w" for u in vs) if v == "now" else \
                f"{v} = w & " + " & ".join(f"{u} != w" for u in vs if u != v)
            nm = f"k_st_{n}__g{v}"
            body = " & ".join(f"p2({x},{y},{z})" for x, y, z in atoms) + pend2
            (out / f"{nm}.p").write_text(f"{TAG}: st_{n} generic position {v}\ninclude('base.ax').\n"
                                         f"fof({nm}, conjecture, ![{','.join(vs)}]: ~({body} & {ex})).\n")
            idx.append(nm)
    (out / "cores.ax").write_text("".join(ax))
    (out / "index.txt").write_text("\n".join(idx) + "\n")
    print(f"g28k: {len(ax)} cores, {len(idx)} generic cases")


if __name__ == "__main__":
    main()
