"""Split a layer-1 lemma into sub-cases by the creation-time TYPE of chosen products, to help the prover.
A product X*Y = Z (atom p(X,Y,Z)) has exactly one type: birth  bth(X,Y,Z);  L1  ~bth(X,Y,Z) & ct(X,Y);
L2  ~bth(X,Y,Z) & ct(Y,X)  (exhaustive by ct_tot and ct_ss). For lemma shapes  ![V]: ~(BODY)  and
![V]: ((BODY) => C)  the sub-case adds the type assumptions to BODY. The lemma follows from all its sub-cases.
  python3 casesplit.py ROUND_DIR LEMMA 'X1,Y1,Z1' 'X2,Y2,Z2' ...   -> ROUND_DIR/split/q_<LEMMA>__<types>.p
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import itertools
import re
import sys
from pathlib import Path

TYPES = {"B": "bth({x},{y},{z})", "L": "~bth({x},{y},{z}) & ct({x},{y})", "R": "~bth({x},{y},{z}) & ct({y},{x})"}


def add_body(formula, extra):
    m = re.match(r"^(!\[[^\]]*\]:\s*)~\((.*)\)$", formula.strip())
    if m:
        return f"{m.group(1)}~({m.group(2)} & {extra})"
    m = re.match(r"^(!\[[^\]]*\]:\s*)\(\((.*)\)\s*=>\s*(.*)\)$", formula.strip())
    if m:
        return f"{m.group(1)}(({m.group(2)} & {extra}) => {m.group(3)})"
    raise ValueError("unsupported lemma shape: " + formula)


def main():
    rd, lemma, prods = Path(sys.argv[1]), sys.argv[2], [t.split(",") for t in sys.argv[3:]]
    src = (rd / f"q_{lemma}.p").read_text()
    m = re.search(rf"^fof\({lemma}, conjecture, (.*)\)\.$", src, re.M)
    conj = m.group(1)
    head = src[:m.start()]
    out = rd / "split"; out.mkdir(exist_ok=True)
    n = 0
    for combo in itertools.product("BLR", repeat=len(prods)):
        extra = " & ".join(TYPES[t].format(x=x, y=y, z=z) for t, (x, y, z) in zip(combo, prods))
        name = f"{lemma}__{''.join(combo)}"
        (out / f"q_{name}.p").write_text(head + f"% sub-case {''.join(combo)} for products {prods}\nfof({name}, conjecture, {add_body(conj, extra)}).\n")
        n += 1
    print("wrote", n, "sub-cases to", out)


if __name__ == "__main__":
    main()
