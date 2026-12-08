"""Implication map among PL-true properties of starstar-loops (agent-derived, 2026-12-02 ~19:42).
For each property H: (a) starstar + H |- CIP ?  (b) starstar + CIP |- H ?  Single-operation form (see gen3.py)."""
import sys
AX = """  d(e,x) = x.
  r(x) = d(x,e).
  d(x, d(r(y), d(r(y), x))) = y.
  d(r(d(x,y)), d(r(d(x,y)), x)) = y.
  m(x,y) = d(r(y), d(r(y), x)).
  l(x) = m(r(x), r(x)).
"""
PROPS = {
    "CIP": "m(x, m(y, r(x))) = y.",
    "PA": "m(x, m(x,x)) = m(m(x,x), x).",
    "RAUT": "r(m(x,y)) = m(r(x), r(y)).",
    "LAUT": "l(m(x,y)) = m(l(x), l(y)).",
    "SQAUT": "m(m(x,y), m(x,y)) = m(m(x,x), m(y,y)).",
    "AZR": "m(m(x,y), r(x)) = m(x, m(y, r(x))).",
    "L3": "m(l(l(l(x))), x) = l(x).",
    "RA": "m(m(y,x), x) = m(y, m(x,x)).",
    "LA3": "m(x, m(x, m(x,y))) = m(m(x, m(x,x)), y).",
    "R2AUT": "r(r(m(x,y))) = m(r(r(x)), r(r(y))).",
}
def emit(name, hyp, goal, secs, order):
    with open(name + ".in", "w") as f:
        f.write(f"assign(max_seconds, {secs}).\nassign(max_megs, 2500).\nassign(order, {order}).\nclear(print_given).\n")
        f.write("formulas(assumptions).\n" + AX + ("  " + hyp + "\n" if hyp else "") + "end_of_list.\n")
        f.write("formulas(goals).\n  " + goal + "\nend_of_list.\n")
    print(name + ".in")
secs = int(sys.argv[1])
for h, txt in PROPS.items():
    if h == "CIP":
        continue
    for o in ("kbo", "lpo"):
        emit(f"I_{h}_to_CIP_{o}", txt, PROPS["CIP"], secs, o)
        emit(f"I_CIP_to_{h}_{o}", PROPS["CIP"], txt, secs, o)
