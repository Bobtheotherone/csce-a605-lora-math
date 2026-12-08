"""Prover9 inputs, SINGLE-OPERATION form of starstar-loops (agent-derived, 2026-12-02 ~19:25).
Root cause of the 36 screen failures: with *, \\, /, lam, rho the search kept 85k demodulators and discarded 7-18 M
clauses at the sos limit in 300 s.  In a starstar-loop the product is x.w = r(w)\\(r(w)\\x) with r(w) = w\\e, and
lam(x) = r(x).r(x), so the theory is one operation d = left division:
  d(e,x) = x,  d(x, d(r(y), d(r(y), x))) = y  [x\\(x.y) = y],  d(r(d(x,y)), d(r(d(x,y)), x)) = y  [x.(x\\y) = y].
(Equivalence to starstar-loops: hand proof in NOTEBOOK.)  CIP <=> d(x,y) = d(r(r(x)), d(r(r(x)), y)) (checked in PL)."""
import sys
AX = """  d(e,x) = x.
  r(x) = d(x,e).
  d(x, d(r(y), d(r(y), x))) = y.
  d(r(d(x,y)), d(r(d(x,y)), x)) = y.
"""
DEF = "  m(x,y) = d(r(y), d(r(y), x)).\n"
GOALS = {
    "CIPd": ("d(x,y) = d(r(r(x)), d(r(r(x)), y)).", False),
    "CIPm": ("m(x, m(y, r(x))) = y.", True),
    "PA": ("m(x, m(x,x)) = m(m(x,x), x).", True),
    "LA": ("m(x, m(x,y)) = m(m(x,x), y).", True),
    "RAUT": ("r(m(x,y)) = m(r(x), r(y)).", True),
    "D2": ("d(x,x) = e.", False),
    "H1d": ("m(x, m(r(x), r(x))) = r(x).", True),
}
VARIANTS = {
    "auto": "",
    "w40": "assign(max_weight, 40).\nassign(sos_limit, 100000).\n",
    "w28": "assign(max_weight, 28).\nassign(sos_limit, 100000).\n",
}
secs = int(sys.argv[1]); goals = sys.argv[2].split(","); orders = sys.argv[3].split(","); variants = sys.argv[4].split(",")
for g in goals:
    txt, needm = GOALS[g]
    for o in orders:
        for v in variants:
            name = f"D_{g}_{o}_{v}"
            with open(name + ".in", "w") as f:
                f.write(f"assign(max_seconds, {secs}).\nassign(max_megs, 3000).\nassign(order, {o}).\nclear(print_given).\n"
                        + VARIANTS[v])
                f.write("formulas(assumptions).\n" + AX + (DEF if needm else "") + "end_of_list.\n")
                f.write("formulas(goals).\n  " + txt + "\nend_of_list.\n")
            print(name + ".in")
