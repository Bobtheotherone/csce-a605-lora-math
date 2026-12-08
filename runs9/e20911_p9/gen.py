"""Prover9 inputs for E20911 via the starstar-loop P: does starstar imply CIP / LA / weaker lemmas?
(agent-derived, 2026-12-02).  P: loop, (z*(z*x))*lam(z) = x.  Every helper H is hand-derived (NOTEBOOK) and is also
re-proved by Prover9 as a positive control before it is used."""
import sys
BASE = """  e * x = x.
  x * e = x.
  x \\ (x * y) = y.
  x * (x \\ y) = y.
  (x * y) / y = x.
  (x / y) * y = x.
  lam(x) = e / x.
  rho(x) = x \\ e.
  (z * (z * x)) * lam(z) = x.
"""
HELP = """  z * lam(z) = rho(z).
  z * z = lam(lam(z)).
  rho(z) * z = rho(rho(z)).
  z \\ x = (z * x) * lam(z).
  x / lam(z) = z * (z * x).
  (z * x) * lam(z) = z * (x * lam(z)).
  lam(rho(x)) = x.
  rho(lam(x)) = x.
"""
GOALS = {
    "H1": "z * lam(z) = rho(z).",
    "H2": "z * z = lam(lam(z)).",
    "H4": "z \\ x = (z * x) * lam(z).",
    "H6": "(z * x) * lam(z) = z * (x * lam(z)).",
    "PA": "z * (z * z) = (z * z) * z.",
    "L3": "lam(lam(lam(z))) * z = lam(z).",
    "LA": "z * (z * x) = (z * z) * x.",
    "CIP": "(z * x) * rho(z) = x.",
    "CIPL": "lam(z) * (x * z) = x.",
    "RHOAUT": "rho(x * y) = rho(x) * rho(y).",
    "SQAUT": "(x * y) * (x * y) = (x * x) * (y * y).",
    "AZR": "(z * x) * rho(z) = z * (x * rho(z)).",
    "LA3": "z * (z * (z * x)) = (z * (z * z)) * x.",
}
def write(goal, helpers, order, secs, megs=3000, extra=""):
    name = f"{goal}_{'h' if helpers else 'b'}_{order}"
    with open(name + ".in", "w") as f:
        f.write(f"assign(max_seconds, {secs}).\nassign(max_megs, {megs}).\nassign(order, {order}).\nclear(print_given).\n{extra}")
        f.write("formulas(assumptions).\n" + BASE + (HELP if helpers else "") + "end_of_list.\n")
        f.write("formulas(goals).\n  " + GOALS[goal] + "\nend_of_list.\n")
    return name
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "control":
        for g in ("H1", "H2", "H4", "H6"):
            print(write(g, False, "lpo", 120, 1500))
    elif mode == "main":
        secs = int(sys.argv[2])
        for g in sys.argv[3].split(","):
            for h in (False, True):
                for o in sys.argv[4].split(","):
                    print(write(g, h, o, secs))
