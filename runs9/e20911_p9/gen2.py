"""More Prover9 inputs (agent-derived, 2026-12-02): (M) the star-loop form, (Q) the magma-quasigroup form of E20911
with goal E33273, (C) collapse goals x = y for E9663 / E23357 (long runs), (S) saturation runs that list short
consequences of starstar (no real goal; max_weight bounded)."""
import sys
LOOP = """  e * x = x.
  x * e = x.
  x \\ (x * y) = y.
  x * (x \\ y) = y.
  (x * y) / y = x.
  (x / y) * y = x.
  lam(x) = e / x.
  rho(x) = x \\ e.
"""
STAR = "  ((z * u) * u) * rho(z) = lam(lam(u)).\n"
STARSTAR = "  (z * (z * x)) * lam(z) = x.\n"
QG = """  x \\ (x * y) = y.
  x * (x \\ y) = y.
  (x * y) / y = x.
  (x / y) * y = x.
  x * x = e.
  x * e = x.
  e * x = s(x).
  s(t(x)) = x.
  t(s(x)) = x.
  ((z * x) * x) * z = t(x).
"""
def emit(name, opts, assumptions, goal):
    with open(name + ".in", "w") as f:
        f.write(opts + "formulas(assumptions).\n" + assumptions + "end_of_list.\n")
        if goal:
            f.write("formulas(goals).\n  " + goal + "\nend_of_list.\n")
    print(name + ".in")
def opts(secs, order, megs=3000, extra=""):
    return f"assign(max_seconds, {secs}).\nassign(max_megs, {megs}).\nassign(order, {order}).\nclear(print_given).\n{extra}"
mode, secs = sys.argv[1], int(sys.argv[2])
if mode == "M":
    for g, txt in (("RA", "(x * u) * u = x * (u * u)."), ("CIP", "(z * x) * rho(z) = x."), ("PA", "u * (u * u) = (u * u) * u.")):
        for o in ("lpo", "kbo"):
            emit(f"M_{g}_{o}", opts(secs, o), LOOP + STAR, txt)
elif mode == "Q":
    for o in ("lpo", "kbo"):
        emit(f"Q_E33273_{o}", opts(secs, o), QG, "(y * t(x)) * y = x.")
elif mode == "C":
    for law, nm in (("x = y * ((z * y) * (x * (x * y))).", "E9663"), ("x = ((y * x) * y) * (x * (y * z)).", "E23357")):
        for o in ("lpo", "kbo"):
            emit(f"C_{nm}_{o}", opts(secs, o), "  " + law + "\n", "x = y.")
elif mode == "S":
    w = int(sys.argv[3])
    emit(f"S_starstar_w{w}", opts(secs, "kbo", 3000, f"assign(max_weight, {w}).\nset(print_kept).\n"), LOOP + STARSTAR,
         "a * b = b * a & a = b.")
