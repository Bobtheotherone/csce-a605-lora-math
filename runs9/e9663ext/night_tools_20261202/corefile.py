"""Write a premise-restricted copy of a TPTP problem: only the named axioms plus the conjecture (agent-derived tool,
2026-12-02, clock ~09:28).  Used to re-prove z3-unsat sub-cases with Vampire on z3's unsat core.
  python corefile.py SRC.p DST.p AXNAME...
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys

src, dst, names = sys.argv[1], sys.argv[2], set(sys.argv[3:])
out = []
for line in open(src):
    m = re.match(r"fof\(([A-Za-z0-9_]+),\s*([a-z_]+),", line)
    if line.startswith("%") and not out:
        out.append(line.rstrip("\n") + " [premises restricted to a z3 unsat core]\n")
        continue
    if m and (m.group(2) == "conjecture" or m.group(1) in names):
        out.append(line)
open(dst, "w").write("".join(out))
print(dst, len(out) - 1, "formulas")
