"""Merge propositional TPTP cnf files into ONE file that is satisfiable iff at least one input is:
atoms of file i are prefixed m<i>_, every clause gets the guard ~sel<i>, plus the clause sel0 | sel1 | ...
usage: merge_or.py out.p in1.p in2.p ..."""
import sys, re
out = [f"% OR-merge of {sys.argv[2:]}: Unsatisfiable iff every listed file is unsatisfiable"]
for i, fn in enumerate(sys.argv[2:]):
    for line in open(fn):
        if not line.startswith("cnf("): continue
        head, body = line.rstrip("\n").split(", axiom, ", 1)
        assert body.startswith("(") and body.endswith(")).")
        lits = re.sub(r"([a-z][A-Za-z0-9_]*)", f"m{i}_" + r"\1", body[1:-3])
        out.append(f"cnf(m{i}_{head[4:]}, axiom, (~sel{i} | {lits})).")
out.append("cnf(selector, axiom, (" + " | ".join(f"sel{i}" for i in range(len(sys.argv) - 2)) + ")).")
open(sys.argv[1], "w").write("\n".join(out) + "\n")
