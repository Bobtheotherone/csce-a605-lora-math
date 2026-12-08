"""Summarise a Vampire FMB countermodel: constants, unary predicates, and the positive atoms of each relation.
  python fmbmodel.py MODEL.txt [pred ...]       (default preds: old gen p bth p2 bth2)
Human-written (rule A1): Claude, lab agent, 2026-12-01."""
import re, sys, collections
txt = open(sys.argv[1]).read()
want = sys.argv[2:] or ["old", "gen", "p", "bth", "p2", "bth2"]
name = lambda e: e.replace("'fmb_$i_", "").replace("'", "")
consts = dict((c, name(v)) for c, v in re.findall(r"tff\((\w+)_definition,axiom,\w+ = ('fmb_\$i_\d+')\)", txt))
inv = collections.defaultdict(list)
for c, v in consts.items():
    inv[v].append(c)
lab = lambda e: e + ("(" + ",".join(inv[e]) + ")" if e in inv else "")
print("domain size", len(set(re.findall(r"'fmb_\$i_(\d+)'", txt))), "| constants:", consts)
atoms = collections.defaultdict(list)
for neg, pred, args in re.findall(r"(~?)(\w+)\(((?:'fmb_\$i_\d+',?)+)\)", txt):
    if neg or pred.startswith("fmb") or pred in ("tff",):
        continue
    atoms[pred].append(tuple(name(x) for x in args.split(",")))
# unary predicates printed as e.g.  old('fmb_$i_1')  ; Vampire may print them in a block per predicate
for pr in want:
    rows = sorted(set(atoms.get(pr, [])), key=lambda t: [int(x) for x in t])
    if not rows:
        print(f"{pr}: (none true)")
    elif len(rows[0]) == 1:
        print(f"{pr}:", " ".join(lab(r[0]) for r in rows))
    elif len(rows[0]) == 3:
        print(f"{pr}:", "  ".join(f"{lab(r[0])}*{lab(r[1])}={lab(r[2])}" for r in rows))
    else:
        print(f"{pr}:", rows)
