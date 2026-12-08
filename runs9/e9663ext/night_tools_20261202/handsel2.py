"""handsel.py + extra layer-1 axioms by name from TSV files (analogs / candidate lemmas), inserted before the conjecture.
  python3 handsel2.py FULL.p OUT.p TSVS(comma-separated) NAME...   names l1_<k> found in a TSV are appended."""
import re, sys
from pathlib import Path
full, outp, tsvs, names = sys.argv[1], sys.argv[2], sys.argv[3].split(","), set(sys.argv[4:])
extra = {}
for t in tsvs:
    for l in Path(t).read_text().splitlines():
        if l.strip(): k, v = l.split("\t", 1); extra[k] = v
keep, conj, have = [], [], set()
for line in Path(full).read_text().splitlines():
    m = re.match(r"fof\(([A-Za-z0-9_]+), (\w+),", line)
    if not m: continue
    n, role = m.groups()
    if role == "conjecture": conj.append(line); continue
    if re.match(r"(d_|lt_|s_new$|s_undef$)", n) or n in names: keep.append(line); have.add(n)
for n in sorted(names - have):
    k = n[3:] if n.startswith(("l1_", "l2_")) else n
    if k in extra: keep.append(f"fof({n[:3] if n.startswith(('l1_', 'l2_')) else 'l1_'}{k}, axiom, {extra[k]})."); have.add(n)
miss = sorted(names - have)
Path(outp).write_text(f"% hand-selected premises from {Path(full).name} (+ candidate lemmas): {' '.join(sorted(names))}\n" + "\n".join(keep + conj) + "\n")
print(Path(outp).name, len(keep) + len(conj), "statements; missing", miss)
sys.exit(2 if miss else 0)
