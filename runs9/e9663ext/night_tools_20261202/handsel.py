"""Hand-selected premises: keep definitions (d_*, lt_*, s_new, s_undef), the conjecture and the named axioms only.
  python3 handsel.py FULL.p OUT.p NAME...   (exit 2 if a name is missing)"""
import re, sys
from pathlib import Path
full, outp, names = sys.argv[1], sys.argv[2], set(sys.argv[3:])
keep, have = [], set()
for line in Path(full).read_text().splitlines():
    m = re.match(r"fof\(([A-Za-z0-9_]+), (\w+),", line)
    if not m: continue
    n, role = m.groups()
    if role == "conjecture" or re.match(r"(d_|lt_|s_new$|s_undef$)", n) or n in names:
        keep.append(line); have.add(n)
miss = sorted(names - have)
Path(outp).write_text(f"% hand-selected premises from {Path(full).name}: {' '.join(sorted(names))}\n" + "\n".join(keep) + "\n")
print(Path(outp).name, len(keep), "statements; missing", miss)
sys.exit(2 if miss else 0)
