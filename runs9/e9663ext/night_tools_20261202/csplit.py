"""Split a time-free preservation problem by the position of the new element w (agent-derived tool, 2026-12-02,
clock ~10:24).  The conjecture must have the form  fof(NAME, conjecture, ![V1,...,Vn]: ~(BODY)).
Writes OUTDIR/NAME__w<V>.p for each variable V (BODY & V = w) and OUTDIR/NAME__now.p (BODY & every Vi != w).
Every new product of the step involves w (l2_sr_p2g), so these cases cover the conjecture:
  NAME follows from NAME__now and all NAME__w<V> (a match either avoids w, or has some variable equal to w).
  python3 csplit.py SRC.p OUTDIR
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import re
import sys
from pathlib import Path

src, out = Path(sys.argv[1]), Path(sys.argv[2])
out.mkdir(exist_ok=True)
txt = src.read_text()
m = re.search(r"fof\((\w+), conjecture, !\[([A-Za-z0-9_,]+)\]: ~\((.*)\)\)\.\n?$", txt, re.S)
assert m, "conjecture form"
name, vs, body = m.group(1), m.group(2).split(","), m.group(3)
head = txt[:m.start()]
names = []
for v in vs:
    nm = f"{name}__w{v}"
    (out / f"{nm}.p").write_text(head.replace("is ", f"case {v} = w of: is ", 1) +
                                 f"fof({nm}, conjecture, ![{','.join(vs)}]: ~({body} & {v} = w)).\n")
    names.append(nm)
nm = f"{name}__now"
(out / f"{nm}.p").write_text(head + f"fof({nm}, conjecture, ![{','.join(vs)}]: ~({body} & " +
                             " & ".join(f"{v} != w" for v in vs) + ")).\n")
names.append(nm)
(out / "index.txt").write_text("\n".join(names) + "\n")
print(len(names), "case problems:", " ".join(names))
