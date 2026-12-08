"""genericize.py SRCDIR RESULTS OUTDIR: for every open position case h_<X>__f<V> (V != now), the generic sub-case
g_<X>__f<V>: V = w and every other universal variable != w (agent-derived, 2026-12-02 ~12:00)."""
import os, re, sys
src, res, out = sys.argv[1:4]
os.makedirs(out, exist_ok=True)
openp = [l.split()[0] for l in open(res) if "SZS status" in l and "Theorem" not in l and l.startswith("h_") and not l.split()[0].endswith("__fnow")]
idx = []
for p in openp:
    v = p.rsplit("__f", 1)[1]
    lines = open(os.path.join(src, p + ".p")).read().splitlines()
    k = [i for i, l in enumerate(lines) if l.startswith(f"fof({p}, conjecture,")]
    assert len(k) == 1, p
    c = lines[k[0]]
    m = re.search(r"!\[([A-Za-z0-9_,]+)\]:", c)
    vs = m.group(1).split(",")
    tail = f" & {v} = w))."
    assert c.endswith(tail), (p, c[-60:])
    others = " & ".join(f"{u} != w" for u in vs if u != v)
    g = "g_" + p[2:]
    c2 = c[: -len(tail)] + f" & {v} = w & {others}))."
    c2 = c2.replace(f"fof({p}, conjecture,", f"fof({g}, conjecture,", 1)
    lines[k[0]] = c2
    open(os.path.join(out, g + ".p"), "w").write("\n".join(lines) + "\n")
    idx.append(g)
open(os.path.join(out, "index.txt"), "a").write("\n".join(idx) + "\n")
print(len(idx), "generic cases from", src)
