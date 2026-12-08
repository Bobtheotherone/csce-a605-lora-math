"""integrate.py: collect closure cores (cl_*.cores of all processes), drop duplicates and implied cores, name them
K1..Kn (agent-derived, 2026-12-02 ~14:30).
Implication: core A (time-free) maps into core B -> ~A implies ~B, B dropped. A pending core is implied only by a
time-free core or by a pending core whose pair maps onto its pair. Smallest cores are kept first.
Writes SPEC ('K<i>: atoms' or 'K<i>[Aa.Bb]: atoms') and MAP ('K<i> source').
  python3 integrate.py [--prefix C3] SPEC MAP FILE.cores ...   (names PREFIX + K<i>)"""
import sys
import pre

PREFIX = ""
if sys.argv[1] == "--prefix":
    PREFIX = sys.argv[2]
    del sys.argv[1:3]

TO_INT = {"Aa": "$a", "Bb": "$b"}
TO_EXT = {"$a": "Aa", "$b": "Bb"}


def parse(body):
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append(tuple(TO_INT.get(v.strip(), v.strip()) for v in (x, y, z)))
    return atoms


def implies(A, ua, B, ub):
    """~A (never while the pairs ua are undefined) implies ~B (with ub): A maps into B and every pair of ua lands
    on a pair of ub"""
    if ua and not ub:
        return False
    acc = None
    if ua:
        ubs = set(ub)
        acc = lambda e: all((e.get(x), e.get(y)) in ubs for x, y in ua)
    return pre.match(pre.pat_struct(B), list(A), accept=acc) is not None


def parse_flag(flag):
    if not flag or flag == "T":
        return ()
    if flag == "P":
        return (("$a", "$b"),)
    return tuple(tuple(TO_INT.get(v, v) for v in q.split(".")) for q in flag[2:].split(",") if q)


cores = []
for f in sys.argv[3:]:
    for line in open(f):
        parts = line.rstrip("\n").split("\t")
        if len(parts) < 4:
            continue
        und = parse_flag(parts[4] if len(parts) > 4 else "T")
        c = pre.normalize(parse(parts[3]))
        if c is not None:
            cores.append((len(c), und, c, f"{f.split('/')[-1]}:{parts[0]}:{parts[1]}"))
cores.sort(key=lambda r: (r[0], len(r[1])))
kept = []
for n, und, c, src in cores:
    if any(implies(c2, u2, c, und) for _, u2, c2, _ in kept):
        continue
    kept.append((n, und, c, src))
with open(sys.argv[1], "w") as fs, open(sys.argv[2], "w") as fm:
    for i, (n, und, c, src) in enumerate(kept, 1):
        spec = ", ".join(f"{TO_EXT.get(x, x)}*{TO_EXT.get(y, y)}={TO_EXT.get(z, z)}" for x, y, z in c)
        br = ("[" + ",".join(f"{TO_EXT.get(x, x)}.{TO_EXT.get(y, y)}" for x, y in und) + "]") if und else ""
        fs.write(f"{PREFIX}K{i}{br}: {spec}\n")
        fm.write(f"{PREFIX}K{i}\t{src}\n")
print(f"{len(cores)} cores read, {len(kept)} kept ({sum(1 for r in kept if r[1])} pending)")
