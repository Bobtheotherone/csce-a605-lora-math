"""clean_cores.py OUT_SPEC OUT_CORES FAKES_FILE SPEC... : the clean shared-core set (agent-derived tool, 16:35).
Drops the cores listed in FAKES_FILE; replaces every other core by its limit reduction (mincore.reduce: R1, and R2 for
time-free cores); drops empty reductions; removes duplicates and cores subsumed by another kept core (a smaller
pattern that maps into a larger one makes the larger redundant; pending pairs must map onto pending pairs).
Writes OUT_SPEC ('NAME[pairs]: atoms') and OUT_CORES (closure .cores lines: K<i>, origin, size, spec, flag)."""
import re
import sys

import pre
import mincore as MC
import closure2 as C2


def parse(line):
    n, body = line.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
    und = [tuple(C2.TO_INT.get(v, v) for v in q.split(".")) for q in (m.group(2) or "").split(",") if q.strip()]
    return m.group(1), C2.parse_spec(body), und


out_spec, out_cores, fakes = sys.argv[1], sys.argv[2], set(open(sys.argv[3]).read().split())
cores = []
nf = nred = nempty = 0
for f in sys.argv[4:]:
    for line in open(f):
        if ":" not in line:
            continue
        name, atoms, und = parse(line)
        if name in fakes:
            nf += 1
            continue
        r, dropped = MC.reduce(atoms, und)
        if dropped:
            nred += 1
        if not r or not {v for p in und for v in p} <= {v for a in r for v in a}:
            nempty += 1
            continue
        r = pre.normalize(r)
        if r is None:
            continue
        cores.append((name, tuple(r), und))
cores.sort(key=lambda c: len(c[1]))


def maps_into(small, big):
    (_, a, ua), (_, b, ub) = small, big
    if ua:
        P = set(ub)
        acc = lambda e: all((e.get(x), e.get(y)) in P for x, y in ua)
    elif ub:
        acc = None
    else:
        acc = None
    if ub and not ua:
        return pre.match(pre.pat_struct(b), list(a), accept=acc) is not None
    if ua and not ub:
        return False                  # a pending core does not make a time-free core redundant
    return pre.match(pre.pat_struct(b), list(a), accept=acc) is not None


kept = []
for c in cores:
    if any(maps_into(k, c) for k in kept):
        continue
    kept.append(c)
with open(out_spec, "w") as fs, open(out_cores, "w") as fc:
    for i, (name, atoms, und) in enumerate(kept):
        pairs = ",".join(f"{C2.TO_EXT.get(x, x)}.{C2.TO_EXT.get(y, y)}" for x, y in und)
        fs.write(f"{name}{f'[{pairs}]' if und else ''}: {C2.fmt(atoms)}\n")
        fc.write(f"K{i}\t{name}\t{len(atoms)}\t{C2.fmt(atoms)}\t{C2.fmt_flag(und)}\n")
print(f"{len(cores) + nf + nempty} read: {nf} fake, {nempty} empty reduction, {nred} reduced; "
      f"{len(cores)} candidates, {len(kept)} kept after subsumption")
