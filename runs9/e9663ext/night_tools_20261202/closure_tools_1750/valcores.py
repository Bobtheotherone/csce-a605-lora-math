"""valcores.py SECONDS SEED0 SPEC OUT: validate every core of a spec file ('K<i>: ...' time-free, 'K<i>[Aa.Bb]: ...'
pending) on GA states streamed from SEED0 on (not kept); counts hits and matcher timeouts per core.
Agent-derived tool, 2026-12-02 ~14:30."""
import re, sys, time
import pre

secs, seed, spec, outp = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
cores = []
for line in open(spec):
    n, body = line.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
    und = [tuple("$a" if v == "Aa" else "$b" if v == "Bb" else v for v in q.split("."))
           for q in (m.group(2) or "").split(",") if q.strip()]
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append(tuple({"Aa": "$a", "Bb": "$b"}.get(v.strip(), v.strip()) for v in (x, y, z)))
    cores.append((m.group(1), atoms, und))
hits = {c[0]: 0 for c in cores}; tos = {c[0]: 0 for c in cores}; ex = {}
t0 = time.time(); ns = 0
while time.time() - t0 < secs:
    st = pre.ga_sample(5, seed, 10)
    seed = int(st[-1].label) + 1 if st else seed + 10
    for S in st:
        ns += 1
        for n, atoms, und in cores:
            try:
                m = pre.match(S, atoms, budget=200000, und=und)
            except TimeoutError:
                tos[n] += 1
                continue
            if m is not None:
                hits[n] += 1
                ex.setdefault(n, S.label)
with open(outp, "w") as f:
    f.write(f"# states {ns}; {time.time()-t0:.0f}s; seeds from {sys.argv[2]}\n")
    for n, _, und in cores:
        f.write(f"{n}\t{hits[n]}\t{tos[n]}\t{ex.get(n, '')}\n")
print(f"states {ns}; cores with hits: {sum(1 for v in hits.values() if v)}")
