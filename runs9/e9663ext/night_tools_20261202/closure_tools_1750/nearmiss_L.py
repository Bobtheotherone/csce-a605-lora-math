"""nearmiss_L.py: which atoms of an open L-position pre-image block its occurrence? (agent-derived diagnostic,
2026-12-02 ~17:45). For each atom of the pre-image D (pending pair $a,$b undefined), test whether D minus that atom
occurs on NS GA states (limit reading, as the closure tests). Atoms whose removal makes D occur are ESSENTIAL.
  python3 nearmiss_L.py TARGETS NAME_REGEX NS SEED"""
import re, sys, time
import pre, mincore as MC
from closure2 import parse_spec
tf, rx, ns, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
t0 = time.time()
S = pre.ga_sample(10 ** 6, seed, ns)
print(f"# {len(S)} states ({time.time()-t0:.0f}s)", flush=True)
for line in open(tf):
    p = line.rstrip("\n").split("\t")
    if not re.search(rx, p[0]):
        continue
    D = list(pre.normalize(parse_spec(p[2])))
    und = [("$a", "$b")]
    MC.TIMEOUTS[0] = 0
    full = MC.occurs_lim(S, D, und, timeout_as=False)
    ess = []
    for a in D:
        rest = [b for b in D if b != a]
        MC.TIMEOUTS[0] = 0
        if MC.occurs_lim(S, rest, und, timeout_as=False):
            ess.append(a)
    show = lambda a: f"{a[0]}*{a[1]}={a[2]}"
    print(f"{p[0]} ({len(D)} atoms; full occurs: {full}): essential {len(ess)}: " + ", ".join(show(a) for a in ess)
          + f"  ({time.time()-t0:.0f}s)", flush=True)
