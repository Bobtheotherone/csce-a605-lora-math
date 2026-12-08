"""bankcheck.py SPEC HARD_STATES [OUT_FAKES]: test every core of SPEC on the bank of known adversarial GA states
(states where some core had a real hit; rebuilt from their seed labels). Agent-derived tool, 2026-12-02 16:40."""
import sys, time
import pre, onestep as O
t0 = time.time()
labels = [int(l) for l in open(sys.argv[2]).read().split()]
states = [pre.ga_sample(10 ** 6, s, 1)[0] for s in labels]
assert all(int(S.label) == s for S, s in zip(states, labels)), "state labels do not match the seeds"
bad = []
for line in open(sys.argv[1]):
    if ":" not in line:
        continue
    name, atoms, und = O.parse_line(line)
    und = [tuple({"Aa": "Aa0", "Bb": "Bb0"}.get(v, v) for v in q) for q in und]
    for S in states:
        try:
            m = pre.match(S, atoms, budget=3000000, und=und)
        except TimeoutError:
            print(f"timeout {name} on {S.label}")
            continue
        if m is not None:
            bad.append(name)
            print(f"HIT {name} on state {S.label}")
            break
if len(sys.argv) > 3:
    open(sys.argv[3], "w").write("".join(f"{b}\n" for b in bad))
print(f"# {len(bad)} cores hit on {len(states)} bank states ({time.time()-t0:.0f}s)")
