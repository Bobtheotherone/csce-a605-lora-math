"""mincore.py: greedy minimal PENDING cores of open pre-images, memory-safe (2026-12-02 ~13:50; agent-derived tool).

Replaces grow.py's generalisation step after the 13:32 incident: grow.py kept 1,200 + 4,000 states in memory
(6.6 GB per loop). Here only the generalisation sample is in memory (NSTATES, about 1.3 MB each); validation streams
fresh states (generated, tested, dropped), as pretest2.py does.

Pattern spec: 'NAME[Aa.Bb,...]: x*y=z, ...'; the bracketed pairs must be UNDEFINED in a state for a match to count
(pending-pair invariants). Variables of the bracketed pairs are never dropped.
Greedy: atoms are tried for removal farthest-from-the-pending-pair first; an atom is removed if the rest has no
match on the sample (a matcher timeout counts as a match, so removal is conservative). Then the core is validated on
NVAL fresh states. Several greedy orders (ORDERS) give alternative cores.
  python3 mincore.py NSTATES SEED NVAL VSEED ORDERS SPEC ...
Output per target: '+ CORE name: atoms [pairs] val=hits/timeouts/states' or '- name: core occurs in validation'.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import random
import re
import sys
import time

import pre


def parse(spec):
    head, body = spec.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", head)
    name, und = m.group(1), [tuple(p.split(".")) for p in (m.group(2) or "").split(",") if p.strip()]
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip()))
    return name, atoms, und


TIMEOUTS = [0]


def occurs(states, atoms, und, budget=100000, timeout_as=True):
    """True if some state has a match. A matcher timeout counts as a match when timeout_as is True (conservative:
    used for atom removal and validation); with timeout_as=False it is skipped and counted in TIMEOUTS[0]
    (used for the verdict 'this pre-image occurs')."""
    for S in states:
        try:
            if pre.match(S, atoms, budget=budget, und=und) is not None:
                return True
        except TimeoutError:
            if timeout_as:
                return True
            TIMEOUTS[0] += 1
    return False


def reduce(atoms, und=()):
    """limit reduction (2026-12-02 ~16:10; root cause of the fake cores K12/T0K14 etc.): drop DANGLING atoms (result
    variable occurring nowhere else in the pattern nor in a pending pair; v2 16:20: for time-free patterns also atoms
    with a free right operand) until none is left. Processing a dangling
    pair next (any undefined pair may be processed) completes the pattern, so a forbidden pattern holds in the limit
    only if its reduction has no match. Returns (reduced atoms, dropped atoms)."""
    cur = list(atoms)
    dropped = []
    keep = {v for p in und for v in p}
    law = not und          # rule R2 only for time-free patterns (it uses surjectivity of y*_ in the limit)
    while True:
        cnt = {}
        for a in cur:
            for v in a:
                cnt[v] = cnt.get(v, 0) + 1
        # R1: dangling result (x*y=z, z nowhere else): processing (x,y) next defines it
        # R2 (time-free): free right operand (x*y=z, y nowhere else): the law y*((z*y)*(x*(x*y))) = x makes every
        #     left multiplication onto in the limit, so some y with x*y = z exists there
        d = [a for a in cur if (cnt[a[2]] == 1 and a[2] not in keep)
             or (law and cnt[a[1]] == 1 and a[1] not in keep)]
        if not d:
            return cur, dropped
        dropped += d
        cur = [a for a in cur if a not in d]


def lim_accept(dropped, und):
    """a match of the reduced pattern counts only if no dropped pair lands on a pending pair (processing that pair
    would define the pending pair itself)"""
    if not und or not dropped:
        return None

    def acc(e):
        P = {(e.get(p), e.get(q)) for p, q in und}
        for x, y, _ in dropped:
            ex, ey = e.get(x), e.get(y)
            if ex is not None and ey is not None and (ex, ey) in P:
                return False
        return True
    return acc


def occurs_lim(states, atoms, und, budget=100000, timeout_as=True):
    """occurs() for the LIMIT reading of a forbidden pattern: its reduction has a match (dropped pairs not on a
    pending pair). An empty reduction, or one that loses a pending variable, counts as occurring."""
    r, dropped = reduce(atoms, und)
    rv = {v for a in r for v in a}
    if not r or any(v not in rv for p in und for v in p):
        return True
    acc = lim_accept(dropped, und)
    for S in states:
        try:
            if pre.match(S, r, budget=budget, und=und, accept=acc) is not None:
                return True
        except TimeoutError:
            if timeout_as:
                return True
            TIMEOUTS[0] += 1
    return False


def dist_order(atoms, keep, rnd=None):
    d = {v: 0 for v in keep}
    frontier = list(keep)
    while frontier:
        nxt = []
        for a in atoms:
            if any(v in d for v in a):
                for v in a:
                    if v not in d:
                        d[v] = min(d[u] for u in a if u in d) + 1
                        nxt.append(v)
        frontier = nxt
    key = (lambda a: (-max(d.get(v, 99) for v in a), rnd.random())) if rnd else \
        (lambda a: (-max(d.get(v, 99) for v in a), -sum(d.get(v, 99) for v in a)))
    return sorted(atoms, key=key)


def layers(atoms, anchor):
    """atoms grouped by distance of their farthest variable from the anchor variables, farthest layer first"""
    d = {v: 0 for v in anchor}
    changed = True
    while changed:
        changed = False
        for a in atoms:
            known = [d[v] for v in a if v in d]
            if known:
                for v in a:
                    if v not in d or d[v] > min(known) + 1:
                        d[v] = min(known) + 1
                        changed = True
    by = {}
    for a in atoms:
        by.setdefault(max(d.get(v, 99) for v in a), []).append(a)
    return [by[k] for k in sorted(by, reverse=True)]


def occurs_mtf(states, atoms, und, budget=100000):
    """like occurs (timeouts count as matches) but moves the state that matched to the front of the list"""
    for i, S in enumerate(states):
        try:
            hit = pre.match(S, atoms, budget=budget, und=und) is not None
        except TimeoutError:
            hit = True
        if hit:
            if i:
                states.insert(0, states.pop(i))
            return True
    return False


def greedy(states, atoms, und, order, anchor=()):
    """bulk phase (drop whole distance layers from the anchor, farthest first, while the rest has no match), then
    single atoms in the given order"""
    keep = {v for p in und for v in p}
    cur, _ = reduce(atoms, und)                   # v5 (16:10): only dangling-free patterns are candidates
    if anchor:
        for layer in layers(atoms, set(anchor))[:-1]:
            trial, _ = reduce([b for b in cur if b not in layer], und)
            if keep <= {v for b in trial for v in b} and trial and not occurs_mtf(states, trial, und):
                cur = trial
    for a in order:
        if a not in cur:
            continue
        trial, _ = reduce([b for b in cur if b != a], und)
        if not trial or not keep <= {v for b in trial for v in b}:
            continue
        if not occurs_mtf(states, trial, und):
            cur = trial
    return cur


def minimize(states, atoms, und, order, anchor=(), sub=150, rounds=8):
    """counterexample-guided greedy (2026-12-02 ~14:55; root cause of cl2's slowness: every removal trial scanned all
    700 states): run the greedy on a working subset (first SUB states, matching states moved to the front), then
    check the result on the remaining states; a state where it occurs joins the subset and the greedy restarts.
    The result has no match (and no timeout) on ALL states, as before; None if the full pattern itself occurs on a
    state (v5: the closure's mode test now looks only at the working subset, this catches the rest)."""
    work = list(states[:sub])
    pool = list(states[sub:])
    r0, dropped0 = reduce(atoms, und)
    acc0 = lim_accept(dropped0, und)
    if not r0 or not {v for p in und for v in p} <= {v for a in r0 for v in a}:
        return None                               # v6 (16:10): the limit reading of the pattern itself is empty
    for _ in range(rounds):
        cur = greedy(work, atoms, und, order, anchor)
        bad = None
        for i, S in enumerate(pool):
            try:
                hit = pre.match(S, cur, budget=100000, und=und) is not None
            except TimeoutError:
                hit = True
            if hit:
                bad = i
                break
        if bad is None:
            return cur
        # v5: if the full pattern itself has a real match on the counterexample state, no core exists in this mode
        try:
            if pre.match(pool[bad], list(r0), budget=100000, und=und, accept=acc0) is not None:
                return None
        except TimeoutError:
            pass
        work.insert(0, pool.pop(bad))
    cur = greedy(work + pool, atoms, und, order, anchor)
    for S in work + pool:
        try:
            if pre.match(S, cur, budget=100000, und=und) is not None:
                return None
        except TimeoutError:
            return None
    return cur


def validate(cores, nval, vseed, und_of):
    hits = {i: 0 for i in range(len(cores))}
    tos = {i: 0 for i in range(len(cores))}
    ns, seed = 0, vseed
    while ns < nval:
        st = pre.ga_sample(5, seed, 10)
        seed = int(st[-1].label) + 1 if st else seed + 10
        for S in st:
            ns += 1
            for i, c in enumerate(cores):
                try:
                    if pre.match(S, c, budget=200000, und=und_of[i]) is not None:
                        hits[i] += 1
                except TimeoutError:
                    tos[i] += 1
    return hits, tos, ns


def main():
    nst, seed, nval, vseed, norders = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), \
        int(sys.argv[5])
    targets = [parse(s) for s in sys.argv[6:]]
    t0 = time.time()
    states = pre.ga_sample(10 ** 6, seed, nst)
    print(f"# sample {len(states)} states ({time.time()-t0:.0f}s)", flush=True)
    rnd = random.Random(seed)
    cores, names, und_of = [], [], []
    for name, atoms, und in targets:
        if occurs(states, atoms, und):
            print(f"! {name}: the full pattern occurs on the sample", flush=True)
            continue
        keep = {v for p in und for v in p}
        seen = set()
        for k in range(norders):
            order = dist_order(atoms, keep, rnd if k else None)
            c = minimize(states, atoms, und, order)
            key = tuple(sorted(c))
            if key in seen:
                continue
            seen.add(key)
            cores.append(c); names.append(f"{name}#{k}"); und_of.append(und)
            print(f"  {name}#{k}: {len(c)} atoms: {', '.join(f'{x}*{y}={z}' for x, y, z in c)} ({time.time()-t0:.0f}s)",
                  flush=True)
    hits, tos, ns = validate(cores, nval, vseed, und_of)
    for i, c in enumerate(cores):
        tag = "+ CORE" if hits[i] == 0 else "- FAILS"
        pairs = ",".join(f"{x}.{y}" for x, y in und_of[i])
        print(f"{tag} {names[i]}[{pairs}]: {', '.join(f'{x}*{y}={z}' for x, y, z in c)}  "
              f"val={hits[i]}/{tos[i]}/{ns}", flush=True)
    print(f"# done {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main()
