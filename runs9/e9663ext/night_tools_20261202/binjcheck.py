"""Checks on GA states (agent-derived, 2026-12-02 ~08:15):
 (1) definition time: every product x*y = v is defined during the step that created max(x, y, v) (so "all three older
     than T" = "the product existed at T's step", the reading of the pT axioms);
 (2) candidate ct_binj: for a birth A*B = T, at most one Y created before T has A*Y = B;
 histogram of #{Y < T : A*Y = B} over births, and of #{Y : A*Y = B} over all defined pairs (A, B).
  python3 binjcheck.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
ST = collections.Counter(); EX = collections.defaultdict(list); HB = collections.Counter(); HA = collections.Counter()


def check(g):
    T, how, when = g.T, g.how, g.when
    bc = {}
    for (a, b), v in T.items():
        if how[(a, b)] == "fresh": bc[v] = when[(a, b)]
    for v in range(g.n):
        bc.setdefault(v, 0)
    for (x, y), v in T.items():
        m = max(x, y, v); t = when[(x, y)]
        ok = bc[m] <= t and (m + 1 >= g.n or t < bc.get(m + 1, 10**18))
        ST["deftime ok" if ok else "DEFTIME VIOLATION"] += 1
        if not ok and len(EX["deftime"]) < 3: EX["deftime"].append((x, y, v, how[(x, y)], t, bc[m]))
    pre = collections.defaultdict(list)             # (A, B) -> [Y : A*Y = B]
    for (A, Y), B in T.items():
        pre[(A, B)].append(Y)
    for (A, B), v in T.items():
        if how[(A, B)] != "fresh": continue
        ys = [Y for Y in pre.get((A, B), ()) if Y < v]
        HB[len(ys)] += 1
        if len(ys) >= 2:
            ST["BINJ VIOLATION"] += 1
            if len(EX["binj"]) < 5: EX["binj"].append((A, B, v, ys, [how[(A, Y)] for Y in ys]))
    for k, ys in pre.items():
        HA[min(len(ys), 5)] += 1


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); t0 = time.time(); s0 = seed
    PE.DEADLINE[0] = t0 + secs
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                for _ in range(rnd.choice([1, 3, 6])):
                    PE.drive(g, rnd, 500, ps, rc, pd); check(g); ST["states"] += 1
            except G.Conflict:
                ST["CONFLICT"] += 1
            seed += 1
    except PE.Deadline:
        pass
    print(f"seeds {s0}..{seed}:", dict(ST)); print("births: #{Y<T: A*Y=B}", dict(HB)); print("all pairs: #{Y: A*Y=B}", dict(HA))
    for k, v in EX.items(): print(k, v)


if __name__ == "__main__":
    main()
