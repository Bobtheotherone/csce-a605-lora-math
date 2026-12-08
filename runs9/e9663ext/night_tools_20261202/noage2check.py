"""Direct check of the invariant ct_noage2 on GA states: no X*S = P, X*P = F with S, P, F all created before X
(element ids are creation order).  Checked on the final state of every seed, and at every 500th fresh step.
  python3 noage2check.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
ST = collections.Counter(); EX = []


def check(T):
    for (x, s), p in T.items():
        if s >= x or p >= x: continue
        f = T.get((x, p))
        if f is not None and f < x:
            ST["VIOLATION"] += 1
            if len(EX) < 3: EX.append((x, s, p, f))
        ST["pairs checked"] += 1


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); t0 = time.time(); s0 = seed
    PE.DEADLINE[0] = t0 + secs
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                for _ in range(rnd.choice([1, 3, 6, 12])):
                    PE.drive(g, rnd, 500, ps, rc, pd); check(g.T); ST["states"] += 1
            except G.Conflict:
                ST["CONFLICT"] += 1
            seed += 1
    except PE.Deadline:
        pass
    print(f"seeds {s0}..{seed}:", dict(ST), "examples", EX)


if __name__ == "__main__":
    main()
