"""Count small product patterns on GA final states (agent-derived, 2026-12-02 ~08:40).
 noFb:  Y*X = X*(X*Y)          (P = X*Y, X*P = B, Y*X = B)
 noFb2: Y*X = X*(X*Y) with Y != X
  python3 smallpat.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
ST = collections.Counter(); EX = collections.defaultdict(list)


def check(g):
    T = g.T
    for (X, Y), P in T.items():
        B = T.get((X, P))
        if B is None: continue
        ST["X*(X*Y) defined"] += 1
        if T.get((Y, X)) == B:
            ST["noFb VIOLATION"] += 1
            if len(EX["noFb"]) < 4: EX["noFb"].append((X, Y, P, B, g.how[(X, Y)], g.how[(X, P)], g.how[(Y, X)]))


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2]); t0 = time.time(); s0 = seed
    PE.DEADLINE[0] = t0 + secs
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                for _ in range(rnd.choice([1, 3])):
                    PE.drive(g, rnd, 500, ps, rc, pd); check(g); ST["states"] += 1
            except G.Conflict:
                ST["CONFLICT"] += 1
            seed += 1
    except PE.Deadline:
        pass
    print(f"seeds {s0}..{seed}:", dict(ST))
    for k, v in EX.items(): print(k, v)


if __name__ == "__main__":
    main()
