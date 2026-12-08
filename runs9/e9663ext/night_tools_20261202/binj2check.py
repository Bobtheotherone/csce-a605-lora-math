"""Candidate ct_binj2 on GA states (agent-derived, 2026-12-02 ~08:25): for a birth A*B = T and Y1 != Y2 created before
T with A*Y1 = A*Y2 = B, Rt+(Y1) and Rt+(Y2) as they stood at T's step (all witnesses created before T) are disjoint.
Rt+(Y) = {R*Y} u {C : X*(C*X) = Y}.   Also: the same with the additional condition C*... none.
  python3 binj2check.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
ST = collections.Counter(); EX = []


def rtT(g, Y, T):
    out = {C for R, C in g.right[Y].items() if R < T and C < T}
    for C, row in g.left.items():                       # C*X = Q, X*Q = Y
        if C >= T: continue
        for X, Q in row.items():
            if X < T and Q < T and g.T.get((X, Q)) == Y:
                out.add(C)
    return out


def check(g):
    pre = collections.defaultdict(list)
    for (A, Y), B in g.T.items():
        pre[(A, B)].append(Y)
    for (A, B), T in g.T.items():
        if g.how[(A, B)] != "fresh": continue
        ys = sorted(Y for Y in pre.get((A, B), ()) if Y < T)
        if len(ys) < 2: continue
        ST["births with >=2 older preimages"] += 1
        rts = {Y: rtT(g, Y, T) for Y in ys}
        for i in range(len(ys)):
            for j in range(i + 1, len(ys)):
                ST["pairs"] += 1
                com = (rts[ys[i]] & rts[ys[j]]) - {B}
                if com:
                    ST["BINJ2 VIOLATION"] += 1
                    if len(EX) < 4: EX.append((A, B, T, ys[i], ys[j], sorted(com)[:3]))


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
    print(f"seeds {s0}..{seed}:", dict(ST)); print("examples", EX)


if __name__ == "__main__":
    main()
