"""Candidate ct_ainj on GA states (agent-derived, 2026-12-02 ~08:25).  For an element T (born from (A, B)) let
S_T = {B} u {X*Q : T*X = Q, X, Q, X*Q created before T}  (the Y older than T with T in Rt+(Y) right after T's step).
For Y1 != Y2 in S_T, the F-sets F_<T(Y) = {X*(X*Y) : X, X*Y, X*(X*Y) created before T} are disjoint?
Also counted: the same when the common F-value V has T*V undefined in the final state (a pending pair (T, V)).
  python3 ainjcheck.py SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
ST = collections.Counter(); EX = []


def Fset(g, Y, T):
    out = set()
    for X, P in g.right[Y].items():                  # X*Y = P
        if X < T and P < T:
            V = g.T.get((X, P))
            if V is not None and V < T:
                out.add(V)
    return out


def check(g):
    for (A, B), T in g.T.items():
        if g.how[(A, B)] != "fresh": continue
        S = {B}
        for X, Q in g.left[T].items():               # T*X = Q
            if X < T and Q < T:
                Y = g.T.get((X, Q))
                if Y is not None and Y < T:
                    S.add(Y)
        if len(S) < 2: continue
        ST["T with |S_T| >= 2"] += 1
        Ys = sorted(S); Fs = {Y: Fset(g, Y, T) for Y in Ys}
        for i in range(len(Ys)):
            for j in range(i + 1, len(Ys)):
                ST["pairs"] += 1
                com = Fs[Ys[i]] & Fs[Ys[j]]
                if com:
                    ST["AINJ VIOLATION"] += 1
                    pend = [V for V in com if (T, V) not in g.T]
                    if pend: ST["... with T*V undefined at the end"] += 1
                    if len(EX) < 4: EX.append((A, B, T, Ys[i], Ys[j], sorted(com)[:3], pend[:2]))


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
