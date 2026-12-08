"""runs9/tifree/ti9663_fuzz.py (2026-12-03 14:2x): HOSTILE-SCHEDULE fuzzer for the E9663 TI greedy closures.
A schedule = K hostile operations (fresh definitions at structured or random short points, and driven instances),
then R random driven instances.  Any conflict = the closure missed a consequence of the law (for the eager closure:
the partial state is not extendable, so a fresh value was given to a point that is secretly forced).
Each conflict is saved with its operation list (replayable, minimisable).
  python ti9663_fuzz.py lazy|eager SEED NSCHED K R OUT.jsonl"""
import json, random, sys, time
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_eager as TE


def make(kind):
    return T.TI9663() if kind == "lazy" else TE.Eager()


def rword(rng, M, L):
    n = M.ngen
    if n == 0:
        return ()
    w = ()
    for _ in range(rng.randint(0, L)):
        g = rng.randint(1, n) * rng.choice((1, -1))
        w = mul(w, (g,))
    return w


def known(M):
    return list(M.F) + list(M.F.values()) + list(d for d in M.Col if isinstance(d, tuple) and
                                                    (not d or isinstance(d[0], int))) + list(M.M) + [()]


def hostile_op(rng, M):
    r = rng.random()
    K = known(M)
    if r < 0.30:
        return ("val", rword(rng, M, 3))
    if r < 0.55 and M.F:
        q = rng.choice(list(M.F))
        u = rng.choice([inv(rng.choice(K)), rng.choice(K), rword(rng, M, 2), mul(inv(rng.choice(K)), rng.choice(K))])
        return ("val", mul(u, M.F[q]))
    if r < 0.75:
        a, b = rng.choice(K), rng.choice(K)
        return ("val", mul(rng.choice((a, inv(a))), rng.choice((b, inv(b)))))
    return ("drive", rng.choice(K), rng.choice(K))


def apply(M, op):
    if op[0] == "val":
        M.val(op[1])
    else:
        drive(M, op[1], op[2])


def replay(kind, ops):
    M = make(kind)
    for op in ops:
        apply(M, op)
        if M.conflicts:
            return M, True
    return M, False


def run_one(kind, rng, K, R):
    M = make(kind)
    ops = []
    for _ in range(K):
        op = hostile_op(rng, M)
        ops.append(op)
        apply(M, op)
        if M.conflicts:
            return M, ops
    for _ in range(R):
        K2 = known(M)
        op = ("drive", rng.choice(K2), rng.choice(K2))
        ops.append(op)
        apply(M, op)
        if M.conflicts or len(M.F) > 20000:
            return M, ops
    return M, ops


def ddmin(kind, ops):
    """greedy one-at-a-time removal (keeps a conflict); fine for short lists"""
    cur = list(ops)
    changed = True
    while changed:
        changed = False
        for i in range(len(cur)):
            trial = cur[:i] + cur[i + 1:]
            if replay(kind, trial)[1]:
                cur = trial
                changed = True
                break
    return cur


def main():
    kind, seed, nsched, K, R, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), \
        int(sys.argv[5]), sys.argv[6]
    rng = random.Random(seed)
    t0 = time.time()
    nconf = 0
    sizes = []
    with open(out, "a") as f:
        for s in range(nsched):
            M, ops = run_one(kind, rng, K, R)
            sizes.append(len(M.F))
            if M.conflicts:
                nconf += 1
                mops = ddmin(kind, ops) if len(ops) <= 400 else ops
                M2, ok = replay(kind, mops)
                rec = {"kind": kind, "seed": seed, "sched": s, "nops": len(ops), "min_ops": mops if ok else None,
                       "conflict": M2.conflicts[0] if ok else M.conflicts[0], "points": len(M.F)}
                f.write(json.dumps(rec, default=list) + "\n")
                f.flush()
    sizes.sort()
    print(json.dumps({"kind": kind, "seed": seed, "schedules": nsched, "K": K, "R": R, "conflicts": nconf,
                      "median_points": sizes[len(sizes) // 2] if sizes else 0, "max_points": max(sizes or [0]),
                      "secs": round(time.time() - t0, 1)}), flush=True)


if __name__ == "__main__":
    main()
