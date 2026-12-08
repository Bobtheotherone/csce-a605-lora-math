"""p9.tipa (2026-12-03 03:4x): FINITE translation-invariant magmas with PIECEWISE-AFFINE f on Z/N (GPU brute force).

    x*y = x + f(y - x)  (mod N),   f(t) = m_r t + d_r  (mod N)  for t == r (mod K),  K | N,   2K parameters in Z/N.

Targets: the laws whose FINITE side is open (one of each mirror pair; the family is closed under the mirror
g(t) = t + f(-t), which is again piecewise affine mod K): E20911, E23337, E17260, E23357, E13102.
p9.tisat (P114, 2026-12-01) searched ALL f on cyclic groups up to order ~32; this family reaches N in the hundreds.
Any model is NONTRIVIAL (N >= 2 elements; left/right projections fail every target law) and would settle that law's
finite side: CANDIDATE -> independent full-table check -> tools.tt_check -> Lean.
Translation invariance: the law holds for all (x, y, z) iff it holds with x = 0.  Survivors of random points are
checked on all N^2 pairs (y, z) with x = 0 on the GPU, then on the full table, all N^3 triples, on the CPU.
Controls: CTRL1 x = y*(y*x) (models exist: f(t) = -t etc.) and E9663 (finite models trivial: must stay empty).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time

import torch

TEXT = {"E20911": "x = (y*y)*(((z*x)*x)*z)", "E23337": "x = ((y*x)*x)*(z*(x*z))",
        "E17260": "x = (y*x)*(z*(x*(z*z)))", "E23357": "x = ((y*x)*y)*(x*(y*z))",
        "E13102": "x = y*((z*(x*(x*z)))*y)", "E9663": "x = y*((z*y)*(x*(x*y)))", "CTRL1": "x = y*(y*x)"}


# Laws for which this family is EMPTY by a necessary condition (03:5x, root cause of futile queue items): in every TI
# magma squaring is x*x = x + f(0), a bijection.
FUTILE = {"E17260": "finite nontrivial E17260 models have NON-injective squaring (W1 corollary from the machine-checked "
                    "lemmas SQ/c9 and c7); TI squaring x -> x + f(0) is injective",
          "E20911": "finite E20911 models are quasigroups x*y = y\\x of a ★★-loop (Prover9-checked reduction), so y*y is "
                    "CONSTANT ((y*y)*T = x with R_T injective); TI squaring x -> x + f(0) is a bijection"}


def tree(law):
    from p9.gpu_rcwa import parse_law
    return parse_law(TEXT[law])


def ev(t, env, M, D, K, N):
    if isinstance(t, str):
        return env[t]
    a = ev(t[0], env, M, D, K, N)
    b = ev(t[1], env, M, D, K, N)
    u = torch.remainder(b - a, N)
    r = torch.remainder(u, K)
    fu = torch.remainder(torch.gather(M, 1, r) * u + torch.gather(D, 1, r), N)
    return torch.remainder(a + fu, N)


def decode(idx, K, N, dev):
    M = torch.empty((idx.shape[0], K), dtype=torch.int64, device=dev)
    D = torch.empty_like(M)
    t = idx.clone()
    for r in range(K):
        M[:, r] = torch.remainder(t, N)
        t = torch.div(t, N, rounding_mode="floor")
    for r in range(K):
        D[:, r] = torch.remainder(t, N)
        t = torch.div(t, N, rounding_mode="floor")
    return M, D


def holds(law, M, D, K, N, y, z, dev):
    lhs, rhs = tree(law)
    x = torch.zeros_like(y)
    env = {"x": x, "y": y, "z": z}
    return ev(lhs, env, M, D, K, N) == ev(rhs, env, M, D, K, N)


def full_table_check(law, m, d, K, N):
    """independent CPU check: build the table, evaluate the law on ALL N^3 triples (no translation argument)."""
    f = [(m[t % K] * t + d[t % K]) % N for t in range(N)]
    T = [[(x + f[(y - x) % N]) % N for y in range(N)] for x in range(N)]
    lhs, rhs = tree(law)
    def e(t, env):
        if isinstance(t, str):
            return env[t]
        return T[e(t[0], env)][e(t[1], env)]
    for x in range(N):
        for y in range(N):
            for z in range(N):
                env = {"x": x, "y": y, "z": z}
                if e(lhs, env) != e(rhs, env):
                    return False
    return True


def search(law, K, N, batch=1 << 22, seed=1, out=None, max_full=50):
    dev = "cuda"
    g = torch.Generator(device=dev)
    g.manual_seed(seed + 1000 * N + K)
    total = N ** (2 * K)
    Y = torch.randint(0, N, (64,), generator=g, device=dev)
    Z = torch.randint(0, N, (64,), generator=g, device=dev)
    yy, zz = torch.meshgrid(torch.arange(N, device=dev), torch.arange(N, device=dev), indexing="ij")
    yy, zz = yy.reshape(1, -1), zz.reshape(1, -1)
    t0 = time.time()
    surv, models = 0, []
    for s in range(0, total, batch):
        idx = torch.arange(s, min(total, s + batch), device=dev, dtype=torch.int64)
        M, D = decode(idx, K, N, dev)
        keep = torch.ones(idx.shape[0], dtype=torch.bool, device=dev)
        for lo, hi in ((0, 4), (4, 16), (16, 64)):
            ii = torch.nonzero(keep).squeeze(1)
            if ii.numel() == 0:
                break
            ok = holds(law, M[ii], D[ii], K, N, Y[lo:hi].unsqueeze(0).expand(ii.numel(), -1),
                       Z[lo:hi].unsqueeze(0).expand(ii.numel(), -1), dev).all(dim=1)
            keep[ii[~ok]] = False
        ii = torch.nonzero(keep).squeeze(1)
        surv += int(ii.numel())
        for j in ii.tolist()[:max_full]:
            if len(models) >= max_full:
                break
            if bool(holds(law, M[j:j + 1], D[j:j + 1], K, N, yy, zz, dev).all()):
                models.append({"m": M[j].tolist(), "d": D[j].tolist()})
    checked = [dict(mo, full_table=full_table_check(law, mo["m"], mo["d"], K, N)) for mo in models[:5]]
    rec = {"law": law, "K": K, "N": N, "space": total, "survivors_64": surv, "models_allpairs": len(models),
           "checked": checked, "secs": round(time.time() - t0, 1)}
    if out:
        with open(out, "a") as fo:
            fo.write(json.dumps(rec) + "\n")
    return rec


if __name__ == "__main__":
    if sys.argv[1] == "control":
        for law, K, N in (("CTRL1", 1, 13), ("CTRL1", 2, 12), ("E9663", 2, 12), ("E9663", 1, 40)):
            r = search(law, K, N)
            print(json.dumps({k: r[k] for k in ("law", "K", "N", "space", "survivors_64", "models_allpairs", "secs")}),
                  r["checked"][:2], flush=True)
        sys.exit()
    # sweep: LAW K NMIN NMAX OUT
    law, K, n0, n1, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    if law in FUTILE:
        print("REFUSED", law, "- the family is empty by a necessary condition:", FUTILE[law], flush=True)
        sys.exit(3)
    for N in range(n0, n1 + 1):
        if N % K:
            continue
        r = search(law, K, N, out=out)
        if r["models_allpairs"] or N % 20 == 0:
            print(json.dumps({k: r[k] for k in ("law", "K", "N", "space", "survivors_64", "models_allpairs", "secs")}),
                  r["checked"][:2], flush=True)
    print("done", law, K, n0, n1, flush=True)
