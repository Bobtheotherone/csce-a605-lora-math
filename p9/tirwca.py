"""p9.tirwca (2026-12-03 03:3x): TRANSLATION-INVARIANT residue-class-wise affine magmas on Z for the infinite sides.

x*y = x + f(y - x),  f(Kq + r) = a_r q + c_r  (0 <= r < K).  (x+t)*(y+t) = x*y + t, so every law reduces to a
functional equation in two difference variables (one variable set to 0, hand derivation 03:3x):
  E9663  x = y*((z*y)*(x*(x*y))):   y=0: A = z + f(-z), B = x + f(f(-x)), C = A + f(B - A);  x = f(C)
  E36487 x = (((y*x)*x)*(y*z))*y:   y=0: P = f(x) + f(x - f(x)), Q = f(z), R = P + f(Q - P);   x = R + f(-R)
  E23357 x = ((y*x)*y)*(x*(y*z)):   y=0: u = f(x) + f(-f(x)), v = x + f(f(z) - x);            x = u + f(v - u)
  E23653 x = ((y*z)*x)*(z*(x*z)):   z=0: U = y + f(-y), V = U + f(x - U), W = f(x + f(-x));    x = V + f(W - V)
Necessary condition (hand, 03:3x): f must not have all slopes a_r/K integral (then x == x' mod KN is a congruence,
giving a finite model, and finite models of these laws are trivial).  This is NOT used to prune (the law check rejects).
PROOF of a hit: on each class (x, z) == (x0, z0) mod M with M = K^(D+1) (D = f-nesting depth) every f-argument stays
in one residue class mod K, so both sides are affine in the class coordinates; agreement on a 3x3 grid of each class
proves the identity on Z.  A proved hit is a nontrivial (infinite) model: CANDIDATE -> tools.tt_check -> Lean.
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time

import torch

LAWS = {"E9663": 4, "E36487": 4, "E23357": 3, "E23653": 3, "CTRL1": 2}   # f-nesting depth D (E36487: f(-R), R at depth 3 -> 4; fixed 03:3x)
TEXT = {"E9663": "x = y*((z*y)*(x*(x*y)))", "E36487": "x = (((y*x)*x)*(y*z))*y",
        "E23357": "x = ((y*x)*y)*(x*(y*z))", "E23653": "x = ((y*z)*x)*(z*(x*z))", "CTRL1": "x = y*(y*x)"}


def fval(A, Cc, t, K):
    """A, Cc: (N, K) int64; t: (N, P) int64 -> f(t) (N, P)."""
    r = torch.remainder(t, K)
    q = torch.div(t - r, K, rounding_mode="floor")
    return torch.gather(A, 1, r) * q + torch.gather(Cc, 1, r)


def law_ok(law, A, Cc, x, z, K):
    f = lambda t: fval(A, Cc, t, K)
    if law == "E9663":
        Aa = z + f(-z)
        B = x + f(f(-x))
        C = Aa + f(B - Aa)
        return f(C) == x
    if law == "E36487":
        P = f(x) + f(x - f(x))
        Q = f(z)
        R = P + f(Q - P)
        return (R + f(-R)) == x
    if law == "E23357":
        fx = f(x)
        u = fx + f(-fx)
        v = x + f(f(z) - x)
        return (u + f(v - u)) == x
    if law == "CTRL1":                                              # CONTROL x = y*(y*x), y=0: x = f(f(x))
        return f(f(x)) == x + 0 * z
    if law == "E23653":
        y = z
        U = y + f(-y)
        V = U + f(x - U)
        W = f(x + f(-x))
        return (V + f(W - V)) == x
    raise ValueError(law)


def slope_values(K, R, gcd_rule):
    """allowed numerators a in [-R, R]; with gcd_rule only gcd(a, K) > 1 (lemma 03:4x, see NOTEBOOK)."""
    import math
    return [a for a in range(-R, R + 1) if not gcd_rule or math.gcd(a, K) > 1]


def decode(idx, K, R, C, dev, avals=None):
    """idx (N,) -> A (N,K), Cc (N,K): digits base len(avals) (index into avals) then base (2C+1)."""
    if avals is None:
        avals = list(range(-R, R + 1))
    nA, nC = len(avals), 2 * C + 1
    AV = torch.tensor(avals, dtype=torch.int64, device=dev)
    A = torch.empty((idx.shape[0], K), dtype=torch.int64, device=dev)
    Cc = torch.empty_like(A)
    t = idx.clone()
    for r in range(K):
        A[:, r] = AV[torch.remainder(t, nA)]
        t = torch.div(t, nA, rounding_mode="floor")
    for r in range(K):
        Cc[:, r] = torch.remainder(t, nC) - C
        t = torch.div(t, nC, rounding_mode="floor")
    return A, Cc


def prove(law, A, Cc, K, dev, extra=1):
    """exact check on all classes mod M = K^(D+extra) with a 3x3 grid per class; A, Cc: (1, K)."""
    D = LAWS[law]
    M = K ** (D + extra)
    xs = torch.arange(M, device=dev, dtype=torch.int64)
    bad = 0
    for z0 in range(M):
        for i in (-1, 0, 1):
            for j in (-1, 0, 1):
                x = (xs + i * M).unsqueeze(0)
                z = torch.full_like(x, z0 + j * M)
                ok = law_ok(law, A, Cc, x, z, K)
                bad += int((~ok).sum().item())
        if bad:
            return False, M
    return True, M


def search(law, K, R, C, out=None, batch=1 << 22, seed=3, log=print, gcd_rule=False):
    dev = "cuda"
    g = torch.Generator(device=dev)
    g.manual_seed(seed)
    avals = slope_values(K, R, gcd_rule)
    total = len(avals) ** K * (2 * C + 1) ** K
    # fixed random test points, wide range, first 4 decide almost everything
    X = torch.randint(-3000, 3000, (64,), generator=g, device=dev, dtype=torch.int64)
    Z = torch.randint(-3000, 3000, (64,), generator=g, device=dev, dtype=torch.int64)
    t0 = time.time()
    surv_all = []
    for s in range(0, total, batch):
        idx = torch.arange(s, min(total, s + batch), device=dev, dtype=torch.int64)
        A, Cc = decode(idx, K, R, C, dev, avals)
        keep = torch.ones(idx.shape[0], dtype=torch.bool, device=dev)
        for lo, hi in ((0, 4), (4, 16), (16, 64)):
            ii = torch.nonzero(keep).squeeze(1)
            if ii.numel() == 0:
                break
            x = X[lo:hi].unsqueeze(0).expand(ii.numel(), -1)
            z = Z[lo:hi].unsqueeze(0).expand(ii.numel(), -1)
            ok = law_ok(law, A[ii], Cc[ii], x, z, K).all(dim=1)
            keep[ii[~ok]] = False
        ii = torch.nonzero(keep).squeeze(1)
        if ii.numel():
            surv_all.extend(idx[ii].tolist()[:1000])
    secs = time.time() - t0
    proved = []
    for i in surv_all[:200]:
        A, Cc = decode(torch.tensor([i], device=dev), K, R, C, dev, avals)
        ok, M = prove(law, A, Cc, K, dev)
        if ok:
            proved.append({"a": A[0].tolist(), "c": Cc[0].tolist(), "M": M})
    rec = {"law": law, "K": K, "R": R, "C": C, "gcd_rule": gcd_rule, "space": total, "survivors_64pts": len(surv_all),
           "proved": proved[:20], "n_proved": len(proved), "secs": round(secs, 1), "complete": True}
    if out:
        with open(out, "a") as fo:
            fo.write(json.dumps(rec) + "\n")
    return rec


def direct_ok(law, A, Cc, x, y, z, K):
    """the ORIGINAL law evaluated in the magma x*y = x + f(y - x) with all three variables free (no reduction)."""
    from p9.gpu_rcwa import parse_law
    lhs, rhs = parse_law(TEXT[law])
    env = {"x": x, "y": y, "z": z}
    def ev(t):
        if isinstance(t, str):
            return env[t]
        a, b = ev(t[0]), ev(t[1])
        return a + fval(A, Cc, b - a, K)
    return ev(lhs) == ev(rhs)


def reduction_test(trials=200, pts=2000, seed=9):
    """the hand reductions agree with the direct evaluation on random f (K = 2..6, slopes and offsets random)."""
    dev = "cuda"
    g = torch.Generator(device=dev)
    g.manual_seed(seed)
    res = {}
    for law in TEXT:
        dis = agree = holds = 0
        for t in range(trials):
            K = 2 + t % 5
            A = torch.randint(-3 * K, 3 * K + 1, (1, K), generator=g, device=dev)
            Cc = torch.randint(-5, 6, (1, K), generator=g, device=dev)
            if t % 7 == 0:                                            # include true models of CTRL1: f = -t
                A = torch.full((1, K), -K, device=dev, dtype=torch.int64)
                Cc = -torch.arange(K, device=dev, dtype=torch.int64).unsqueeze(0)
            x, y, z = (torch.randint(-400, 401, (1, pts), generator=g, device=dev) for _ in range(3))
            d = direct_ok(law, A, Cc, x, y, z, K)
            if law == "E23653":
                r = law_ok(law, A, Cc, x - z, y - z, K)
            else:
                r = law_ok(law, A, Cc, x - y, z - y, K)
            dis += int((d != r).sum().item())
            agree += int((d == r).sum().item())
            holds += int(d.sum().item())
        res[law] = {"agree": agree, "disagree(must be 0)": dis, "direct_true": holds}
    return res


if __name__ == "__main__":
    if sys.argv[1] == "reduction_test":
        print(json.dumps(reduction_test()), flush=True)
        sys.exit()
    law, K, R, C = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    out = sys.argv[5] if len(sys.argv) > 5 else None
    gr = len(sys.argv) > 6 and sys.argv[6] == "gcd"
    print(json.dumps(search(law, K, R, C, out=out, gcd_rule=gr)), flush=True)
