"""p9.gpu_rcwa (2026-12-03 02:2x): residue-class-wise affine (RCWA) magmas on Z, searched on the GPU.

Family: modulus K; for x = r, y = s (mod K):   x*y = (α_rs x + β_rs y + γ_rs) / K,
integers α, β in [-R, R], γ in [-RG, RG], with α_rs r + β_rs s + γ_rs = 0 (mod K), so the quotient is an integer on
the whole cell.  Not searched before in the lab: p9.pwz was the translation-invariant special case a*b = a + f(b-a)
(modulus <= 3), p9.hpl is sign-based on Q, and linear models (K = 1, inside this family) are excluded by hand for
E23357 and by completion for E9663.  The family is closed under the opposite magma (cells transposed, α <-> β), so
E9663 covers E36487 and E23357 covers E23653.
Pipeline: every candidate is decoded from its index on the GPU and the law is evaluated at 1 random integer triple;
survivors at 2 more, then 40 more; the rest go to prove() on the CPU: on every residue class of the variables mod K^D
(D = term depth + 1) all cells along both sides are fixed, both sides are affine in the class parameters, and equality
at 4 affinely independent points of the class proves it on the class.  So prove() = True is a complete proof that
the law holds in the magma (agent-derived, not Lean).  A hit is a CANDIDATE until Lean (rules A2/A7; tools.tt_check
first).  Host memory: run under systemd-run --user --scope -p MemoryMax=..G (ulimit -v breaks CUDA).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import itertools
import json
import random
import sys
import time

import torch

from p9.hpl import parse_law, tvars

HIT_CAP = 20000


def compile_term(t, vs, prog, nreg):
    if isinstance(t, str):
        return vs.index(t)
    a = compile_term(t[0], vs, prog, nreg)
    b = compile_term(t[1], vs, prog, nreg)
    d = nreg[0]
    nreg[0] += 1
    prog.append((d, a, b))
    return d


def depth(t):
    return 0 if isinstance(t, str) else 1 + max(depth(t[0]), depth(t[1]))


def slope_bound(law_text, r):
    """02:5x (root cause of the empty K=3,R=2 runs): on every residue class each product is affine with slopes of
    absolute value <= r = max|α|/K, so for a law  v = t  the derivative of t in v is at most  B(t) = sum over the
    occurrences of v of r^(depth of the occurrence).  The law needs derivative exactly 1 on every class, so
    B(t) < 1 means NO model in the family (and the run is pointless).  Returns min over the variable side(s)."""
    lhs, rhs = parse_law(law_text)
    def B(t, v):
        if isinstance(t, str):
            return 1.0 if t == v else 0.0
        return r * (B(t[0], v) + B(t[1], v))
    out = []
    if isinstance(lhs, str):
        out.append(B(rhs, lhs))
    if isinstance(rhs, str):
        out.append(B(lhs, rhs))
    return min(out) if out else float("inf")


def cell_options(K, R, RG, ab=None):
    """per cell (r, s): all (α, β, γ) with the integrality condition (α, β from ab if given, else [-R, R])."""
    vals = list(ab) if ab is not None else list(range(-R, R + 1))
    out = []
    for r in range(K):
        for s in range(K):
            ops = [(a, b, g) for a in vals for b in vals for g in range(-RG, RG + 1)
                   if (a * r + b * s + g) % K == 0]
            out.append(ops)
    return out


class Law:
    def __init__(self, text):
        lhs, rhs = parse_law(text)
        self.text = text
        self.vs = tvars(lhs) + [v for v in tvars(rhs) if v not in tvars(lhs)]
        self.prog = []
        nreg = [len(self.vs)]
        self.lo = compile_term(lhs, self.vs, self.prog, nreg)
        self.ro = compile_term(rhs, self.vs, self.prog, nreg)
        self.nreg = nreg[0]
        self.depth = max(depth(lhs), depth(rhs))


def eval_gpu(law, K, A, B, G, point):
    """A, B, G: (n, K*K) int64 coefficient tables; point: tuple of ints (one per variable). Returns bool mask."""
    n = A.shape[0]
    regs = [None] * law.nreg
    for i, v in enumerate(point):
        regs[i] = torch.full((n,), v, dtype=torch.int64, device=A.device)
    for d, a, b in law.prog:
        x, y = regs[a], regs[b]
        cell = torch.remainder(x, K) * K + torch.remainder(y, K)
        cell = cell.unsqueeze(1)
        al = A.gather(1, cell).squeeze(1)
        be = B.gather(1, cell).squeeze(1)
        ga = G.gather(1, cell).squeeze(1)
        regs[d] = torch.div(al * x + be * y + ga, K, rounding_mode="floor")
        regs[d].clamp_(-(1 << 40), 1 << 40)                 # values stay far below int64 limits
    return regs[law.lo] == regs[law.ro]


def make_op(K, coef):
    """coef: list over cells of (α, β, γ)."""
    def op(x, y):
        a, b, g = coef[(x % K) * K + (y % K)]
        v = a * x + b * y + g
        assert v % K == 0
        return v // K
    return op


def eval_term(t, env, op):
    if isinstance(t, str):
        return env[t]
    return op(eval_term(t[0], env, op), eval_term(t[1], env, op))


def prove(law_text, K, coef):
    """complete check that the law holds everywhere (see the module docstring). Returns (ok, first counterexample)."""
    lhs, rhs = parse_law(law_text)
    vs = tvars(lhs) + [v for v in tvars(rhs) if v not in tvars(lhs)]
    D = max(depth(lhs), depth(rhs)) + 1
    M = K ** D
    op = make_op(K, coef)
    for cls in itertools.product(range(M), repeat=len(vs)):
        pts = [cls] + [tuple(c + (M if i == j else 0) for i, c in enumerate(cls)) for j in range(len(vs))]
        pts += [tuple(c - 3 * M for c in cls)]                   # a 5th point (redundant safety)
        for p in pts:
            env = dict(zip(vs, p))
            if eval_term(lhs, env, op) != eval_term(rhs, env, op):
                return False, p
    return True, None


def nontrivial(K, coef):
    """the magma is a nontrivial model iff |Z| > 1: always; report also whether * is a projection or constant-like."""
    op = make_op(K, coef)
    vals = set(op(x, y) for x in range(-6, 7) for y in range(-6, 7))
    return len(vals)


def search(law_text, K, R, RG, batch=1 << 24, seed=11, out=None, limit_s=None, log=print, ab=None):
    dev = torch.device("cuda")
    law = Law(law_text)
    opts = cell_options(K, R, RG, ab)
    sizes = [len(o) for o in opts]
    total = 1
    for s_ in sizes:
        total *= s_
    T = [torch.tensor(o, dtype=torch.int64, device=dev) for o in opts]
    strides = []
    st = 1
    for s_ in sizes:
        strides.append(st)
        st *= s_
    rg = random.Random(seed)
    nv = len(law.vs)
    pts1 = [tuple(rg.randint(-5000, 5000) for _ in range(nv)) for _ in range(3)]
    pts2 = [tuple(rg.randint(-300, 300) for _ in range(nv)) for _ in range(40)]
    log(f"{law_text}  K={K} R={R} RG={RG}: cells {sizes}, total {total:.3e} candidates, batch {batch}")
    t0 = time.time()
    hits = []
    nsurv = [0, 0, 0]
    for start in range(0, total, batch):
        n = min(batch, total - start)
        idx = torch.arange(start, start + n, dtype=torch.int64, device=dev)
        cols = []
        for c in range(K * K):
            cols.append(T[c][torch.div(idx, strides[c], rounding_mode="floor") % sizes[c]])   # (n, 3)
        CO = torch.stack(cols, 1)                                       # (n, K*K, 3)
        A, B, G = CO[:, :, 0].contiguous(), CO[:, :, 1].contiguous(), CO[:, :, 2].contiguous()
        m = eval_gpu(law, K, A, B, G, pts1[0])
        keep = torch.nonzero(m).squeeze(1)
        nsurv[0] += keep.numel()
        if keep.numel():
            A, B, G, idk = A[keep], B[keep], G[keep], idx[keep]
            for p in pts1[1:]:
                mm = eval_gpu(law, K, A, B, G, p)
                A, B, G, idk = A[mm], B[mm], G[mm], idk[mm]
            nsurv[1] += idk.numel()
            for p in pts2:
                if idk.numel() == 0:
                    break
                mm = eval_gpu(law, K, A, B, G, p)
                A, B, G, idk = A[mm], B[mm], G[mm], idk[mm]
            nsurv[2] += idk.numel()
            room = HIT_CAP - len(hits)                        # 02:3x: a control law has millions of solutions;
            if idk.numel() and room > 0:                      # keep at most HIT_CAP, count the rest (nsurv[2])
                A, B, G, idk = A[:room], B[:room], G[:room], idk[:room]
                Ac, Bc, Gc, Ic = A.cpu().tolist(), B.cpu().tolist(), G.cpu().tolist(), idk.cpu().tolist()
                for j in range(len(Ic)):
                    hits.append((Ic[j], [(Ac[j][c], Bc[j][c], Gc[j][c]) for c in range(K * K)]))
        if limit_s and time.time() - t0 > limit_s:
            log(f"  time limit at {start + n:.3e} / {total:.3e}")
            return {"law": law_text, "K": K, "R": R, "RG": RG, "complete": False, "done": start + n, "total": total,
                    "survivors": nsurv, "hits": len(hits), "secs": round(time.time() - t0, 1)}, hits
    return {"law": law_text, "K": K, "R": R, "RG": RG, "complete": True, "done": total, "total": total,
            "survivors": nsurv, "hits": len(hits), "secs": round(time.time() - t0, 1)}, hits


def main():
    law_text, K, R, RG = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    out = sys.argv[5]
    limit = float(sys.argv[6]) if len(sys.argv) > 6 else None
    maxprove = int(sys.argv[7]) if len(sys.argv) > 7 else 50
    sb = slope_bound(law_text, R / K)
    if sb < 1:
        rec = {"law": law_text, "K": K, "R": R, "RG": RG, "complete": True, "impossible_by_slope_bound": round(sb, 4)}
        with open(out, "a") as fo:
            fo.write(json.dumps(rec) + "\n")
        print(json.dumps(rec), flush=True)
        return
    summ, hits = search(law_text, K, R, RG, limit_s=limit, log=lambda s: print(s, flush=True))
    proved = []
    for i, coef in hits[:maxprove]:
        ok, cex = prove(law_text, K, coef)
        proved.append({"index": i, "coef": coef, "proved": ok, "cex": cex, "image_size_box6": nontrivial(K, coef)})
    summ["proved_hits"] = sum(1 for p in proved if p["proved"])
    summ["examples"] = proved[:20]
    with open(out, "a") as fo:
        fo.write(json.dumps(summ) + "\n")
    print(json.dumps({k: v for k, v in summ.items() if k != "examples"}), flush=True)
    for p in proved[:5]:
        print("  ", json.dumps(p)[:300], flush=True)


if __name__ == "__main__":
    main()
