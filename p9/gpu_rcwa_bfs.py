"""p9.gpu_rcwa_bfs (2026-12-03 02:3x): exhaustive RCWA-magma search for larger moduli K (3, 4, ...) by cell-wise
branching on the GPU with pruning (p9.gpu_rcwa enumerates all K^2-cell tuples and is only feasible for K = 2).

Same family and same final proof as p9.gpu_rcwa (see its docstring).  Cells are assigned one at a time in a fixed
order; a law instance at a test point is DECIDED for a partial candidate when every product along both sides lands
in an assigned cell; a partial candidate survives while no decided instance fails.  Every full candidate that
survives all points goes to p9.gpu_rcwa.prove().  Complete for the given (K, R, RG): pruning only removes partial
candidates with a failing decided instance, and every extension of such a candidate fails at that instance.
Children are processed depth-first in chunks (bounded GPU memory).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import random
import sys
import time

import torch

from p9.gpu_rcwa import Law, cell_options, prove, nontrivial, slope_bound


def eval_partial(law, K, A, B, G, S, point):
    """A, B, G: (n, K*K) int64 (0 where unassigned); S: (n, K*K) bool assigned.  Returns (decided, ok) masks."""
    n = A.shape[0]
    regs = [None] * law.nreg
    for i, v in enumerate(point):
        regs[i] = torch.full((n,), v, dtype=torch.int64, device=A.device)
    und = torch.zeros(n, dtype=torch.bool, device=A.device)
    for d, a, b in law.prog:
        x, y = regs[a], regs[b]
        cell = (torch.remainder(x, K) * K + torch.remainder(y, K)).unsqueeze(1)
        und |= ~S.gather(1, cell).squeeze(1)
        al = A.gather(1, cell).squeeze(1)
        be = B.gather(1, cell).squeeze(1)
        ga = G.gather(1, cell).squeeze(1)
        v = al * x + be * y + ga
        v = torch.where(und, torch.zeros_like(v), v)          # garbage for undecided rows: keep values small
        regs[d] = torch.div(v, K, rounding_mode="floor").clamp_(-(1 << 40), 1 << 40)
    ok = regs[law.lo] == regs[law.ro]
    return ~und, ok


class TimeUp(Exception):
    pass


class Search:
    def __init__(self, law_text, K, R, RG, npts=160, seed=5, chunk=1 << 22, log=print, ab=None, limit_s=None):
        self.dev = torch.device("cuda")
        self.law = Law(law_text)
        self.text = law_text
        self.K, self.R, self.RG = K, R, RG
        self.opts = [torch.tensor(o, dtype=torch.int64, device=self.dev) for o in cell_options(K, R, RG, ab)]
        rg = random.Random(seed)
        nv = len(self.law.vs)
        span = 3 * K * K
        self.pts = [tuple(rg.randint(-span, span) for _ in range(nv)) for _ in range(npts)]
        self.pts += [tuple(rg.randint(-3000, 3000) for _ in range(nv)) for _ in range(npts // 4)]
        self.chunk = chunk
        self.log = log
        self.order = list(range(K * K))
        self.limit_s = limit_s
        self.t0 = time.time()
        self.last_log = time.time()
        self.top_done = 0
        self.full = []
        self.nfull = 0
        self.cap = 20000
        self.nodes = [0] * (K * K + 1)

    def prune(self, A, B, G, S):
        keep = torch.ones(A.shape[0], dtype=torch.bool, device=self.dev)
        idx = torch.arange(A.shape[0], device=self.dev)
        for j, p in enumerate(self.pts):
            dec, ok = eval_partial(self.law, self.K, A, B, G, S, p)
            bad = dec & ~ok
            if bad.any():
                good = ~bad
                A, B, G, S, idx = A[good], B[good], G[good], S[good], idx[good]
            if A.shape[0] == 0:
                break
        return A, B, G, S

    def expand(self, A, B, G, S, level):
        """A..S: partial candidates with cells order[:level] assigned; recursively extend (DFS over chunks)."""
        if A.shape[0] == 0:
            return
        if level == len(self.order):
            self.nfull += A.shape[0]
            room = self.cap - len(self.full)                  # keep at most cap full survivors, count all
            if room > 0:
                Ac, Bc, Gc = A[:room].cpu().tolist(), B[:room].cpu().tolist(), G[:room].cpu().tolist()
                for j in range(len(Ac)):
                    self.full.append([(Ac[j][c], Bc[j][c], Gc[j][c]) for c in range(self.K * self.K)])
            return
        c = self.order[level]
        O = self.opts[c]
        no = O.shape[0]
        per = max(1, self.chunk // no)
        if self.limit_s and time.time() - self.t0 > self.limit_s:
            raise TimeUp()
        if time.time() - self.last_log > 120:                 # progress line every 2 minutes
            self.last_log = time.time()
            self.log(f"  {time.strftime('%H:%M:%S')} nodes per level {self.nodes} top-level done {self.top_done}")
        for s in range(0, A.shape[0], per):
            a, b, g, sm = A[s:s + per], B[s:s + per], G[s:s + per], S[s:s + per]
            m = a.shape[0]
            a2 = a.repeat_interleave(no, 0).clone()
            b2 = b.repeat_interleave(no, 0).clone()
            g2 = g.repeat_interleave(no, 0).clone()
            s2 = sm.repeat_interleave(no, 0).clone()
            Ot = O.repeat(m, 1)
            a2[:, c], b2[:, c], g2[:, c] = Ot[:, 0], Ot[:, 1], Ot[:, 2]
            s2[:, c] = True
            a2, b2, g2, s2 = self.prune(a2, b2, g2, s2)
            self.nodes[level + 1] += a2.shape[0]
            self.expand(a2, b2, g2, s2, level + 1)
            if level == 1:
                self.top_done += a.shape[0]

    def run(self):
        t0 = time.time()
        K2 = self.K * self.K
        z = torch.zeros((1, K2), dtype=torch.int64, device=self.dev)
        S = torch.zeros((1, K2), dtype=torch.bool, device=self.dev)
        self.expand(z, z.clone(), z.clone(), S, 0)
        return time.time() - t0


def main():
    law_text, K, R, RG, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    maxprove = int(sys.argv[6]) if len(sys.argv) > 6 else 100
    sb = slope_bound(law_text, R / K)
    if sb < 1:
        rec = {"law": law_text, "K": K, "R": R, "RG": RG, "complete": True, "impossible_by_slope_bound": round(sb, 4)}
        with open(out, "a") as fo:
            fo.write(json.dumps(rec) + "\n")
        print(json.dumps(rec), flush=True)
        return
    limit = float(sys.argv[7]) if len(sys.argv) > 7 else None
    S = Search(law_text, K, R, RG, log=lambda s: print(s, flush=True), limit_s=limit)
    sizes = [o.shape[0] for o in S.opts]
    tot = 1
    for x in sizes:
        tot *= x
    print(f"{law_text}  K={K} R={R} RG={RG}: cells {sizes} (space {tot:.3e})", flush=True)
    try:
        secs = S.run()
        complete = True
    except TimeUp:
        secs = time.time() - S.t0
        complete = False
    proved = []
    for coef in S.full[:maxprove]:
        ok, cex = prove(law_text, K, coef)
        proved.append({"coef": coef, "proved": ok, "cex": cex, "image_size_box6": nontrivial(K, coef)})
    summ = {"law": law_text, "K": K, "R": R, "RG": RG, "complete": complete, "space": tot, "nodes_per_level": S.nodes,
            "level1_done": S.top_done, "level1_total": S.nodes[1],
            "full_survivors": S.nfull, "proved_of_first": [sum(p["proved"] for p in proved), len(proved)],
            "secs": round(secs, 1), "examples": proved[:20]}
    with open(out, "a") as fo:
        fo.write(json.dumps(summ) + "\n")
    print(json.dumps({k: v for k, v in summ.items() if k != "examples"}), flush=True)
    for p in proved[:4]:
        print("  ", json.dumps(p)[:300], flush=True)


if __name__ == "__main__":
    main()
