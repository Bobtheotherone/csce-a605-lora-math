"""p9.gpu_hpl: the p9.hpl search (homogeneous continuous piecewise-linear magmas on Q) on the GPU (agent-derived tool).

Same model class, same output records as p9.hpl, so the existing counting/checking tools apply unchanged:
  every value tuple (one value per ray of the fan, from a value set) is decoded on the GPU, the law is evaluated in
  float64 at 1 random integer point (all candidates), then 1 more point (survivors), then 40 points (survivors), and
  the remaining candidates are re-checked in EXACT rational arithmetic on the CPU (p9.hpl.exact_check).
A hit is a CANDIDATE only (cell proof + Lean needed, rules A2/A7).

  python3 -m p9.gpu_hpl search "<law>" --lines 0,inf,1 --vals wide --out X.jsonl
  python3 -m p9.gpu_hpl sweep "<law>" --nlines 4 --pool ... --must ... --vals wide --out X.jsonl [--maxtotal 1e12]
  python3 -m p9.gpu_hpl selftest       # agreement with p9.hpl on fixed fans (E20911 hits, Le Floch E13102 model)
Host memory: run under  systemd-run --user --scope -p MemoryMax=8G  (ulimit -v breaks CUDA).
Human-written machinery (rule A1): Claude, lab agent, 2026-12-02.  No model weights.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np
import torch

from p9.hpl import SLOPES, VALSETS, parse_law, tvars, fan, exact_check, parse_fix


def compile_term(t, vs):
    """post-order program: list of (dst, src_a, src_b); registers 0..len(vs)-1 hold the variables"""
    prog = []
    nreg = [len(vs)]

    def go(u):
        if isinstance(u, str):
            return vs.index(u)
        a = go(u[0])
        b = go(u[1])
        d = nreg[0]
        nreg[0] += 1
        prog.append((d, a, b))
        return d
    out = go(t)
    return prog, out


class Fan:
    def __init__(self, line_keys, dev):
        self.rays = fan(line_keys)
        m = self.m = len(self.rays)
        Mi = np.empty((m, 2, 2))
        for i in range(m):
            d1, d2 = self.rays[i], self.rays[(i + 1) % m]
            Mi[i] = np.linalg.inv(np.array([[d1[0], d2[0]], [d1[1], d2[1]]], dtype=float))
        self.Mi = torch.tensor(Mi, dtype=torch.float64, device=dev)
        self.angles = torch.tensor([math.atan2(d[1], d[0]) for d in self.rays], dtype=torch.float64, device=dev)

    def coefs(self, vals):
        nxt = torch.roll(vals, -1, dims=1)
        cA = vals * self.Mi[:, 0, 0] + nxt * self.Mi[:, 1, 0]
        cB = vals * self.Mi[:, 0, 1] + nxt * self.Mi[:, 1, 1]
        return cA, cB

    def op(self, cA, cB, A, B):
        th = torch.atan2(B, A)
        sec = torch.searchsorted(self.angles, th.contiguous(), right=True) - 1
        sec = torch.where(sec < 0, sec + self.m, sec)
        return torch.gather(cA, 1, sec) * A + torch.gather(cB, 1, sec) * B


def run_law(prog_l, out_l, prog_r, out_r, nv, F, cA, cB, pts):
    """pts: (nv, p) float64 tensor; returns bool (N,) law holds at all p points (relative tol 1e-7)"""
    N = cA.shape[0]
    p = pts.shape[1]
    regs = {}
    for i in range(nv):
        regs[i] = pts[i].expand(N, p)
    side = []
    for prog, out in ((prog_l, out_l), (prog_r, out_r)):
        R = dict(regs)
        for d, a, b in prog:
            R[d] = F.op(cA, cB, R[a], R[b])
        side.append(R[out])
    L, Rr = side
    return torch.all(torch.abs(L - Rr) <= 1e-7 * (1 + torch.abs(L) + torch.abs(Rr)), dim=1)


def search(law_text, line_keys, valset, dev="cuda", batch=1 << 22, seed=7, log=None, fix=None, extra=None,
           maxtotal=None, limit_s=None):
    law = parse_law(law_text)
    lt, rt = law
    vs = sorted(set(tvars(lt) + tvars(rt)))
    prog_l, out_l = compile_term(lt, vs)
    prog_r, out_r = compile_term(rt, vs)
    F = Fan(line_keys, dev)
    rays, m = F.rays, F.m
    fix = {d: v for d, v in (fix or {}).items() if d in rays}
    free = [i for i, d in enumerate(rays) if d not in fix]
    V = [Fraction(x) for x in VALSETS[valset]]
    nV = len(V)
    Vt = torch.tensor([float(x) for x in V], dtype=torch.float64, device=dev)
    total = nV ** len(free)
    summary = {"law": law_text, "lines": list(line_keys), "m": m, "valset": valset, "total": total, "done": 0,
               "found": 0, "nonzero": 0, "secs": 0.0, "gpu": True}
    if maxtotal and total > maxtotal:
        summary["skipped"] = True
        return summary
    g = np.random.default_rng(seed)
    P1 = torch.tensor(g.integers(-1000, 1000, size=(len(vs), 1)).astype(float), dtype=torch.float64, device=dev)
    P1b = torch.tensor(g.integers(-1000, 1000, size=(len(vs), 1)).astype(float), dtype=torch.float64, device=dev)
    P2 = torch.tensor(g.integers(-1000, 1000, size=(len(vs), 40)).astype(float), dtype=torch.float64, device=dev)
    base = torch.zeros(m, dtype=torch.float64, device=dev)
    for i, d in enumerate(rays):
        if d in fix:
            base[i] = float(fix[d])
    free_t = torch.tensor(free, dtype=torch.long, device=dev)
    t0 = time.time()
    done = 0
    found = []
    # low digits: a precomputed Cartesian block (no integer division on the GPU); high digits: constants per batch
    nf = len(free)
    klow = 0
    while klow < nf and nV ** (klow + 1) <= max(batch, nV):
        klow += 1
    nlow = nV ** klow
    lowd = torch.arange(nlow, dtype=torch.int64, device=dev)
    block = base.expand(nlow, m).clone()
    for j in range(klow):
        block[:, free[j]] = Vt[lowd % nV]
        lowd = torch.div(lowd, nV, rounding_mode="floor")
    nhigh = nV ** (nf - klow)
    for h in range(nhigh):
        vals = block.clone()
        hd = h
        hdig = []
        for j in range(klow, nf):
            vals[:, free[j]] = float(V[hd % nV])
            hdig.append(hd % nV)
            hd //= nV
        cA, cB = F.coefs(vals)
        ok = run_law(prog_l, out_l, prog_r, out_r, len(vs), F, cA, cB, P1)
        sel = torch.nonzero(ok).flatten()
        if sel.numel():
            ok = run_law(prog_l, out_l, prog_r, out_r, len(vs), F, cA[sel], cB[sel], P1b)
            sel = sel[ok]
        if sel.numel():
            ok = run_law(prog_l, out_l, prog_r, out_r, len(vs), F, cA[sel], cB[sel], P2)
            sel = sel[ok]
        if sel.numel():
            for s in sel.tolist():
                vf = [fix[d] if d in fix else None for d in rays]
                rr = s
                for j in range(klow):
                    vf[free[j]] = V[rr % nV]
                    rr //= nV
                for j, dg in zip(range(klow, nf), hdig):
                    vf[free[j]] = V[dg]
                good, cex = exact_check(law, rays, vf)
                if good:
                    trivial = all(x == 0 for x in vf)
                    found.append(trivial)
                    rec = {"law": law_text, "lines": list(line_keys), "rays": rays, "vals": [str(x) for x in vf],
                           "zero": trivial}
                    for nm, lx in (extra or []):
                        rec[nm] = exact_check(parse_law(lx), rays, vf, npts=200)[0]
                    if log:
                        log(json.dumps(rec))
        done += nlow
        if limit_s and time.time() - t0 > limit_s:
            break
    torch.cuda.synchronize()
    summary.update(done=done, found=len(found), nonzero=sum(1 for t in found if not t),
                   secs=round(time.time() - t0, 1))
    return summary


def selftest(dev):
    out = []
    # 1) E20911 on fan (0, inf, 1) with the forced values used by the CPU sweeps: CPU and GPU hit sets must agree
    from p9 import hpl as H
    law = "x = (y*y)*(((z*x)*x)*z)"
    for lines in (["0", "inf", "1"], ["0", "1", "-1"]):
        cpu, gpu = [], []
        H.search(law, lines, "std", log=lambda s: cpu.append(json.loads(s)["vals"]))
        search(law, lines, "std", dev=dev, log=lambda s: gpu.append(json.loads(s)["vals"]))
        out.append((lines, len(cpu), len(gpu), sorted(cpu) == sorted(gpu)))
    # 2) Le Floch's E13102 model must be found on fan (0, inf, 1) with the std values
    hits = []
    search("x = y*((z*(x*(x*z)))*y)", ["0", "inf", "1"], "std", dev=dev, log=lambda s: hits.append(json.loads(s)["vals"]))
    rays = fan(["0", "inf", "1"])
    want = {(1, 0): "-1/2", (1, 1): "0", (0, 1): "1", (-1, 0): "1", (-1, -1): "0", (0, -1): "-1"}
    out.append(("LeFloch found", [want[d] for d in rays] in hits, len(hits)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("law", nargs="?")
    ap.add_argument("--lines", default="0,inf,1")
    ap.add_argument("--vals", default="std")
    ap.add_argument("--nlines", type=int, default=3)
    ap.add_argument("--pool", default="0,inf,1,-1,2,1/2,-2,-1/2")
    ap.add_argument("--slice", default="0/1")
    ap.add_argument("--batch", type=int, default=1 << 22)
    ap.add_argument("--out", default=None)
    ap.add_argument("--fix", default="")
    ap.add_argument("--must", default="")
    ap.add_argument("--extra", default="")
    ap.add_argument("--maxtotal", type=float, default=0)
    ap.add_argument("--dev", default="cuda")
    a = ap.parse_args()
    out = open(a.out, "a") if a.out else None

    def log(s):
        print(s, flush=True)
        if out:
            out.write(s + "\n")
            out.flush()
    extra = [tuple(x.split("=", 1)) for x in a.extra.split(";") if x]
    if a.cmd == "selftest":
        for row in selftest(a.dev):
            print(row, flush=True)
        return
    if a.cmd == "search":
        r = search(a.law, a.lines.split(","), a.vals, dev=a.dev, batch=a.batch, log=log, fix=parse_fix(a.fix),
                   extra=extra, maxtotal=a.maxtotal or None)
        log(json.dumps({"summary": r}))
        return
    if a.cmd == "sweep":
        must = [x for x in a.must.split(",") if x]
        pool = [x for x in a.pool.split(",") if x not in must]
        k, n = (int(x) for x in a.slice.split("/"))
        sets = [tuple(must) + c for c in itertools.combinations(pool, a.nlines - len(must))]
        for i, ls in enumerate(sets):
            if i % n != k:
                continue
            r = search(a.law, list(ls), a.vals, dev=a.dev, batch=a.batch, log=log, fix=parse_fix(a.fix), extra=extra,
                       maxtotal=a.maxtotal or None)
            log(json.dumps({"summary": r}))
        return


if __name__ == "__main__":
    main()
