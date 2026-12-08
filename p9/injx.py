"""p9.injx: EXPERIMENT (development laws only) - conditional injectivity as a finiteness principle.

The finite inverse rule of p9.qprover needs a one-sided inverse as a TERM:  b = F(G(b)).  A map can be injective in
every model of the law without any such term: by Malcev's description of principal congruences,
        law, t(a) = t(b)  |-  a = b          (a, b fresh constants; parameters of t fresh constants too)
holds iff there is a chain of terms that mention a and b themselves.  First-order provers (ALPS's) find such proofs;
an equational completion does too once the hypothesis is added as a ground equation.

In a FINITE model an injective self-map is a bijection, so it has a two-sided inverse.  The inverse gets a NAME
        t(i(z, p), p) = z        i(t(x, p), p) = x
(new symbol i; nothing is claimed about i beyond these two equations, which hold for the inverse map), and the
completion with the finite inverse rule continues in the larger signature.

Stage A  for every map of a menu (terms with at most three leaves; the subterms of the law as maps of each of their
         variables): complete {axioms, hypothesis} briefly with p9.satmod.KB and test whether a and b meet.
Stage B  p9.qprover.Prover with the two inverse equations of every map found, as extra axioms.
No certificate is written: this file only measures whether the principle proves development laws that the prover
cannot prove.  ALARM: a law with a nontrivial finite model must never come out PROVED.

  python -m p9.injx dev --out runs9/injx/dev.jsonl
  python -m p9.injx one "<law>"
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import heapq
import itertools
import json
import sys
import time
from pathlib import Path

from p9 import satmod as S
from p9.qprover import Eq, Found, Prover

LAB = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(20000)


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


# ------------------------------------------------------------------------------------------------------ stage A
def menu(t, max_leaves=3):
    """Candidate maps (term, variable): small terms over x=0 and parameters 1, 2; then the law's own subterms."""
    out, seen = [], set()

    def add(u, v):
        ren = {v: 0}
        for w in sorted(S.tvars(u) - {v}):
            ren[w] = len(ren)
        k = S.subst(u, ren)
        if k not in seen and not isinstance(k, int):
            seen.add(k)
            out.append((k, 0))

    def shapes(n):
        if n == 1:
            yield None
            return
        for i in range(1, n):
            for a in shapes(i):
                for b in shapes(n - i):
                    yield (a, b)

    def fill(sh, it):
        return next(it) if sh is None else ("*", fill(sh[0], it), fill(sh[1], it))
    for n in range(2, max_leaves + 1):
        for sh in shapes(n):
            for leaves in itertools.product(range(3), repeat=n):
                if 0 not in leaves:
                    continue
                add(fill(sh, iter(leaves)), 0)
    for _, u in S.positions(t):
        if isinstance(u, int):
            continue
        for v in sorted(S.tvars(u)):
            add(u, v)
    return out


def injective(axioms, t, x, secs=0.4, max_size=60):
    """True iff  axioms + {t(a) = t(b)}  give  a = b  within the budget (parameters of t are fresh constants)."""
    ca, cb = ("c900",), ("c901",)
    cs = {p: (f"c{910 + k}",) for k, p in enumerate(sorted(S.tvars(t) - {x}))}
    ta, tb = S.subst(t, {x: ca, **cs}), S.subst(t, {x: cb, **cs})
    kb = S.KB(list(axioms) + [(ta, tb)], secs=secs, max_size=max_size, newsym=False)
    st = kb.run()
    if st == "COLLAPSE":
        return True
    try:
        kb.t_end = time.process_time() + 0.2
        return kb.nf(ca) == kb.nf(cb)
    except (S.Limit, RecursionError):
        return False


# ------------------------------------------------------------------------------------------------------ stage B
class ProverX(Prover):
    """p9.qprover.Prover with extra axioms (the inverse equations).  No certificate."""

    def __init__(self, law, extra=(), symbols=(), **kw):
        super().__init__(law, **kw)
        self.extra = list(extra)
        for sy in symbols:
            self.order.add(sy)

    def run(self):
        self.t0 = time.process_time()
        try:
            law = Eq(self._new_id(), self.x, self.t, ("law",), 0)
            self.eqs[law.id] = law
            self.law_id = law.id
            if self._collapses(self.x, self.t):
                raise Found(law.id)
            a, b, st = self.cite(law)
            self.make(a, b, st, limit=10 ** 6)
            for l, r in self.extra:
                e = Eq(self._new_id(), l, r, ("hyp",), 0)
                self.eqs[e.id] = e
                a, b, st = self.cite(e)
                self.make(a, b, st, limit=10 ** 6)
            while self.passive:
                if time.process_time() - self.t0 > self.secs:
                    return self._result("TIMEOUT")
                if len(self.active) > self.max_active:
                    return self._result("LIMIT")
                _, _, eid = heapq.heappop(self.passive)
                e = self.eqs[eid]
                na, sa = self.nf(e.l)
                nb, sb = self.nf(e.r)
                if sa or sb:
                    a_, b_, st = self.cite(e)
                    e = self.make(a_, b_, st, limit=10 ** 6, push=False)
                    if e is None:
                        continue
                self._activate(e)
            return self._result("EXHAUSTED")
        except Found as ex:
            return self._result("PROVED", ex.eid)
        except RecursionError:
            return self._result("RECURSION")


def inverse_axioms(maps):
    """[(l, r)], [symbols]: for the k-th map t(x; p..):  t(i_k(z, p..), p..) = z  and  i_k(t, p..) = x."""
    eqs, syms = [], []
    for k, (t, x) in enumerate(maps, 1):
        sym = f"i{k}"
        ps = sorted(S.tvars(t) - {x})
        z = max(S.tvars(t)) + 1
        eqs.append((S.subst(t, {x: (sym, z) + tuple(ps)}), z))
        eqs.append(((sym, t) + tuple(ps), x))
        syms.append(sym)
    return eqs, syms


def solve(law, secs_a=0.4, secs_b=20.0, rounds=2, max_maps=6, base_secs=0.0):
    """Both orientations.  {'status', 'orientation', 'maps', 'tested'}"""
    from p8 import fintheory as F
    out = {"status": "NONE", "orientations": {}}
    for orientation, L in (("law", law), ("dual", F.dual_law(law))):
        x, t = L[0], S.from_magma(L[1])
        axioms = [(t, x)]
        maps, tested = [], 0
        cand = menu(t)
        cand.sort(key=lambda m: (S.size(m[0]), repr(m[0])))
        skipped = 0
        for _ in range(rounds):
            got = False
            for u, v in cand:
                if (u, v) in maps or len(maps) >= max_maps:
                    continue
                tested += 1
                inv, _ = inverse_axioms(maps)
                if maps and injective(inv, u, v, 0.15):      # follows from the bijections already named: nothing new
                    skipped += 1
                    continue
                if injective([(t, x)] + inv, u, v, secs_a):
                    maps.append((u, v))
                    got = True
            if not got:
                break
        inv, syms = inverse_axioms(maps)
        res = ProverX(L, extra=inv, symbols=syms, secs=secs_b).run() if maps else {"status": "NO MAP"}
        out["orientations"][orientation] = {"maps": [S.show(u) for u, _ in maps], "tested": tested, "status": res["status"],
                                            "secs": res.get("secs"), "active": res.get("active")}
        if res["status"] == "PROVED":
            out.update(status="PROVED", orientation=orientation)
            break
    return out


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.process_time()
    try:
        r = solve(parse_law(it["law"]), secs_a=_G["secs_a"], secs_b=_G["secs_b"])
    except MemoryError:
        r = {"status": "MEMORY", "orientations": {}}
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), **r, "cpu": round(time.process_time() - c0, 1)}


def cmd_dev(a):
    import random
    from p9 import pool9
    _G.update(secs_a=a.secs_a, secs_b=a.secs_b)
    hard = json.loads((LAB / "runs9/qprover/laws_dev_hard21.json").read_text())
    hard = hard["laws"] if isinstance(hard, dict) else hard
    s60 = {r["id"]: r.get("status") for r in rj(LAB / "runs9/qprover/dev_hard21_s60.jsonl") if "id" in r}
    items = [{"id": l["id"], "law": l["law"], "set": "NFM dev, unproved at 6 s" + (" and at 60 s" if s60.get(l["id"]) != "PROVED" else ""),
              "expect": None} for l in hard]
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    rows = [{"id": f"HAS_FINITE_MODEL:{k}", "law": d["law"], "set": "HAS_FINITE_MODEL (alarm)", "expect": "not proved"}
            for k, d in enumerate(ds["sets"]["HAS_FINITE_MODEL"])]
    random.Random(1).shuffle(rows)
    items += rows[:a.n_alarm]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in rj(out) if "id" in r}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(items)} laws, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item["set"], "expect": item["expect"], "status": "KILLED", "orientations": {}, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=2 * (a.secs_b + 80) + 60, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    by = collections.defaultdict(list)
    for r in rows:
        by[r["set"]].append(r)
    for name, rs in sorted(by.items()):
        nm = [max((len(o["maps"]) for o in r["orientations"].values()), default=0) for r in rs]
        print(f"  {name:36} laws {len(rs):3d} | PROVED {sum(1 for r in rs if r['status'] == 'PROVED'):3d} | with an injective map "
              f"{sum(1 for z in nm if z):3d} | maps per law {sorted(nm)} | other {dict(collections.Counter(r['status'] for r in rs if r['status'] != 'PROVED'))}")
    al = [r for r in rows if r.get("expect")]
    print(f"ALARM SET (a law with a nontrivial finite model proved to collapse): {sum(1 for r in al if r['status'] == 'PROVED')} of {len(al)}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    print(json.dumps(solve(parse_law(a.law_text[0]), secs_a=a.secs_a, secs_b=a.secs_b), indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.injx")
    ap.add_argument("cmd", choices=["dev", "table", "one"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--out", default="runs9/injx/dev.jsonl")
    ap.add_argument("--secs-a", dest="secs_a", type=float, default=0.4)
    ap.add_argument("--secs-b", dest="secs_b", type=float, default=20.0)
    ap.add_argument("--n-alarm", dest="n_alarm", type=int, default=40)
    ap.add_argument("--workers", type=int, default=14)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=2.5)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
