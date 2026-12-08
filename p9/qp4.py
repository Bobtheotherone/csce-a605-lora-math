"""p9.qp4: finite-collapse prover, version 4: CONDITIONAL INJECTIVITY (rule "inj" of p9.qcheck).

Versions 1-3 know one finiteness principle, the finite inverse rule: from  b = F(G(b))  conclude  G(F(c)) = c.  It
needs the one-sided inverse as a TERM.  A map can be injective in every model of the law without such a term:
        earlier lines,  t(a, c..) = t(b, c..)   |-   a = b            (a, b, c.. fresh constants)
(by Malcev's lemma the witness is a chain of terms that mention a and b themselves).  In a finite model the map is
then a bijection, and its inverse gets a name h with the two equations
        t(h(z, p..), p..) = z            h(t(x, p..), p..) = x
Nothing else is assumed about h.  ALPS's own finite side is one use of the finite rule on the law (its section 3.2);
this version can use any number of both principles.

How a proof is found (per orientation):
  1. candidate maps, in this order (version 4b, after the development run of 2026-12-01): x*x, x*y, y*x; the proper
     subterms of the law as maps of each of their variables, smallest first; the other terms with three leaves in x
     and two parameters.  A candidate is screened with the fast completion of p9.satmod
     (0.4 s; skipped if its injectivity already follows from the inverses named so far), then PROVED by SubProver,
     the proof-producing completion of p9.qprover on {law, inverse equations so far, hypothesis}, which yields the
     sub-derivation of the certificate.  At most `max_maps` maps.
  2. the prover of p9.qprover (finite inverse rule, named inverses of version 1) on the law plus the inverse
     equations.
The certificate is the folded format of p9.qcheck with the rules inj / inv; both checkers verify every sub-derivation.

  python -m p9.qp4 one "<law>"
  python -m p9.qp4 dev --out runs9/qprover/dev_v4.jsonl
  python -m p9.qp4 run --laws <file.json> --out <file.jsonl> [--secs 30] [--keep]
  python -m p9.qp4 table --out <file.jsonl>
Symbolic; no model weights, no learning.  Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import heapq
import json
import os
import sys
import time
from pathlib import Path

from p9 import qprover as Q
from p9.injx import injective, menu
from p9.qprover import Eq, Found, Prover

LAB = Path(__file__).resolve().parents[1]
VERSION = "qprover-4b"
sys.setrecursionlimit(20000)


class _Nullary:
    """Index methods of Prover that also accept constants (terms without arguments)."""

    @staticmethod
    def _key(t):
        a = t[1] if len(t) > 1 else None
        b = t[2] if len(t) > 2 else None
        return (t[0], None if (a is None or isinstance(a, int)) else a[0], None if (b is None or isinstance(b, int)) else b[0])

    def _root(self, t):
        sym = t[0]
        a = t[1] if len(t) > 1 else None
        b = t[2] if len(t) > 2 else None
        ha = None if (a is None or isinstance(a, int)) else a[0]
        hb = None if (b is None or isinstance(b, int)) else b[0]
        keys = [(sym, None, None)]
        if ha is not None:
            keys.append((sym, ha, None))
        if hb is not None:
            keys.append((sym, None, hb))
            if ha is not None:
                keys.append((sym, ha, hb))
        for key in keys:
            for lhs, rhs, eid, d, chk in self.index.get(key, ()):
                s = {}
                if Q.match(lhs, t, s):
                    rep = Q.subst(rhs, s)
                    if chk and not self.order.gt(t, rep):
                        continue
                    return eid, d, s, rep
        return None


def _steps_json(steps):
    return [[ref, d, list(pos), [[v, Q.to_json(u)] for v, u in sorted(sb.items())]] for ref, d, pos, sb in steps]


class SubProver(_Nullary, Prover):
    """Completion WITHOUT the finite rule on: earlier lines (universal), one ground hypothesis.  Goal: a = b."""

    def __init__(self, law, axioms, hyp, consts, symbols, secs=3.0, **kw):
        super().__init__(law, secs=secs, **kw)
        for sy in list(symbols) + list(consts):
            self.order.add(sy)
        self.axioms, self.hyp = axioms, hyp                # axioms: [(id in the main derivation, l, r)]
        self.ca, self.cb = (consts[0],), (consts[1],)
        self.final = None

    def fir(self, e):
        return

    def goal(self):
        na, sa = self.nf(self.ca)
        nb, sb = self.nf(self.cb)
        if na != nb:
            return False
        self.final = list(sa) + [(e, "b" if d == "f" else "f", p, s) for (e, d, p, s) in reversed(sb)]
        return True

    def run(self):
        self.t0 = time.process_time()
        try:
            first = []
            for oid, l, r in self.axioms:
                e = Eq(self._new_id(), l, r, ("ext", oid), 0)
                self.eqs[e.id] = e
                first.append(e)
            e = Eq(self._new_id(), self.hyp[0], self.hyp[1], ("hyp",), 0)
            self.eqs[e.id] = e
            first.append(e)
            for e in first:
                a, b, st = self.cite(e)
                self.make(a, b, st, limit=10 ** 6)
            while True:
                if self.goal():
                    return self._result("PROVED")
                if not self.passive:
                    return self._result("EXHAUSTED")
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
        except Found as ex:                               # v = w with v outside w: then a = w = b
            e = self.eqs[ex.eid]
            if isinstance(e.r, int) and e.r not in Q.tvars(e.l):
                v, d1, d2 = e.r, "b", "f"
            else:
                v, d1, d2 = e.l, "f", "b"
            ident = {u: u for u in Q.tvars(e.l) | Q.tvars(e.r)}
            self.final = [(e.id, d1, (), {**ident, v: self.ca}), (e.id, d2, (), {**ident, v: self.cb})]
            return self._result("PROVED")
        except RecursionError:
            return self._result("RECURSION")

    def sub_certificate(self, consts):
        need, stack = set(), [st[0] for st in self.final]
        while stack:
            i = stack.pop()
            if i in need:
                continue
            need.add(i)
            j = self.eqs[i].just
            if j[0] == "chain":
                stack.extend(st[0] for st in j[2])
        rows, ext = [], set()
        for i in sorted(need):
            e = self.eqs[i]
            j = e.just
            if j[0] == "ext":
                just = {"rule": "ext", "ref": j[1]}
                ext.add(j[1])
            elif j[0] == "hyp":
                just = {"rule": "hyp"}
            else:
                just = {"rule": "chain", "start": Q.to_json(j[1]), "steps": _steps_json(j[2])}
            rows.append({"id": i, "l": Q.to_json(e.l), "r": Q.to_json(e.r), "just": just})
        return {"consts": {"a": consts[0], "b": consts[1], "params": list(consts[2:])}, "eqs": rows,
                "final": {"start": Q.to_json(self.ca), "steps": _steps_json(self.final)}}, sorted(ext)


class ProverInj(_Nullary, Prover):
    """p9.qprover.Prover on the law plus the inverse equations of the maps proved injective."""

    def __init__(self, law, maps, **kw):
        super().__init__(law, **kw)
        self.maps = maps
        for m in maps:
            self.order.add(m["sym"])

    def run(self):
        self.t0 = time.process_time()
        try:
            law = Eq(self._new_id(), self.x, self.t, ("law",), 0)
            self.eqs[law.id] = law
            self.law_id = law.id
            first = [law]
            for k, m in enumerate(self.maps):
                e1 = Eq(self._new_id(), m["eq_inj"][0], m["eq_inj"][1], ("inj", k), 0)
                e2 = Eq(self._new_id(), m["eq_inv"][0], m["eq_inv"][1], ("inv", e1.id), 0)
                assert (e1.id, e2.id) == (m["inj_id"], m["inv_id"])
                self.eqs[e1.id], self.eqs[e2.id] = e1, e2
                self.def_eq[m["sym"]] = e1.id             # a line that mentions the symbol needs the inj line
                first += [e1, e2]
            if self._collapses(self.x, self.t):
                raise Found(law.id)
            for e in first:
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

    def _needed(self, final):
        need = super()._needed(final)
        grew = True
        while grew:
            grew = False
            for i in list(need):
                j = self.eqs[i].just
                more = [j[1]] if j[0] == "inv" else (list(self.maps[j[1]]["ext"]) if j[0] == "inj" else [])
                for k in more:
                    if k not in need:
                        need |= super()._needed(k)
                        grew = True
        return need

    def folded(self, final):
        need = self._needed(final)
        out = []
        for i in sorted(need):
            e = self.eqs[i]
            j = e.just
            if j[0] == "law":
                just = {"rule": "law"}
            elif j[0] == "def":
                just = {"rule": "def", "sym": j[1]}
            elif j[0] == "fir":
                _, par, b, c, f, g = j
                just = {"rule": "fir", "parent": par, "var": b, "c": c, "f": Q.to_json(f), "g": Q.to_json(g)}
            elif j[0] == "inj":
                m = self.maps[j[1]]
                just = {"rule": "inj", "sym": m["sym"], "t": Q.to_json(m["t"]), "x": m["x"], "z": m["z"], "params": list(m["ps"]),
                        "sub": m["sub"]}
            elif j[0] == "inv":
                just = {"rule": "inv", "parent": j[1]}
            else:
                just = {"rule": "chain", "start": Q.to_json(j[1]), "steps": _steps_json(j[2])}
            out.append({"id": i, "l": Q.to_json(e.l), "r": Q.to_json(e.r), "just": just})
        return {"eqs": out, "final": {"kind": "collapse", "id": final}, "version": VERSION,
                "definitions": {sy: {"arity": k, "body": Q.show(b)} for sy, (k, b) in self.defs.items() if self.def_eq[sy] in need},
                "inverses": {m["sym"]: Q.show(m["t"]) for m in self.maps if m["inj_id"] in need}}


def discover(L, max_maps=6, secs_a=0.3, secs_c=3.0, budget=10.0, first=()):
    """Maps proved injective, each with its certificate: the list ProverInj takes."""
    x, t = L[0], Q.from_magma(L[1])
    t_end = time.process_time() + budget
    maps = []
    ident = Q.canon(t, x)[:2]                              # the law's right side is the identity map: not a candidate
    two = [m for m in menu(0, 2)]                          # x*x, x*y, y*x: the maps most proofs use (development run)
    own = sorted((m for m in menu(t, 1) if Q.canon(m[0], m[1])[:2] != ident), key=lambda m: (Q.size(m[0]), repr(m[0])))
    three = sorted((m for m in menu(0, 3)), key=lambda m: (Q.size(m[0]), repr(m[0])))
    cand, seen = [], set()
    for m in list(first) + two + own + three:              # `first`: maps proposed from outside (p9.maplora), tried first
        if m[0] not in seen:
            seen.add(m[0])
            cand.append(m)
    stats = collections.Counter()
    for u, v in cand:
        if len(maps) >= max_maps or time.process_time() > t_end:
            break
        inv = [m["eq_inj"] for m in maps] + [m["eq_inv"] for m in maps]
        stats["screened"] += 1
        if maps and injective(inv, u, v, 0.1):
            stats["follows from named inverses"] += 1
            continue
        if not injective([(t, x)] + inv, u, v, secs_a):
            continue
        stats["screen says injective"] += 1
        k = len(maps) + 1
        ps = sorted(Q.tvars(u) - {v})
        z = max(Q.tvars(u)) + 1
        consts = ["c900", "c901"] + [f"c{910 + i}" for i in range(len(ps))]
        cm = {p: (c,) for p, c in zip(ps, consts[2:])}
        hyp = (Q.subst(u, {v: (consts[0],), **cm}), Q.subst(u, {v: (consts[1],), **cm}))
        axioms = [(1, x, t)]
        for m in maps:
            axioms += [(m["inj_id"],) + m["eq_inj"], (m["inv_id"],) + m["eq_inv"]]
        sp = SubProver(L, axioms, hyp, consts, [m["sym"] for m in maps], secs=secs_c)
        if sp.run()["status"] != "PROVED":
            stats["not certified"] += 1
            continue
        sub, ext = sp.sub_certificate(consts)
        sym = f"i{k}"
        maps.append({"sym": sym, "t": u, "x": v, "z": z, "ps": ps, "inj_id": 2 * k, "inv_id": 2 * k + 1,
                     "eq_inj": (Q.subst(u, {v: (sym, z) + tuple(ps)}), z), "eq_inv": ((sym, u) + tuple(ps), v),
                     "sub": sub, "ext": ext})
    return maps, dict(stats)


def prove(law, secs=30.0, both=True, max_maps=6, secs_a=0.3, secs_c=3.0, frac=0.5, **kw):
    """Try the law, then its mirror image.  On success the result carries 'folded'."""
    from p8 import fintheory as F
    best = None
    for orient, L in (("law", law), ("dual", F.dual_law(law))) if both else (("law", law),):
        per = secs / (2 if both else 1)
        c0 = time.process_time()
        maps, stats = discover(L, max_maps, secs_a, secs_c, budget=per * frac)
        p = ProverInj(L, maps, secs=max(per - (time.process_time() - c0), 1.0), **kw)
        res = p.run()
        res.update(orientation=orient, maps=[Q.show(m["t"]) for m in maps], discovery=stats)
        if res["status"] == "PROVED":
            res["folded"] = p.folded(res["final"])
            return res
        if best is None:
            best = res
    return best


def checked(res, law_text):
    from p9 import qcheck
    fd = json.loads(json.dumps(res["folded"]))
    r1 = qcheck.replay(fd, law_text, res["orientation"])
    r2 = qcheck.closure(fd, law_text, res["orientation"])
    return {"replay": bool(r1[0]), "closure": bool(r2[0]), "ok": bool(r1[0] and r2[0]),
            "info": None if (r1[0] and r2[0]) else str((r1[1], r2[1]))[:400]}


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from p8 import fintheory as F
    c0 = time.process_time()
    rec = {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect")}
    try:
        res = prove(F.parse(it["law"]), secs=_G["secs"], **_G["kw"])
    except MemoryError:
        rec.update(status="MEMORY")
        return rec
    rec.update({k: res[k] for k in ("status", "secs", "orientation", "active", "lines", "definitions", "maps", "discovery") if k in res})
    if res["status"] == "PROVED":
        ck = checked(res, it["law"])
        fd = res["folded"]
        rec.update(ok=ck["ok"], checks={k: v for k, v in ck.items() if k not in ("ok", "info")}, lines=len(fd["eqs"]),
                   rules=dict(collections.Counter(e["just"]["rule"] for e in fd["eqs"])))
        if not ck["ok"]:
            rec["check_info"] = ck["info"]
        if _G.get("keep") and ck["ok"]:
            rec["folded"] = fd
    rec["cpu"] = round(time.process_time() - c0, 2)
    return rec


def _run(a, items, head):
    from p9 import pool9
    _G.update(secs=a.secs, keep=a.keep, kw=json.loads(a.kw) if a.kw else {})
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = Q.rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": Q.now(), **head, "n": len(items), "secs": a.secs, "kw": a.kw,
                                 "version": VERSION, "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: Q.sha(LAB / f) for f in ("p9/qp4.py", "p9/qprover.py", "p9/qcheck.py", "p9/injx.py", "p9/satmod.py")}}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{Q.now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; {a.secs} CPU-s per law (both orientations)", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"),
                   "status": "KILLED" if res.get("killed") else "CRASHED", **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 1.8 + 60, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{Q.now()} this call: {dn} laws, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("NO_FINITE_MODEL", None), ("KNOWN_AUSTIN_10", None), ("HAS_FINITE_MODEL", "not proved")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        if name == "HAS_FINITE_MODEL":
            random.Random(0).shuffle(rows)
            rows = rows[:a.n]
        items += rows
    _run(a, items, {"dev": True})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws, {"laws_file": a.laws, "laws_sha256": Q.sha(LAB / a.laws)})


def cmd_table(a):
    rows = [r for r in Q.rj(LAB / a.out) if "id" in r]
    head = next((r for r in Q.rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; {head.get('secs')} s per law; killed or crashed "
          f"{sum(1 for r in rows if r.get('status') in ('KILLED', 'CRASHED'))}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        pr = [r for r in rs if r.get("status") == "PROVED"]
        ok = [r for r in pr if r.get("ok")]
        inj = [r for r in ok if (r.get("rules") or {}).get("inj")]
        print(f"  {name[:60]:60} laws {len(rs):4d} | proved, both checkers accept {len(ok):4d} (using the injectivity rule {len(inj):4d}) | "
              f"proved but a checker rejects {len(pr) - len(ok)} | {dict(collections.Counter(r.get('status') for r in rs if r.get('status') != 'PROVED'))}")
    al = [r for r in rows if r.get("expect")]
    if al:
        print(f"ALARM SET (a law with a nontrivial finite model proved to collapse): {sum(1 for r in al if r.get('status') == 'PROVED')} of {len(al)}")
    ids = sorted(r["id"] for r in rows if r.get("status") == "PROVED" and r.get("ok") and not r.get("expect"))
    if ids and len(ids) <= 80:
        print("ids proved:", " ".join(ids))


def cmd_one(a):
    from p8 import fintheory as F
    res = prove(F.parse(a.law_text[0]), secs=a.secs)
    print({k: v for k, v in res.items() if k not in ("folded",)})
    if res["status"] == "PROVED":
        print("checkers:", checked(res, a.law_text[0]))
        print("rules:", dict(collections.Counter(e["just"]["rule"] for e in res["folded"]["eqs"])), "| inverses:", res["folded"]["inverses"])


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.qp4")
    ap.add_argument("cmd", choices=["one", "dev", "run", "table"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/qprover/dev_v4.jsonl")
    ap.add_argument("--secs", type=float, default=30.0)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--kw", default="")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
