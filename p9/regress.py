"""p9.regress: exact evaluation of a law at the generic assignment, with a proof of NON-firing by regress.

WHY.  D3's evaluator answers UNKNOWN when the search for a derivation of C(a, b, o) regresses without end (dev
program P0249 against x = (((y*y)*y)*x)*(y*z) on atoms).  wcheck proves firing; nothing in the lab proved that a
product does NOT fire when the reason is an infinite regress.  That is the missing half: without it a lead can be
proved but never refuted, and a joint model's hit can never be certified as "false in each of its parts".

WHAT.  The goal C(A, B, O) over ground trees (variables of the law = distinct atoms, rigid) is searched by complete
SLD resolution: an S-atom is solved by Raw or by a clause instance, a C-atom by a clause instance; no depth bound.
A state (a set of atoms with existential variables) is CUT when some state above it on the same path has an
instance contained in it (statement R below).  If the search ends with every branch failed or cut and the step
budget was not reached, the goal has no derivation: the product does not fire.

STATEMENT R (bud rule; proved in the NOTEBOOK entry of 2026-11-30).  For a state G let m(G) be the least total
size (number of clause instances) of derivations of all atoms of G theta, over all solutions theta; infinite if
there is none.  A Raw step keeps m and removes an atom; a clause step following a least derivation lowers m by
exactly 1; any step satisfies m(parent) <= m(child) + [clause step].  If G_k below G_j contains an instance of G_j
(same atoms, injectively, rigid symbols fixed) then m(G_j) <= m(G_k).  Along a path that follows a least solution
m(G_k) = m(G_j) - (clause steps between), so a bud forces no clause step between, hence fewer atoms in G_k than in
G_j, which contradicts the injective containment.  So a solvable goal keeps a path with no bud: cutting buds never
loses the last solution.  The free-premise reduction (an S-atom whose output variable occurs nowhere else is
solved by Raw alone) is complete and does not raise m.

USE.  value(law, program) at the generic assignment: each product, innermost first, is decided as
  'fires' with its output (a derivation exists; unique output by functionality), or
  'nofire' (the complete search failed: the value is the raw pair), or 'unknown' (budget).
The law is TRUE-AT-GENERIC if the root's value is the atom of x, FALSE-AT-GENERIC if it is anything else, UNKNOWN
if a needed product is unknown.  FALSE-AT-GENERIC is a concrete counterexample: the law fails in M_P, whatever P is.
For a program that satisfies the readings of its own clauses TRUE-AT-GENERIC is equivalent to M_P |= law
(statement C); in general it is necessary, not sufficient, and wcheck remains the acceptor.

  python -m p9.regress one "<program>" "<law>"
  python -m p9.regress run --universe dev|main --set stageC|leads --out runs9/regress/<name>.jsonl
  python -m p9.regress table --out ...
Human-written machinery (rule A1): this module (Claude, lab agent, 2026-11-30); the unifier is p9.wcheck's.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import sys
import time
from pathlib import Path

from protected.phase6.clause6 import OFF, OFF2, _norm, check_F
from p9.wcheck import FLEX, _fvars, _walk, fresolve, funify, has_flex

sys.setrecursionlimit(50000)
LAB = Path(__file__).resolve().parents[1]
DEFAULT_STEPS = 60000


class Budget(Exception):
    pass


def _match(p, t, b):
    """One-way matching: bind the pattern's flexible variables so that p becomes t.  Flexible variables of t are
    constants here; rigid symbols must coincide.  b is extended in place; returns False on failure."""
    if isinstance(p, int):
        if p >= FLEX:
            u = b.get(p)
            if u is None:
                b[p] = t
                return True
            return u == t
        return p == t
    if isinstance(t, int):
        return False
    return _match(p[0], t[0], b) and _match(p[1], t[1], b)


def _embeds(anc, goal, b, used, i=0):
    """Is there an injective placement of the ancestor's atoms among the goal's atoms under one binding?"""
    if i == len(anc):
        return True
    ka, ta = anc[i]
    for j, (kg, tg) in enumerate(goal):
        if j in used or kg != ka:
            continue
        b2 = dict(b)
        if _match(ta, tg, b2) and _embeds(anc, goal, b2, used | {j}, i + 1):
            return True
    return False


class Refuter:
    """Complete SLD search for C(A, B, O) with the bud rule.  result: ('fires', output, depth) | ('nofire',) |
    ('unknown', reason)."""

    def __init__(self, clauses, max_steps=DEFAULT_STEPS):
        self.clauses = clauses                    # normalised
        self.max_steps = max_steps
        self.fresh = FLEX
        self.steps = 0
        self.cuts = 0
        self.maxdepth = 0

    def _rename(self, c):
        base = self.fresh
        self.fresh += 1000

        def r(t):
            if isinstance(t, int):
                return base + (t - OFF) if OFF <= t < OFF2 else t
            return (r(t[0]), r(t[1]))
        return [(r(p), r(q), r(h)) for p, q, h in c.prem], tuple(r(u) for u in c.head)

    def decide(self, A, B, want=None):
        O = want if want is not None else self.fresh
        if want is None:
            self.fresh += 1000
        try:
            s = self._solve([("C", (A, (B, O)))], {}, [], 0)
        except Budget:
            return ("unknown", "step budget")
        except RecursionError:
            return ("unknown", "recursion")
        if s is None:
            return ("nofire",)
        out = fresolve(O, s)
        if has_flex(out):
            return ("unknown", "output not determined")
        return ("fires", out, self.maxdepth)

    def _alts(self, kind, t, s):
        out = []
        p, (q, h) = t
        if kind == "S":
            s1 = funify(h, (p, q), s)
            if s1 is not None:
                out.append((s1, []))
        for c in self.clauses:
            prem, head = self._rename(c)
            s1 = funify(t, (head[0], (head[1], head[2])), s)
            if s1 is not None:
                out.append((s1, [("S", (pp, (qq, hh))) for pp, qq, hh in prem]))
        return out

    def _solve(self, goals, s, path, depth):
        self.steps += 1
        if self.steps > self.max_steps:
            raise Budget()
        if depth > self.maxdepth:
            self.maxdepth = depth
        # free premises (complete; removes atoms only)
        goals = list(goals)
        changed = True
        while changed and goals:
            changed = False
            gv = [_fvars(t, s, set()) for _, t in goals]
            for i, (kind, t) in enumerate(goals):
                if kind != "S":
                    continue
                p, (q, h) = t
                hw = _walk(h, s)
                if not (isinstance(hw, int) and hw >= FLEX):
                    continue
                if hw in _fvars((p, q), s, set()):
                    continue
                if any(hw in gv[j] for j in range(len(goals)) if j != i):
                    continue
                s = dict(s)
                s[hw] = (p, q)
                goals.pop(i)
                changed = True
                break
        if not goals:
            return s
        snap = [(k, fresolve(t, s)) for k, t in goals]
        for anc in path:                                # bud rule (statement R)
            if len(anc) <= len(snap) and _embeds(anc, snap, {}, frozenset()):
                self.cuts += 1
                return None
        best, best_alts = None, None
        for i, (kind, t) in enumerate(goals):
            alts = self._alts(kind, t, s)
            if not alts:
                return None
            if best_alts is None or len(alts) < len(best_alts):
                best, best_alts = i, alts
                if len(alts) == 1:
                    break
        rest = goals[:best] + goals[best + 1:]
        path2 = path + [snap]
        for s1, new in best_alts:
            r = self._solve(new + rest, s1, path2, depth + 1)
            if r is not None:
                return r
        return None


def value_at_generic(law, clauses, max_steps=DEFAULT_STEPS, check_functional=True):
    """('true'|'false'|'unknown', details).  The law's variables stand for distinct atoms."""
    x, t = law
    if check_functional:
        ok, msg = check_F(clauses)
        if not ok:
            return "unknown", {"reason": "not functional: " + str(msg)[:60]}
    cl = _norm(clauses)
    nodes = []

    def post(u):
        if isinstance(u, int):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)
    vals, memo = {}, {}
    info = {"fires": 0, "nofire": 0, "steps": 0, "cuts": 0, "maxdepth": 0}

    def val(u):
        return u if isinstance(u, int) else vals[id(u)]
    for i, n in enumerate(nodes):
        A, B = val(n[0]), val(n[1])
        root = i == len(nodes) - 1
        key = (A, B)
        if key in memo and not root:
            vals[id(n)] = memo[key]
            continue
        rf = Refuter(cl, max_steps)
        r = rf.decide(A, B, None)
        info["steps"] += rf.steps
        info["cuts"] += rf.cuts
        info["maxdepth"] = max(info["maxdepth"], rf.maxdepth)
        if r[0] == "unknown":
            info["reason"] = f"product {i + 1} of {len(nodes)}: {r[1]}"
            return "unknown", info
        if r[0] == "fires":
            info["fires"] += 1
            v = r[1]
        else:
            info["nofire"] += 1
            v = (A, B)
        vals[id(n)] = v
        memo[key] = v
        if root:
            info["root"] = "fires" if r[0] == "fires" else "does not fire"
            return ("true" if v == x else "false"), info
    return "unknown", info


# ------------------------------------------------------------------------------------------------------- driver
def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


def _task(item):
    from protected.phase5.terms5 import parse_law
    from p8.serendip10 import parse_clauses
    pid, ol, kind, law_text, prog_text, steps = item
    c0 = time.process_time()
    try:
        v, info = value_at_generic(parse_law(law_text), parse_clauses(prog_text), steps)
    except RecursionError:
        v, info = "unknown", {"reason": "recursion"}
    return {"pid": pid, "ol": ol, "kind": kind, "law": law_text, "value": v, "info": info,
            "secs": round(time.process_time() - c0, 3), "time": now()}


def cmd_run(a):
    from p9 import pool9
    from p9.wrun import load_pairs
    items, d = load_pairs(a.universe, a.set, False)
    if a.limit:
        items = items[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {(r["pid"], r["ol"]) for r in prev if "pid" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "universe": a.universe, "set": a.set, "steps": a.steps,
                                 "pairs": len(items), "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/regress.py", "p9/wcheck.py")}}) + "\n")
    todo = [it + (a.steps,) for it in items if (it[0], it[1]) not in done]
    print(f"{now()} {a.universe}/{a.set}: {len(items)} pairs, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"pid": item[0], "ol": item[1], "kind": item[2], "law": item[3], "value": "unknown",
                   "info": {"reason": "killed" if res.get("killed") else res.get("crashed")}, "secs": a.per_task}
        fh.write(json.dumps(res) + "\n")
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} pairs, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s")
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "pid" in r]
    print(f"file {a.out}: {head.get('universe')}/{head.get('set')}, started {head.get('time')}, steps {head.get('steps')}, "
          f"pairs {len(rows)} of {head.get('pairs')}, regress {str(head.get('sha256', {}).get('p9/regress.py'))[:12]}")
    tab = collections.Counter((r["kind"], r["value"]) for r in rows)
    kinds = sorted({k for k, _ in tab})
    print(f"{'kind':18} {'true':>7} {'false':>7} {'unknown':>8}")
    for k in kinds:
        print(f"{k:18} {tab[(k, 'true')]:7d} {tab[(k, 'false')]:7d} {tab[(k, 'unknown')]:8d}")
    why = collections.Counter(str(r["info"].get("reason", ""))[:34].split(":")[-1].strip() for r in rows if r["value"] == "unknown")
    print("unknown, by reason:", dict(why))
    fl = [r for r in rows if r["value"] == "false"]
    if fl:
        print("false: root does not fire", sum(1 for r in fl if r["info"].get("root") == "does not fire"),
              "| root fires with another output", sum(1 for r in fl if r["info"].get("root") == "fires"),
              "| regress cuts used in", sum(1 for r in fl if r["info"].get("cuts", 0) > 0), "of", len(fl))
    print(f"cpu {sum(r['secs'] for r in rows):.0f} s")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.regress")
    ap.add_argument("cmd", choices=["one", "run", "table"])
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--universe", default="dev")
    ap.add_argument("--set", default="stageC")
    ap.add_argument("--out", default="")
    ap.add_argument("--steps", type=int, default=DEFAULT_STEPS)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=30.0)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd == "one":
        from protected.phase5.terms5 import parse_law
        from p8.serendip10 import parse_clauses
        print(value_at_generic(parse_law(a.rest[1]), parse_clauses(a.rest[0]), a.steps))
    elif a.cmd == "run":
        cmd_run(a)
    else:
        cmd_table(a)


if __name__ == "__main__":
    main()
