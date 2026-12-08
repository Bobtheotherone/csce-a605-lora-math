"""p9.conserv: tests of statement C (NOTEBOOK 2026-11-30: a clause model satisfies only the consequences of the
readings of its own clauses; for an accepted mask program of H, Th(M_P) = Cn(H) on laws x = t).

  python -m p9.conserv t1                      same theory for programs that share an oriented home law (main, stored)
  python -m p9.conserv t2 <dev wcheck run>     finite models of the home law against wcheck's verdicts (dev)
  python -m p9.conserv t3 <ledger>             mask shape: the reading of each program with a non-instance entry

Reading of a clause  S(p1,q1,h1) & ... & S(pm,qm,hm) => C(l,r,o):  if every h_i is a variable, the h_i are distinct
and the definitions are acyclic, the clause reads as the law  o = l*r  with each h_i replaced by p_i*q_i and every
pair <a,b> read as a*b ("definitional clause").  Otherwise it reads as a conditional statement and has no law.
Stored files and a few CPU seconds; development or status-level data only.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys
from pathlib import Path

from protected.phase5.terms5 import canon, dual, law_key, parse_law, show_law
from p8.serendip10 import parse_clauses

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3"


def rj(p):
    return [json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip()]


# ------------------------------------------------------------------------------------------- reading of a clause
def _vars(t, acc):
    if isinstance(t, int):
        acc.add(t)
    else:
        _vars(t[0], acc)
        _vars(t[1], acc)
    return acc


def reading(clause):
    """The law (lhs, rhs) a definitional clause reads as, or None if the clause is conditional / not definitional."""
    defs = {}
    for p, q, h in clause.prem:
        if not isinstance(h, int) or h in defs:
            return None
        defs[h] = (p, q)
    done = {}

    def unfold(t, path):
        if isinstance(t, int):
            if t in defs:
                if t in path:
                    raise ValueError("cyclic")
                if t not in done:
                    p, q = defs[t]
                    done[t] = (unfold(p, path | {t}), unfold(q, path | {t}))
                return done[t]
            return t
        return (unfold(t[0], path), unfold(t[1], path))
    try:
        l, r, o = (unfold(u, frozenset()) for u in clause.head)
    except ValueError:
        return None
    if not isinstance(o, int):
        return None
    return canon(o, (l, r))


def program_readings(text):
    """[law or None] per clause"""
    return [reading(c) for c in parse_clauses(text)]


# ------------------------------------------------------------------------------------------------ finite magmas
def magmas(n):
    cells = [(a, b) for a in range(n) for b in range(n)]
    for vals in itertools.product(range(n), repeat=len(cells)):
        yield dict(zip(cells, vals))


def ev(t, env, op):
    if isinstance(t, int):
        return env[t]
    return op[(ev(t[0], env, op), ev(t[1], env, op))]


def holds(law, op, n):
    x, t = law
    vs = sorted(_vars(t, {x}))
    for vals in itertools.product(range(n), repeat=len(vs)):
        env = dict(zip(vs, vals))
        if ev(t, env, op) != env[x]:
            return False
    return True


def models_of(law, sizes=(2, 3)):
    """Nontrivial magmas of the given sizes that satisfy the law (tables as dicts)."""
    out = []
    for n in sizes:
        for op in magmas(n):
            if holds(law, op, n):
                out.append((n, op))
    return out


# ------------------------------------------------------------------------------------------------------- tests
def t1():
    d = D3 / "main"
    P = json.loads((d / "programs.json").read_text())["programs"]
    A = {r["pid"]: r for r in rj(d / "stageA.jsonl")}
    by = collections.defaultdict(list)
    for p in P:
        rd = program_readings(p["text"])
        if len(rd) != 1 or rd[0] is None:
            continue                              # only single definitional clauses: their reading is one law
        lk = law_key(rd[0])
        if lk in p["home_lkeys"] and p["pid"] in A:
            by[lk].append(p["pid"])
    groups = {k: v for k, v in by.items() if len(v) > 1}
    npairs = viol = comp = 0
    ex = []
    for lk, pids in groups.items():
        for a, b in itertools.permutations(pids, 2):
            npairs += 1
            pa = set(A[a]["pass"])
            ok_b = set(A[b]["pass"]) | set(A[b]["unk"])
            comp += len(pa)
            bad = pa - ok_b
            if bad:
                viol += len(bad)
                ex.append((lk, a, b, sorted(bad)[:3]))
    print(f"T1: single definitional programs whose reading is one of their home laws: {sum(len(v) for v in by.values())}"
          f" on {len(by)} oriented home laws; laws with 2 or more such programs: {len(groups)} "
          f"({sum(len(v) for v in groups.values())} programs)")
    print(f"T1: ordered program pairs {npairs}; decided passes compared {comp}; passes of one program definitely "
          f"rejected by the other: {viol}")
    for e in ex[:5]:
        print("   violation:", e)
    same = sum(1 for lk, pids in groups.items() if len({tuple(A[p]["pass"]) for p in pids}) == 1)
    print(f"T1: groups whose programs have exactly the same decided-pass set: {same} of {len(groups)}")


def t2(run):
    d = D3 / "dev"
    U = json.loads((d / "universe.json").read_text())
    P = {p["pid"]: p for p in json.loads((d / "programs.json").read_text())["programs"]}
    old = {(r["pid"], r["ol"]): r for r in rj(d / "stageC.jsonl")}
    new = [r for r in rj(LAB / run) if "pid" in r]
    cache = {}

    def home_models(pid):
        if pid not in cache:
            rd = program_readings(P[pid]["text"])
            law = rd[0] if len(rd) == 1 else None
            cache[pid] = (law, models_of(law) if law is not None else [])
        return cache[pid]
    tab = collections.Counter()
    viol = []
    for r in new:
        if r["kind"] not in ("survivor", "cross"):
            continue
        k = (r["pid"], r["ol"])
        law, mods = home_models(r["pid"])
        if law is None:
            tab[(r["kind"], str(r["accepted"]), "program not a single definitional clause")] += 1
            continue
        L = parse_law(r["law"])
        refuted = any(not holds(L, op, n) for n, op in mods)
        tab[(r["kind"] + ("/inst" if old[k]["accepted"] else ""), str(r["accepted"]),
             "refuted by a finite model of the home law" if refuted else
             ("holds in all %s" % ("finite models (some exist)" if len(mods) > 0 else "0 finite models: no test")))] += 1
        if refuted and r["accepted"] is True:
            viol.append(r)
    nm = collections.Counter(len(home_models(pid)[1]) > 0 for pid in {r["pid"] for r in new if r["kind"] in
                                                                    ("survivor", "cross")})
    print(f"T2: programs in the survivor/cross pairs: with a model of size 2 or 3 of their home law: {nm[True]}, "
          f"without: {nm[False]}")
    print(f"{'kind':16} {'wcheck':>8}  finite models of the home law (sizes 2, 3)                 {'pairs':>6}")
    for key, v in sorted(tab.items()):
        print(f"{key[0]:16} {key[1]:>8}  {key[2]:58} {v:6d}")
    print(f"T2: VIOLATIONS (wcheck accepts, a finite model of the home law refutes): {len(viol)}")
    for r in viol[:5]:
        print("   ", r["pid"], r["law"])


def t3(ledger):
    led = json.loads((LAB / ledger).read_text())
    progs = {}
    for e in led["entries"]:
        if e["instance_of"] is None:
            progs[e["pid"]] = e
    P = {p["pid"]: p for p in json.loads((D3 / "main" / "programs.json").read_text())["programs"]}
    tab = collections.Counter()
    for pid, e in progs.items():
        rd = program_readings(e["program"])
        if len(rd) != 1:
            tab["more than one clause"] += 1
        elif rd[0] is None:
            tab["one clause, conditional (not definitional)"] += 1
        elif law_key(rd[0]) in P[pid]["home_lkeys"]:
            tab["one definitional clause; its reading is a recorded home law"] += 1
        else:
            tab["one definitional clause; its reading is NOT a recorded home law"] += 1
    print(f"T3: programs with a non-instance ledger entry: {len(progs)}")
    for k, v in sorted(tab.items()):
        print(f"   {v:5d}  {k}")
    allp = collections.Counter()
    for p in P.values():
        rd = program_readings(p["text"])
        k = ("more than one clause" if len(rd) != 1 else "one clause, conditional" if rd[0] is None else
             "one definitional clause, reading = a home law" if law_key(rd[0]) in p["home_lkeys"] else
             "one definitional clause, reading is another law")
        allp[k] += 1
    print(f"T3: all {len(P)} programs of D3's main list:", dict(allp))


if __name__ == "__main__":
    if sys.argv[1] == "t1":
        t1()
    elif sys.argv[1] == "t2":
        t2(sys.argv[2])
    elif sys.argv[1] == "t3":
        t3(sys.argv[2])
