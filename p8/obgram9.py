"""Phase 8: the obstruction grammar, a fixed control for "one rule at a time from the obstruction" (2026-11-17).

For a law L whose exact completion does not end (p8.kb9), the failed completion leaves derived rules d_1 = L, d_2, ...
(each a certified consequence of L).  A CANDIDATE is a one-step generalisation g of one of them:
    'gen'  every occurrence (both sides) of one proper non-variable subterm replaced by a fresh variable
    'lin'  one occurrence, on the left side, of a variable that occurs at least twice replaced by a fresh variable
kept when the result can still be oriented.  g is stronger than what L proves, so it is a conjecture; it is ACCEPTED
when the exact completion of {L, g} ends: the completed system is terminating and confluent, it contains L, and its
normal forms over two constants are a model with two elements, so L has such a model.  No prover is involved.
With d = L this contains the one-step generalisation grammar of the law itself; with d another derived rule it is the
repair "generalise the obstruction".  No learning: this is a control, and on the open laws it is the control that the
adapter of p8.tmopen9 has to beat.  Law texts and ids only (p8.cone9.open_sets()); no answer file is read.
  python -m p8.obgram9 open --limit 240 --minutes 8     a random slice of the open laws -> runs8/obgram/open_<tag>.jsonl
  python -m p8.obgram9 dev --fold 0 --limit 200         the same on the test laws of p8.tm9 (known saturations)
  python -m p8.obgram9 table
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import random
import sys
import time

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import kb9

OUT = K.LAB / "runs8" / "obgram"


def subterms(t, acc):
    if not kb9.is_var(t):
        acc.add(t)
        subterms(t[0], acc)
        subterms(t[1], acc)
    return acc


def replace(t, S, w):
    if t == S:
        return w
    return t if kb9.is_var(t) else (replace(t[0], S, w), replace(t[1], S, w))


def var_positions(t, p=()):
    if kb9.is_var(t):
        yield p, t
    else:
        yield from var_positions(t[0], p + (0,))
        yield from var_positions(t[1], p + (1,))


def gen_eq(l, r, cap: int = 40) -> list:
    """one-step generalisations of the rule l -> r, as oriented pairs (canonical), without the rule itself"""
    fresh = 1 + max(list(kb9.occ(l)) + list(kb9.occ(r)) + [0])
    out, seen = [], {kb9.canon_pair(l, r)}

    def add(l2, r2):
        o = kb9.orient(l2, r2)
        if o is None:
            return
        c = kb9.canon_pair(*o)
        if c not in seen and len(out) < cap:
            seen.add(c)
            out.append(c)
    subs = subterms(l, set()) | subterms(r, set())
    for S in sorted(subs, key=lambda s: (kb9.size(s), str(s))):
        if S == l:
            continue
        add(replace(l, S, fresh), replace(r, S, fresh))
    cnt = dict(kb9.occ(l))
    for v, n in kb9.occ(r).items():
        cnt[v] = cnt.get(v, 0) + n
    for p, v in var_positions(l):
        if cnt.get(v, 0) >= 2:
            add(kb9.put(l, p, fresh), r)
    return out


def text(l, r) -> str:
    return show_law(canon(r, l)) if kb9.is_var(r) else show_law(canon(l, r))


def _one(args):
    tid, law, rule_cap, t_each, law_only = args
    L = parse_law(law)
    t0 = time.perf_counter()
    c = kb9.complete([(L[1], L[0])], max_rules=rule_cap, max_steps=150, time_limit=1.5)
    rec = {"id": tid, "law": law, "why": c["why"], "derived": len(c["rules"]), "candidates": 0, "hit": None}
    if c["ok"] and c["rules"]:
        rec["hit"] = {"kind": "direct", "g": law, "rules": [text(l, r) for l, r in c["rules"]]}
        rec["secs"] = round(time.perf_counter() - t0, 3)
        return rec
    seen = set()
    for k, (l, r) in enumerate(c["rules"][:1] if law_only else c["rules"]):
        for g in gen_eq(l, r):
            if g in seen:
                continue
            seen.add(g)
            rec["candidates"] += 1
            c2 = kb9.complete([g, (L[1], L[0])], max_rules=10, max_steps=200, time_limit=t_each, nf_cap=5000)
            if c2["ok"] and c2["rules"]:
                rec["hit"] = {"kind": "law" if k == 0 else "derived", "from_rule": k, "d": text(l, r), "g": text(*g),
                              "rules": [text(a, b) for a, b in c2["rules"]]}
                rec["secs"] = round(time.perf_counter() - t0, 3)
                return rec
    rec["secs"] = round(time.perf_counter() - t0, 3)
    return rec


def run(tasks, name, a):
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / f"{name}.jsonl"
    done = {json.loads(x)["id"] for x in of.read_text().splitlines()} if of.exists() else set()
    jobs = [(t["id"], t["law"], a.rule_cap, a.t_each, a.law_only) for t in tasks if t["id"] not in done]
    t0 = time.time()
    pool = mp.Pool(a.workers)
    n = 0
    try:
        with of.open("a") as fh:
            for rec in pool.imap_unordered(_one, jobs, chunksize=1):
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
                if rec["hit"]:
                    K.log(f"HIT {rec['id']} [{rec['hit']['kind']}] {rec['law']}  <=  {rec['hit']['g']}")
                if time.time() - t0 > 60 * a.minutes:
                    break
    finally:
        pool.terminate()
    K.log(f"{name}: {n} of {len(jobs)} laws examined in {time.time() - t0:.0f} s")
    return summary(name)


def summary(name):
    recs = [json.loads(x) for x in (OUT / f"{name}.jsonl").read_text().splitlines()]
    hits = [r for r in recs if r["hit"]]
    kinds = {}
    for r in hits:
        kinds[r["hit"]["kind"]] = kinds.get(r["hit"]["kind"], 0) + 1
    secs = sum(r["secs"] for r in recs)
    print(f"{name}: laws {len(recs)}; settled {len(hits)} {kinds}; candidates {sum(r['candidates'] for r in recs)}; "
          f"cpu {secs:.0f} s; settled per 1000 s {1000 * len(hits) / max(secs, 1e-9):.2f}")
    for r in hits[:40]:
        h = r["hit"]
        print(f"   {r['id']:<16}{r['law']:<50} <= [{h['kind']}] {h['g']}" + (f"   (from the derived rule {h['d']})" if h["kind"] == "derived" else ""))
    return 0


def cmd_open(a):
    from p8 import tmopen9
    ts = [r for r in json.loads((tmopen9.OUT / "tasks.json").read_text())["tasks"] if not r["direct_exact"]]
    if a.set != "both":
        ts = [r for r in ts if r["set"] == a.set]
    ts = ts[a.offset:a.offset + a.limit] if a.limit else ts[a.offset:]
    return run(ts, a.name or f"open_{a.set}_{a.offset}", a)


def cmd_dev(a):
    from p8 import tm9
    tm9.TESTSET["name"] = a.testset
    ts = tm9.load_tasks(a.fold, a.limit)
    return run(ts, a.name or f"dev_{a.testset}_f{a.fold}", a)


def cmd_table(a):
    for f in sorted(OUT.glob("*.jsonl")):
        summary(f.stem)
    return 0


def cmd_harvest(a):
    """every hit on an open law: the system goes to the record of accepted systems (class 'grammar'), so that the
    automatic ledger of p8.openled9 checks it against the WHOLE open list (A6); judge queries (A) and (B) for the hit
    itself.  Hits from a derived rule are two-equation systems {law, g}: they are judged here and listed apart."""
    from p8 import saturate8 as S8
    from p8 import tm9
    hits = []
    for f in sorted(OUT.glob("open_*.jsonl")):
        for x in f.read_text().splitlines():
            r = json.loads(x)
            if r["hit"]:
                hits.append((f.stem, r))
    acc = tm9.OUT / "accepted_systems.jsonl"
    have = {json.loads(x)["law"] for x in acc.read_text().splitlines()} if acc.exists() else set()
    items, meta, seen = [], {}, set()
    with acc.open("a") as fh:
        for run_, r in hits:
            h = r["hit"]
            key = (r["id"], h["g"])
            if key in seen:
                continue
            seen.add(key)
            L = parse_law(r["law"])
            if h["kind"] in ("law", "direct"):
                if h["g"] not in have:
                    have.add(h["g"])
                    fh.write(json.dumps({"law": h["g"], "cls": "grammar", "run": run_, "target": r["id"], "written": K.now()}) + "\n")
                E = [parse_law(h["g"])]
            else:
                E = [parse_law(h["g"]), L]
            items.append((f"h{len(items)}", E, L))
            meta[f"h{len(items) - 1}"] = (run_, r)
    res = S8.check_many(items, OUT / "judge" / "hits.jsonl", a.t_judge, a.workers, True, lambda *x: None, exclude=None)
    rows = []
    for k, (run_, r) in meta.items():
        v = res[k]
        rows.append({"run": run_, "id": r["id"], "law": r["law"], "kind": r["hit"]["kind"], "g": r["hit"]["g"],
                     "rules": r["hit"]["rules"], "judge": v["certified"], "a_status": v["a_status"], "b_status": v["b_status"]})
    (OUT / "hits_confirmed.json").write_text(json.dumps({"written": K.now(), "t": a.t_judge, "rows": rows}, indent=0))
    kinds = {}
    for r in rows:
        kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
    print(f"hits on open laws {len(rows)} {kinds}; distinct systems {len({r['g'] for r in rows})}; judge (A and B, {a.t_judge} s) accepts "
          f"{sum(1 for r in rows if r['judge'])}")
    for r in rows:
        print(f"   {r['id']:<16}{r['law']:<50} <= [{r['kind']}] {r['g'][:90]}  judge {r['a_status']}/{r['b_status']}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["open", "dev", "table", "harvest"])
    ap.add_argument("--t-judge", dest="t_judge", type=float, default=10.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--set", default="both", choices=["both", "hard_all", "open_all"])
    ap.add_argument("--testset", default="std", choices=["std", "deep"])
    ap.add_argument("--fold", type=int, default=0)
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int, default=240)
    ap.add_argument("--minutes", type=float, default=8.0)
    ap.add_argument("--rule-cap", dest="rule_cap", type=int, default=6)
    ap.add_argument("--t-each", dest="t_each", type=float, default=0.4)
    ap.add_argument("--law-only", dest="law_only", action="store_true",
                    help="only the one-step generalisations of the law itself (the one-step grammar with the exact checker)")
    ap.add_argument("--name", default="")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
