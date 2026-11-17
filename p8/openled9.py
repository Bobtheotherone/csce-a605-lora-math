"""Phase 8: the automatic check of every exact-checked system against the whole frozen open list (A6), by normal forms.

A system is a law whose completion by p8.kb9 ends (terminating, confluent rules: a model with two elements, no prover).
An open entry B: x = T_B holds in that model as soon as T_B has the normal form x under the rules (or the mirror image
of T_B has: then B holds in the opposite magma).  This is wider than the instance check of p8.cone9, because it uses
every rule of the completed system, not only the law itself.
Sources of the systems, with their origin (who wrote the law):
  lattice    nodes of the depth-3 lattices over non-target laws and those laws themselves (fixed grammar)
  tiny       every system with at most 4 leaves (enumeration)
  mutate     accepted laws of random-edit runs (runs8/lawgen/*mut*, runs8/ausgen/*mut*)
  lora       accepted laws of adapter runs (the other runs of runs8/lawgen and runs8/ausgen; runs8/tm proposals)
Nothing here reads an answer file: the open sets come from p8.cone9.open_sets() (law texts and ids).
  python -m p8.openled9 scan        -> runs8/tm/open_ledger.json
  python -m p8.openled9 confirm     judge queries (A) and (B) for the entries outside the earlier 50
  python -m p8.openled9 table
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import sys
import time

from protected.phase5.terms5 import parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import kb9
from p8 import saturate8 as S8
from p8 import tm9

OUT = K.LAB / "runs8" / "tm"
_OPEN = {}


def origins() -> dict:
    """law text -> set of origin labels 'class:run'"""
    org = {}

    def add(g, label):
        org.setdefault(g, set()).add(label)
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        if r["alone"] == "saturates":
            add(r["law"], "lattice:pool")
        for n in r["nodes"]:
            if n["status"] == "saturates":
                add(n["G"], "lattice:node")
    for d in ("lawgen", "ausgen"):
        for f in (K.LAB / "runs8" / d).glob("*/certified.json"):
            cls = "mutate" if "mut" in f.parent.name else "lora"
            for a in json.loads(f.read_text())["artifacts"]:
                add(a["G"], f"{cls}:{d}/{f.parent.name}")
        for f in (K.LAB / "runs8" / d).glob("*/austin.json"):
            cls = "mutate" if "mut" in f.parent.name else "lora"
            for g in json.loads(f.read_text())["artifacts"]:
                add(g, f"{cls}:{d}/{f.parent.name}")
    extra = OUT / "accepted_systems.jsonl"                      # exact systems written by tm9 arms (see p8.tm9 harvest)
    if extra.exists():
        for line in extra.read_text().splitlines():
            r = json.loads(line)
            add(r["law"], f"{r['cls']}:tm/{r['run']}")
    tiny = OUT / "tiny.json"
    if tiny.exists():
        for g in json.loads(tiny.read_text())["systems"]:
            add(g, "tiny:enum")
    return org


def _complete(g):
    G = parse_law(g)
    c = kb9.complete([(G[1], G[0])], max_rules=10, max_steps=400, time_limit=5.0)
    return g, ([tm9.eq_text(l, r) for l, r in c["rules"]] if c["ok"] and c["rules"] else None)


def _init():
    for name, ol in cone9.open_sets().items():
        _OPEN[name] = {j: (B[0], B[1], tm9.mirror(B[1])) for j, B in ol.items()}


def _scan(args):
    g, rule_texts = args
    rules = [tm9.rule_of(t) for t in rule_texts]
    out = []
    for name, ol in _OPEN.items():
        for j, (x, Tm, Mm) in ol.items():
            try:
                if kb9.normalise(Tm, rules, 3000) == x:
                    out.append((name, j, "nf"))
                elif kb9.normalise(Mm, rules, 3000) == x:
                    out.append((name, j, "dual:nf"))
            except kb9.Budget:
                pass
    return g, out


def cmd_scan(a):
    org = origins()
    cache_f = OUT / "systems_all.json"
    cache = json.loads(cache_f.read_text()) if cache_f.exists() else {}
    todo = [g for g in org if g not in cache]
    t0 = time.time()
    with mp.Pool(a.workers) as pool:
        for g, rules in pool.imap_unordered(_complete, todo, chunksize=8):
            cache[g] = rules
    cache_f.write_text(json.dumps(cache))
    sysm = {g: r for g, r in cache.items() if r and g in org}
    K.log(f"laws on record {len(org)}; exact systems {len(sysm)} ({len(todo)} completed now, {time.time() - t0:.0f} s)")
    t0 = time.time()
    hits = {}
    with mp.Pool(a.workers, initializer=_init) as pool:
        for g, out in pool.imap_unordered(_scan, sorted(sysm.items()), chunksize=4):
            for name, j, how in out:
                hits.setdefault((name, j), []).append({"G": g, "how": how, "origins": sorted(org[g])})
    secs = time.time() - t0
    prev = {(r["set"], r["open_id"]) for r in json.loads((K.LAB / "runs8" / "cone" / "ledger_confirmed.json").read_text())["rows"]
            if r["certified"]}
    opens = cone9.open_sets()
    rows = []
    for (name, j), hs in sorted(hits.items()):
        classes = sorted({o.split(":")[0] for h in hs for o in h["origins"]})
        per_sys = [sorted({o.split(":")[0] for o in h["origins"]}) for h in hs]
        rows.append({"set": name, "open_id": j, "law": show_law(opens[name][j]), "earlier_50": (name, j) in prev,
                     "classes": classes, "lora_only": all(c == ["lora"] for c in per_sys), "systems": hs})
    (OUT / "open_ledger.json").write_text(json.dumps({"written": K.now(), "systems": len(sysm), "scan_wall_secs": round(secs, 1),
                                                    "rows": rows}, indent=0))
    K.log(f"scan of {len(sysm)} systems against {sum(len(v) for v in opens.values())} open entries: {secs:.0f} s wall")
    return cmd_table(a)


def cmd_table(a):
    lj = json.loads((OUT / "open_ledger.json").read_text())
    rows = lj["rows"]
    new = [r for r in rows if not r["earlier_50"]]
    print(f"written {lj['written']}; exact systems {lj['systems']}; open entries with a system: {len(rows)} "
          f"(hard tier {sum(1 for r in rows if r['set'] == 'hard_all')}, ALPS-open {sum(1 for r in rows if r['set'] == 'open_all')}); "
          f"inside the earlier 50: {len(rows) - len(new)}; outside: {len(new)}")
    by = {}
    for r in new:
        key = "+".join(r["classes"])
        by[key] = by.get(key, 0) + 1
    print("outside the earlier 50, by the classes of the systems that settle the entry:", by)
    print("entries outside the earlier 50 that only adapter-written systems settle:", sum(1 for r in new if r["lora_only"]))
    conf = {}
    cf = OUT / "open_ledger_confirmed.json"
    if cf.exists():
        conf = {(r["set"], r["open_id"]): r for r in json.loads(cf.read_text())["rows"]}
    for r in new:
        c = conf.get((r["set"], r["open_id"]))
        print(f"  {r['set']:<9}{r['open_id']:<7}{'LORA-ONLY ' if r['lora_only'] else '          '}{r['law']:<52} classes {r['classes']}"
              + (f"  judge: {'accepted' if c['certified'] else 'NOT accepted'} ({c['a_status']}/{c['b_status']})" if c else ""))
        for h in r["systems"][:4]:
            print(f"        [{h['how']}] {h['G']}   {', '.join(h['origins'])[:110]}")
    return 0


def cmd_confirm(a):
    """ALPS's two queries for one system per entry outside the earlier 50 (the adapter-written system first)"""
    lj = json.loads((OUT / "open_ledger.json").read_text())
    new = [r for r in lj["rows"] if not r["earlier_50"]]
    items, meta = [], {}
    for n, r in enumerate(new):
        hs = sorted(r["systems"], key=lambda h: (not all(o.startswith("lora") for o in h["origins"]), len(h["G"])))
        h = hs[0]
        G = parse_law(h["G"])
        if h["how"].startswith("dual"):
            G = (G[0], tm9.mirror(G[1]))
        B = parse_law(r["law"])
        items.append((f"c{n}", [G], B))
        meta[f"c{n}"] = (r, h)
    res = S8.check_many(items, OUT / "open_confirm" / "judge.jsonl", a.t, a.workers, False, lambda *x: None, exclude=None)
    rows = []
    for k, (r, h) in meta.items():
        v = res[k]
        rows.append({"set": r["set"], "open_id": r["open_id"], "law": r["law"], "G": h["G"], "how": h["how"],
                     "origins": h["origins"], "certified": v["certified"], "a_status": v["a_status"], "b_status": v["b_status"],
                     "a_secs": v["a_secs"], "b_secs": v["b_secs"], "t": a.t})
    (OUT / "open_ledger_confirmed.json").write_text(json.dumps({"written": K.now(), "rows": rows}, indent=0))
    print(f"judge (A and B, {a.t} s): accepted {sum(1 for r in rows if r['certified'])} of {len(rows)} entries outside the earlier 50")
    return cmd_table(a)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["scan", "confirm", "table"])
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--t", type=float, default=10.0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
