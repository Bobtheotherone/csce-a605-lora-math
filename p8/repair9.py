"""Phase 8: completion repair (2026-11-19).  The adapter names the extra rule that makes a law's completion end.

Why.  The open laws have 6 to 9 leaves and their own exact completion (p8.kb9) does not end: it keeps deriving rules
(4,066 of 4,617 stop at the rule limit).  The adapter of p8.tm9 was trained to name a GENERALISATION of the law; on
the open laws the one-step grammar has been through that menu.  What is left is the repair of spec section 4.2 in
rewriting terms (finding A16): the failed completion leaves derived rules d_1 = L, d_2, ... (certified consequences of
L); a REPAIR is an equation g such that the exact completion of {L, g} ends.  The completed system is terminating and
confluent and contains L, so its normal forms over two constants are a model of L with two elements.  g need not
follow from L: it is a conjecture, accepted or rejected exactly, with no prover.

Fixed candidate classes (controls, and sources of certified training rows on development laws):
  law1   one-step generalisations of the law itself (the one-step grammar)
  lgg    the least general generalisation (anti-unification) of two derived rules: the classical repair of a
         diverging completion (the rules d_n, d_n+1 of an infinite family differ in a growing context)
  der1   one-step generalisations of a derived rule (the obstruction grammar of p8.obgram9)
Data (I7: every row exact-checked):
  land   development laws of the open list's population (p8.common.dev_laws, firewall applied): the trace and the
         first repair of each class -> runs8/repair/land_<split>.jsonl
  syn    laws that hold in an exact system on record without being instances of its law (built by rewriting
         BACKWARDS from x), kept when their own completion does not end; target: the smallest rule of the system
         that repairs them -> runs8/repair/syn.jsonl
  rows   training rows and test sets (whole families of systems held out; the 'search' split of the development laws
         held out) -> runs8/repair/rows_<arm>_f<fold>.json, test_f<fold>.json
  run    an adapter proposes k repairs per law; exact check on a pool of workers
  python -m p8.repair9 land --split train --minutes 25 | syn | rows | run ... | table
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
from p8 import obgram9

OUT = K.LAB / "runs8" / "repair"
CHECK_KW = dict(max_rules=10, max_steps=200, nf_cap=5000)
CLASSES = ("lgg", "law1", "der1")
ALPHABET = set("xyzwuvabcdef*()= ;")
HEAD = "The completion of the magma law does not end. Write one more rule so that it ends with a model with two elements.\n"


def text(l, r) -> str:
    return show_law(canon(r, l)) if kb9.is_var(r) else show_law(canon(l, r))


def trace(L, rule_cap: int = 8) -> dict:
    """the law's own exact completion: {"ok", "why", "rules"}; rules[0] is the law, the others are derived"""
    return kb9.complete([(L[1], L[0])], max_rules=rule_cap, max_steps=150, time_limit=1.5)


def lgg(e1, e2):
    """anti-unification of two rules (the same pair of different subterms becomes the same new variable on both sides);
    the oriented canonical pair, or None when it cannot be oriented or is one of the two rules"""
    (l1, r1), (l2, r2) = e1, e2
    fresh = [1 + max(list(kb9.occ(l1)) + list(kb9.occ(r1)) + list(kb9.occ(l2)) + list(kb9.occ(r2)) + [0])]
    table = {}

    def au(a, b):
        if a == b:
            return a
        if not kb9.is_var(a) and not kb9.is_var(b):
            return (au(a[0], b[0]), au(a[1], b[1]))
        k = (a, b)
        if k not in table:
            table[k] = fresh[0]
            fresh[0] += 1
        return table[k]
    l = au(l1, l2)
    r = au(r1, r2)
    o = kb9.orient(l, r)
    if o is None:
        return None
    g = kb9.canon_pair(*o)
    if g == kb9.canon_pair(l1, r1) or g == kb9.canon_pair(l2, r2):
        return None
    return g


def candidates(rules, per_rule: int = 25) -> dict:
    """{class: [g]} oriented canonical pairs, shortest first, no candidate twice inside a class"""
    out = {c: [] for c in CLASSES}
    seen = {c: set() for c in CLASSES}

    def add(c, g):
        if g is not None and g not in seen[c]:
            seen[c].add(g)
            out[c].append(g)
    for i in range(len(rules)):
        for j in range(i + 1, len(rules)):
            add("lgg", lgg(rules[i], rules[j]))
    for k, (l, r) in enumerate(rules[:6]):
        for g in obgram9.gen_eq(l, r, 40)[:40 if k == 0 else per_rule]:
            add("law1" if k == 0 else "der1", g)
    for c in CLASSES:
        out[c].sort(key=lambda g: (kb9.size(g[0]) + kb9.size(g[1]), str(g)))
    return out


DEEP = ("lggd", "lgg2", "lgg1")


def deep_candidates(L, rules8, per: int = 12) -> dict:
    """wider menus around the anti-unification repair (headroom beyond the fixed one-step classes):
      lggd   lgg of two rules of a DEEPER trace (14 rules), without the candidates of the 8-rule trace
      lgg2   lgg of an lgg candidate with a third derived rule
      lgg1   one-step generalisations of an lgg candidate"""
    base = candidates(rules8)["lgg"]
    have = set(base)
    out = {c: [] for c in DEEP}
    seen = {c: set() for c in DEEP}

    def add(c, g):
        if g is not None and g not in have and g not in seen[c]:
            seen[c].add(g)
            out[c].append(g)
    c14 = trace(L, 14)
    for g in candidates(c14["rules"])["lgg"]:
        add("lggd", g)
    for g in base:
        for d in rules8:
            add("lgg2", lgg(g, d))
        for h in obgram9.gen_eq(g[0], g[1], 40)[:per]:
            add("lgg1", h)
    for c in DEEP:
        out[c].sort(key=lambda g: (kb9.size(g[0]) + kb9.size(g[1]), str(g)))
    return out


def _edit(g, rng, extra_terms):
    """one random edit of an oriented equation g = (l, r): the result (canonical, oriented) or None.
      cut    one occurrence of a proper non-variable subterm of l becomes a fresh variable
      all    every occurrence of a proper subterm (both sides) becomes a fresh variable
      ident  two variables become one
      grow   a variable becomes a product of two variables (old or fresh)
      graft  a variable becomes a subterm of the law or of a derived rule"""
    l, r = g
    vs = sorted(set(kb9.occ(l)) | set(kb9.occ(r)))
    fresh = 1 + max(vs + [0])
    kind = rng.choice(("cut", "all", "ident", "grow", "graft"))
    if kind == "cut":
        pos = [p for p, _ in kb9.positions(l) if p]
        if not pos:
            return None, kind
        l2, r2 = kb9.put(l, rng.choice(pos), fresh), r
    elif kind == "all":
        subs = [s for s in obgram9.subterms(l, set()) | obgram9.subterms(r, set()) if s != l]
        if not subs:
            return None, kind
        S = rng.choice(sorted(subs, key=str))
        l2, r2 = obgram9.replace(l, S, fresh), obgram9.replace(r, S, fresh)
    elif kind == "ident":
        if len(vs) < 2:
            return None, kind
        u, v = rng.sample(vs, 2)
        l2, r2 = kb9.subst(l, {v: u}), kb9.subst(r, {v: u})
    elif kind == "grow":
        v = rng.choice(vs)
        pool = vs + [fresh]
        s = {v: (rng.choice(pool), rng.choice(pool))}
        l2, r2 = kb9.subst(l, s), kb9.subst(r, s)
    else:
        if not extra_terms:
            return None, kind
        v = rng.choice(vs)
        T = kb9.shift(rng.choice(extra_terms), fresh + 1)
        l2, r2 = kb9.subst(l, {v: T}), kb9.subst(r, {v: T})
    if kb9.size(l2) + kb9.size(r2) > 60:
        return None, kind
    o = kb9.orient(l2, r2)
    return (kb9.canon_pair(*o) if o else None), kind


BIG_KW = dict(max_rules=25, max_steps=800, nf_cap=8000)


def _explore(args):
    """a development law that no fixed class repairs: (1) random edits (1 or 2) of its lgg / law1 / der1 candidates,
    each checked exactly (0.3 s); edits that land back in a fixed class are not counted; (2) its lgg candidates again
    with larger completion limits (25 rules, 800 steps, 1.5 s)"""
    tid, law, n_cand, seed = args
    rng = random.Random(f"explore|{seed}|{tid}")
    L = parse_law(law)
    t0 = time.perf_counter()
    c = trace(L)
    rec = {"id": tid, "law": law, "tried": 0, "hits": [], "big_tried": 0, "big_hit": None, "by_kind": {}}
    if c["ok"]:
        rec["direct"] = True
        return rec
    menus = candidates(c["rules"])
    inclass = set().union(*[set(v) for v in menus.values()])
    base = menus["lgg"] * 3 + menus["law1"] + menus["der1"][:40]
    terms = sorted({s for (l, r) in c["rules"][:4] for s in obgram9.subterms(l, set()) if kb9.size(s) <= 4}, key=str)
    seen = set(inclass)
    if base:
        for _ in range(n_cand * 3):
            if rec["tried"] >= n_cand or len(rec["hits"]) >= 3:
                break
            g = rng.choice(base)
            g2, kind = _edit(g, rng, terms)
            if g2 is not None and rng.random() < 0.4:
                g2, k2 = _edit(g2, rng, terms)
                kind += "+" + k2
            if g2 is None or g2 in seen:
                continue
            seen.add(g2)
            rec["tried"] += 1
            k0 = kind.split("+")[0]
            st = rec["by_kind"].setdefault(k0, [0, 0])
            st[0] += 1
            rules = repaired(g2, L, 0.3)
            if rules is not None:
                st[1] += 1
                rec["hits"].append({"g": text(*g2), "kind": kind, "rules": [text(a, b) for a, b in rules]})
    t1 = time.perf_counter()
    rec["edit_secs"] = round(t1 - t0, 2)
    for g in menus["lgg"]:
        rec["big_tried"] += 1
        cc = kb9.complete([g, (L[1], L[0])], time_limit=1.5, **BIG_KW)
        if cc["ok"] and cc["rules"]:
            rec["big_hit"] = {"g": text(*g), "rules": len(cc["rules"])}
            break
    rec["big_secs"] = round(time.perf_counter() - t1, 2)
    return rec


def cmd_explore(a):
    """is there anything beyond the fixed classes?  development laws only (land_<set>.jsonl, no class repaired them)"""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    src = [json.loads(x) for x in (OUT / f"land_{a.set}.jsonl").read_text().splitlines()]
    todo = [r for r in src if not r.get("direct") and not any(v["hit"] for v in r.get("classes", {}).values())]
    random.Random("explore").shuffle(todo)
    todo = todo[:a.limit or 200]
    jobs = [(r["id"], r["law"], a.n_cand, a.seed) for r in todo]

    def show(rec):
        if rec["hits"] or rec["big_hit"]:
            K.log(f"BEYOND {rec['id']}: edits {[h['kind'] for h in rec['hits']]} big-limits {'yes' if rec['big_hit'] else 'no'}")
    _pool_run(_explore, jobs, OUT / f"explore_{a.set}.jsonl", a.workers, a.minutes, show)
    return explore_table(a.set)


def explore_table(name):
    recs = [json.loads(x) for x in (OUT / f"explore_{name}.jsonl").read_text().splitlines()]
    recs = [r for r in recs if not r.get("direct")]
    eh = [r for r in recs if r["hits"]]
    bh = [r for r in recs if r["big_hit"]]
    es = sum(r["edit_secs"] for r in recs)
    bs = sum(r["big_secs"] for r in recs)
    kinds = {}
    for r in recs:
        for k, (n, h) in r["by_kind"].items():
            kinds.setdefault(k, [0, 0])
            kinds[k][0] += n
            kinds[k][1] += h
    print(f"explore_{name}: {len(recs)} development laws that no fixed class repairs")
    print(f"  random edits of class candidates: {sum(r['tried'] for r in recs)} tried, laws repaired {len(eh)} ({len(eh) / max(1, len(recs)):.1%}), "
          f"{es:.0f} CPU s, {1000 * len(eh) / max(es, 1e-9):.2f} laws per 1,000 CPU s; tried / repairing edits by kind {kinds}")
    print(f"  lgg candidates with larger limits (25 rules, 1.5 s): laws repaired {len(bh)} ({len(bh) / max(1, len(recs)):.1%}), {bs:.0f} CPU s")
    for r in eh[:12]:
        h = r["hits"][0]
        print(f"   {r['id']:<14}[{h['kind']}] {h['g'][:90]}  ({len(h['rules'])} rules)")
    return 0


# ------------------------------------------------------------------ chains: repairs in several steps (2026-11-19, user's point)
def is_collapse(e) -> bool:
    """an equation that forces every model to be trivial: var = other var, or var = a term without that var"""
    a, b = e
    if kb9.is_var(a) and kb9.is_var(b):
        return a != b
    for u, w in ((a, b), (b, a)):
        if kb9.is_var(u) and u not in kb9.occ(w):
            return True
    return False


def step_check(G, L, t_each: float, kw=None):
    """the completion of L with the added equations G: ('ok', rules) when it ends (a certificate), ('dead', None)
    when it derives a collapse (G is inconsistent with a nontrivial model of L), else ('open', the rules derived so
    far = the trace the next step sees)"""
    c = kb9.complete(list(G) + [(L[1], L[0])], time_limit=t_each, **(kw or CHECK_KW))
    if c["ok"] and c["rules"]:
        return "ok", c["rules"], ""
    if c["why"] == "unorientable equation" and c["obstructions"] and is_collapse(c["obstructions"][-1]):
        return "dead", None, c["why"]
    return "open", c["rules"], c["why"]


def menu(rules, n_der: int = 20) -> list:
    m = candidates(rules)
    return list(dict.fromkeys(m["lgg"] + m["law1"] + m["der1"][:n_der]))


def _chain(args):
    """beam search over chains of added rules, every step from the fixed classes applied to the CURRENT trace (the
    rules derived by the failed completion of the law with the rules added so far).  States whose completion
    collapses are dead; the others are kept, the least explosive first (smallest total size of the derived rules)."""
    tid, law, beam, depth, t_each = args
    L = parse_law(law)
    t0 = time.perf_counter()
    c = trace(L)
    rec = {"id": tid, "law": law, "checks": 0, "dead": 0, "hit": None, "levels": []}
    if c["ok"]:
        rec["direct"] = True
        return rec
    states, seen = [((), c["rules"])], set()
    for d in range(1, depth + 1):
        nxt, n_open = [], 0
        for G, rules in states:
            for g in menu(rules):
                key = frozenset(G + (g,))
                if g in G or key in seen:
                    continue
                seen.add(key)
                rec["checks"] += 1
                st, rs, why = step_check(G + (g,), L, t_each)
                if st == "ok":
                    rec["hit"] = {"depth": d, "chain": [text(*x) for x in G + (g,)], "rules": [text(a, b) for a, b in rs]}
                    if d > 1:
                        rec["hit"]["last_alone"] = repaired(g, L, t_each) is not None
                    rec["secs"] = round(time.perf_counter() - t0, 2)
                    return rec
                if st == "dead":
                    rec["dead"] += 1
                    continue
                n_open += 1
                # a state stuck on an equation it cannot orient comes after one that is still deriving rules
                nxt.append((G + (g,), rs, (why == "unorientable equation", sum(kb9.size(a) + kb9.size(b) for a, b in rs[:8]))))
        rec["levels"].append({"depth": d, "open": n_open})
        nxt.sort(key=lambda z: z[2])
        states = [(G, rs) for G, rs, _ in nxt[:beam]]
        if not states:
            break
    rec["secs"] = round(time.perf_counter() - t0, 2)
    return rec


def cmd_chain(a):
    """do repairs in several steps exist where one step fails?  development laws that no single fixed-class rule repairs"""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    src = [json.loads(x) for x in (OUT / f"land_{a.set}.jsonl").read_text().splitlines()]
    todo = [r for r in src if not r.get("direct") and not any(v["hit"] for v in r.get("classes", {}).values())]
    random.Random("chain").shuffle(todo)
    todo = todo[:a.limit or 200]
    jobs = [(r["id"], r["law"], a.beam, a.depth, a.t_each) for r in todo]

    def show(rec):
        if rec["hit"]:
            h = rec["hit"]
            K.log(f"CHAIN {rec['id']} depth {h['depth']}{' (last rule alone also repairs)' if h.get('last_alone') else ''}: {' | '.join(h['chain'])[:160]}")
    _pool_run(_chain, jobs, OUT / f"chain_{a.set}.jsonl", a.workers, a.minutes, show)
    return chain_table(a.set)


def chain_table(name):
    recs = [r for r in (json.loads(x) for x in (OUT / f"chain_{name}.jsonl").read_text().splitlines()) if not r.get("direct")]
    hits = [r for r in recs if r["hit"]]
    by = {}
    for r in hits:
        k = f"depth {r['hit']['depth']}" + (" (last rule alone suffices)" if r["hit"].get("last_alone") else "")
        by[k] = by.get(k, 0) + 1
    secs = sum(r["secs"] for r in recs)
    print(f"chain_{name}: {len(recs)} development laws that no single fixed-class rule repairs; repaired by a chain {len(hits)} "
          f"({len(hits) / max(1, len(recs)):.1%}) {by}; checks {sum(r['checks'] for r in recs)}, dead states {sum(r['dead'] for r in recs)}; "
          f"{secs:.0f} CPU s, {1000 * len(hits) / max(secs, 1e-9):.2f} laws per 1,000 CPU s")
    for r in hits[:15]:
        print(f"   {r['id']:<14}depth {r['hit']['depth']}: {' | '.join(r['hit']['chain'])[:150]}  ({len(r['hit']['rules'])} rules)")
    return 0


def repaired(g, L, t_each: float):
    """the completed system of {L, g} (list of rules) when the exact completion ends, else None"""
    c = kb9.complete([g, (L[1], L[0])], time_limit=t_each, **CHECK_KW)
    return c["rules"] if c["ok"] and c["rules"] else None


def _land(args):
    tid, law, t_each, per_rule = args[:4]
    only = args[4] if len(args) > 4 else None
    L = parse_law(law)
    t0 = time.perf_counter()
    c = trace(L)
    rec = {"id": tid, "law": law, "leaves": kb9.size(L[1]), "why": c["why"], "derived": [text(l, r) for l, r in c["rules"]],
           "trace_secs": round(time.perf_counter() - t0, 4), "classes": {}}
    if c["ok"]:
        rec["direct"] = True
        return rec
    cache = {}
    menus = candidates(c["rules"], per_rule)
    if only and any(x in DEEP for x in only):
        menus.update(deep_candidates(L, c["rules"]))
    for cls, gs in menus.items():
        if only and cls not in only:
            continue
        t1 = time.perf_counter()
        hit, tried = None, 0
        for g in gs:
            tried += 1
            if g not in cache:
                cache[g] = repaired(g, L, t_each)
            if cache[g] is not None:
                hit = {"g": text(*g), "rules": [text(a, b) for a, b in cache[g]]}
                break
        rec["classes"][cls] = {"candidates": len(gs), "tried": tried, "secs": round(time.perf_counter() - t1, 3), "hit": hit}
    return rec


def _pool_run(fn, jobs, of, workers, minutes, show):
    done = {json.loads(x)["id"] for x in of.read_text().splitlines()} if of.exists() else set()
    jobs = [j for j in jobs if j[0] not in done]
    K.log(f"{of.name}: {len(jobs)} to do, {len(done)} done before")
    t0 = time.time()
    pool = mp.Pool(workers)
    n = 0
    try:
        with of.open("a") as fh:
            for rec in pool.imap_unordered(fn, jobs, chunksize=1):
                if rec is None:
                    continue
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
                show(rec)
                if time.time() - t0 > 60 * minutes:
                    K.log("time box reached")
                    break
    finally:
        pool.terminate()
    K.log(f"{of.name}: {n} written in {time.time() - t0:.0f} s")


def cmd_land(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    if a.set == "syn":
        name = f"syn_f{a.fold}"
        pairs = [(r["id"], r["law"]) for r in json.loads((OUT / f"test_syn_f{a.fold}.json").read_text())]
    elif a.set == "open":
        # CONTROL on the open laws (law texts and ids only, the targets of p8.tmopen9): fixed classes, no learning
        name = "open"
        pairs = [(r["id"], r["law"]) for r in json.loads((K.LAB / "runs8" / "tmopen" / "tasks.json").read_text())["tasks"]
                 if not r["direct_exact"]]
    elif a.set.endswith(".json"):
        name = a.name or a.set.replace("\\", "/").split("/")[-1][:-5]
        pairs = [(r["id"], r["law"]) for r in json.loads(open(a.set).read())]
    else:
        name = a.set
        laws = [t for _, t in K.dev_laws(a.set)]
        random.Random(f"land|{a.set}").shuffle(laws)
        pairs = [(f"{a.set}:{i}", t) for i, t in enumerate(laws)]
    if a.limit:
        pairs = pairs[:a.limit]
    only = tuple(a.classes.split(",")) if a.classes else None
    if a.tag:
        name += "_" + a.tag
    if a.skip:                                   # laws that a land file on record already repairs are left out
        done_ok = {r["id"] for r in (json.loads(x) for x in (OUT / f"land_{a.skip}.jsonl").read_text().splitlines())
                   if r.get("direct") or any(v["hit"] for v in r.get("classes", {}).values())}
        pairs = [p for p in pairs if p[0] not in done_ok]
    jobs = [(i, t, a.t_each, a.per_rule, only) for i, t in pairs]

    def show(rec):
        hs = [c for c, v in rec["classes"].items() if v["hit"]]
        if hs:
            K.log(f"REPAIR {rec['id']} {hs}")
    _pool_run(_land, jobs, OUT / f"land_{name}.jsonl", a.workers, a.minutes, show)
    return land_table(name)


def land_table(split):
    f = OUT / f"land_{split}.jsonl"
    if not f.exists():
        return 0
    recs = [json.loads(x) for x in f.read_text().splitlines()]
    div = [r for r in recs if not r.get("direct")]
    why = {}
    for r in div:
        why[r["why"]] = why.get(r["why"], 0) + 1
    print(f"land_{split}: laws {len(recs)}; own completion ends {len(recs) - len(div)}; does not end {len(div)} {why}")
    print(f"  {'class':<8}{'laws hit':>9}{'share':>8}{'cand/law':>10}{'tried/law':>10}{'cpu s':>9}{'hits per 1000 s':>17}")
    anyhit = set()
    present = [c for c in CLASSES + DEEP if any(c in r["classes"] for r in div)]
    for c in present:
        rs = [r["classes"][c] for r in div if c in r["classes"]]
        h = sum(1 for v in rs if v["hit"])
        secs = sum(v["secs"] for v in rs)
        anyhit |= {r["id"] for r in div if r["classes"].get(c, {}).get("hit")}
        print(f"  {c:<8}{h:>9}{h / max(1, len(rs)):>8.1%}{sum(v['candidates'] for v in rs) / max(1, len(rs)):>10.1f}"
              f"{sum(v['tried'] for v in rs) / max(1, len(rs)):>10.1f}{secs:>9.0f}{1000 * h / max(secs, 1e-9):>17.2f}")
    only = {c: sum(1 for r in div if r["classes"].get(c, {}).get("hit") and not any(r["classes"].get(d, {}).get("hit") for d in present if d != c))
            for c in present}
    print(f"  laws repaired by some class: {len(anyhit)} of {len(div)} ({len(anyhit) / max(1, len(div)):.1%}); by one class only: {only}")
    return 0


def cmd_table(a):
    for f in sorted(OUT.glob("land_*.jsonl")):
        land_table(f.stem[5:])
    return 0


# ------------------------------------------------------------------ syn: laws of an exact system, built by rewriting backwards
def all_positions(t, p=()):
    yield p, t
    if not kb9.is_var(t):
        yield from all_positions(t[0], p + (0,))
        yield from all_positions(t[1], p + (1,))


def backward(Tm, rules, rng, max_leaves: int):
    """one backward rewrite step: a subterm s = r sigma becomes l sigma (so the new term rewrites to the old one in one
    step).  Variables of l that r does not bind get a variable of the term, a new variable, or a product of two."""
    pos = list(all_positions(Tm))
    vs = sorted(kb9.occ(Tm))
    k = 1 + max(vs)
    for _ in range(12):
        p, s = rng.choice(pos)
        l, r = rng.choice(rules)
        l, r = kb9.shift(l, k), kb9.shift(r, k)
        sg = {}
        if not kb9.match(r, s, sg):
            continue
        new = k
        for v in sorted(kb9.occ(l)):
            if v in sg:
                continue
            u = rng.random()
            if u < 0.6:
                sg[v] = rng.choice(vs)
            elif u < 0.85:
                sg[v] = new
                new += 1
            else:
                sg[v] = (rng.choice(vs), rng.choice(vs))
        out = kb9.put(Tm, p, kb9.subst(l, sg))
        if kb9.size(out) <= max_leaves:
            return out
    return None


_SYN = {}


def _init_syn():
    from p8 import tm9
    _SYN["sy"] = {g: [tm9.rule_of(t) for t in rules] for g, rules in tm9.systems().items()}


def _syn(args):
    """one task: a law that holds in the system of g (built by `depth` backward steps from x; depth 0: a derived rule
    of the system taken as a law), is not an instance of g, has 6 to max_leaves leaves, is in no firewall class, and
    whose own completion does not end; target: the smallest rule of the system whose completion with the law ends."""
    from p8 import cone9
    from p8 import finmodel
    from p8 import saturate8 as S8
    jid, g, depth, seed, max_leaves = args
    rules = [r for r in _SYN["sy"][g] if r is not None]
    G = parse_law(g)
    rng = random.Random(f"syn|{g}|{depth}|{seed}")
    lawlike = [(l, r) for l, r in rules[1:] if kb9.is_var(r) and 6 <= kb9.size(l) <= max_leaves]
    for _ in range(6):
        if depth == 0:
            if seed >= len(lawlike):
                return None
            l, r = lawlike[seed]
            L = canon(r, l)
        else:
            Tm = 0
            for _ in range(depth):
                Tm = backward(Tm, rules, rng, max_leaves)
                if Tm is None:
                    break
            if Tm is None or kb9.is_var(Tm):
                continue
            L = canon(0, Tm)
        n = kb9.size(L[1])
        if n < 6 or len(kb9.occ(L[1])) > 6 or L == G or cone9.instance_of(L, G) or S8.dev_excluded([L]):
            if depth == 0:
                return None
            continue
        if finmodel.exhaustive(L, 2):                    # a model with two elements: not like the open population
            if depth == 0:
                return None
            continue
        c = trace(L)
        if c["ok"] or len(c["rules"]) < 2 or finmodel.exhaustive(L, 3):
            if depth == 0:
                return None
            continue
        me = kb9.canon_pair(L[1], L[0])
        tgt = None
        for l, r in sorted(rules, key=lambda e: (kb9.size(e[0]) + kb9.size(e[1]), str(e))):
            if kb9.canon_pair(l, r) == me:
                continue
            if repaired((l, r), L, 1.0) is not None:
                tgt = (l, r)
                break
        if tgt is None:
            if depth == 0:
                return None
            continue
        fin = 0
        return {"id": jid, "law": show_law(L), "from": g, "depth": depth, "leaves": n, "why": c["why"],
                "derived": [text(a, b) for a, b in c["rules"]], "target": text(*tgt), "target_is_law": kb9.canon_pair(*tgt) == kb9.canon_pair(G[1], G[0]),
                "fin": fin}
    return None


def cmd_syn(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    from p8 import tm9
    OUT.mkdir(parents=True, exist_ok=True)
    sy = tm9.systems()
    jobs = []
    for g in sorted(sy):
        if len(sy[g]) < 1:
            continue
        for depth in (0, 2, 3, 4):
            for s in range(a.per if depth else 8):
                jobs.append((f"S{len(jobs):06d}", g, depth, s, a.max_leaves))
    random.Random("syn").shuffle(jobs)
    of = OUT / "syn_raw.jsonl"
    done = {json.loads(x)["id"] for x in of.read_text().splitlines()} if of.exists() else set()
    jobs = [j for j in jobs if j[0] not in done]
    K.log(f"syn: {len(jobs)} draws to do")
    t0 = time.time()
    n = 0
    with mp.Pool(a.workers, initializer=_init_syn) as pool, of.open("a") as fh:
        for rec in pool.imap_unordered(_syn, jobs, chunksize=4):
            if rec:
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
            if time.time() - t0 > 60 * a.minutes:
                K.log("time box reached")
                pool.terminate()
                break
    K.log(f"syn: {n} tasks written in {time.time() - t0:.0f} s")
    return syn_finish(a)


def syn_finish(a):
    """distinct laws, families and folds of p8.tm9, the free ledger step (a system of another fold or a tiny system
    already settles the law) -> runs8/repair/syn.json"""
    from p8 import tm9
    fj = json.loads((tm9.OUT / "families.json").read_text())
    fam, fold = fj["family"], fj["fold"]
    folds = 1 + max(fold.values())
    seen, tasks = set(), []
    for x in (OUT / "syn_raw.jsonl").read_text().splitlines():
        r = json.loads(x)
        if r["law"] in seen:
            continue
        seen.add(r["law"])
        r["family"] = fam[r["from"]]
        r["fold"] = fold[r["family"]]
        tasks.append(r)
    tasks.sort(key=lambda r: r["id"])
    t0 = time.time()
    with mp.Pool(a.workers, initializer=tm9._init_ledger, initargs=(folds,)) as pool:
        led = dict(pool.imap_unordered(tm9._ledger, [(r["law"], r["fold"]) for r in tasks], chunksize=16))
    for r in tasks:
        r["ledger"] = led[r["law"]]
    (OUT / "syn.json").write_text(json.dumps({"written": K.now(), "tasks": tasks, "ledger_wall_secs": round(time.time() - t0, 1)}))
    cnt = lambda key: dict(sorted({k: sum(1 for r in tasks if key(r) == k) for k in {key(r) for r in tasks}}.items()))
    print(f"syn tasks {len(tasks)} from {len({r['from'] for r in tasks})} systems, {len({r['family'] for r in tasks})} families; "
          f"distinct targets {len({r['target'] for r in tasks})}")
    print("  by depth", cnt(lambda r: r["depth"]), "| by leaves", cnt(lambda r: r["leaves"]), "| by fold", cnt(lambda r: r["fold"]))
    print("  smallest finite model", cnt(lambda r: r["fin"]), "(0: none up to size 3) | target is the system's law", cnt(lambda r: r["target_is_law"]),
          "| settled by the ledger", cnt(lambda r: r["ledger"]), "| own completion", cnt(lambda r: r["why"]))
    return 0


# ------------------------------------------------------------------ pool: more development laws of the open list's population
def _pool(args):
    """keep a law when it is in no firewall class and has no model of size 2 or 3"""
    from p8 import finmodel
    from protected.phase5.finite5 import first_model
    key, law = args
    L = parse_law(law)
    if finmodel.is_excluded(L) or first_model(L, 3) is not None:
        return None
    return key, law


def cmd_pool(a):
    """ALPS-style extensions (one occurrence of a variable v becomes v*w or w*v; protected.phase5.pools5) of the
    order-7 development laws with status MODEL or HARD: order-8 laws (9 leaves), the size of half of the open list.
    Kept: the split of the law's own class key equals --split, no firewall class, no model up to size 3."""
    from protected.phase5.pools5 import extensions, split_of
    from protected.phase5.terms5 import x_isolated
    OUT.mkdir(parents=True, exist_ok=True)
    have = set()
    parents = []
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads((K.LAB / p).read_text())["laws"]:
            have.add(r["key"])
            if r["order"] == 7 and r["status"] in ("MODEL", "HARD"):
                parents.append(parse_law(r["law"]))
    kids = {}
    for P in parents:
        for k, l in extensions(P).items():
            if k not in have and x_isolated(l) and split_of(k) == a.split:
                kids[k] = show_law(l)
    items = sorted(kids.items())
    random.Random("pool8").shuffle(items)
    if a.limit:
        items = items[:a.limit]
    K.log(f"parents {len(parents)}; extensions in split {a.split}: {len(kids)}; screening {len(items)}")
    t0 = time.time()
    with mp.Pool(a.workers) as pool:
        kept = [r for r in pool.imap_unordered(_pool, items, chunksize=64) if r]
    kept.sort()
    random.Random("pool8|order").shuffle(kept)
    out = [{"id": f"p8{a.split[0]}:{i}", "law": law, "key": k} for i, (k, law) in enumerate(kept)]
    (OUT / f"pool8_{a.split}.json").write_text(json.dumps(out))
    K.log(f"kept {len(out)} laws (no firewall class, no model up to size 3) in {time.time() - t0:.0f} s -> pool8_{a.split}.json")
    return 0


# ------------------------------------------------------------------ rows and test sets
def derived_text(derived, budget: int = 240, each: int = 90) -> list:
    """the derived rules shown to the adapter: in the order of the completion, without the law, short ones only"""
    out = []
    for d in derived[1:]:
        if len(d) > each:
            continue
        if len(" ; ".join(out + [d])) > budget:
            break
        out.append(d)
    return out


def prompt(arm: str, law: str, derived: list) -> str:
    s = HEAD + f"Law: {law}\n"
    ds = derived_text(derived) if arm == "trace" else []
    if ds:
        s += "Derived rules: " + " ; ".join(ds) + "\n"
    return s + "Rule:"


def syn_tasks() -> list:
    return json.loads((OUT / "syn.json").read_text())["tasks"]


def real_rows(split: str = "train") -> list:
    """certified repairs of development laws found by the fixed classes: (law, trace) -> g, one row per distinct g"""
    f = OUT / f"land_{split}.jsonl"
    out = []
    if not f.exists():
        return out
    for x in f.read_text().splitlines():
        r = json.loads(x)
        gs = []
        for c in CLASSES:
            h = r.get("classes", {}).get(c, {}).get("hit")
            if h and h["g"] not in gs:
                gs.append(h["g"])
        for g in gs:
            out.append({"id": r["id"], "law": r["law"], "derived": r["derived"], "target": g})
    return out


def cmd_rows(a):
    tasks = syn_tasks()
    if a.austin:
        tasks = [r for r in tasks if r["fin"] == 0]
    real = real_rows("train")
    for f in range(a.folds):
        tr = [r for r in tasks if r["fold"] != f]
        random.Random(f"rows|{f}").shuffle(tr)
        per, kept = {}, []
        for r in tr:
            if per.get(r["target"], 0) < a.cap_target:
                per[r["target"]] = per.get(r["target"], 0) + 1
                kept.append(r)
        te = [r for r in tasks if r["fold"] == f and not r["ledger"]]
        random.Random(f"test|{f}").shuffle(te)
        per_t, test = {}, []
        for r in te:
            if per_t.get(r["target"], 0) < a.cap_test:
                per_t[r["target"]] = per_t.get(r["target"], 0) + 1
                test.append(r)
        (OUT / f"test_syn_f{f}.json").write_text(json.dumps(test))
        for arm in ("trace", "facts"):
            rows = [{"prompt": prompt(arm, r["law"], r["derived"]), "target": r["target"], "law": r["id"]} for r in kept]
            rows += [{"prompt": prompt(arm, r["law"], r["derived"]), "target": r["target"], "law": "R:" + r["id"]} for r in real] * a.real_weight
            random.Random(f"{f}|{arm}").shuffle(rows)
            (OUT / f"rows_{arm}_f{f}.json").write_text(json.dumps(rows))
            (OUT / f"rows_{arm}_dev_f{f}.json").write_text(json.dumps(rows[:120]))
        print(f"fold {f}: training rows {len(kept)} synthetic ({len(per)} targets) + {len(real)} certified repairs of development laws x {a.real_weight}; "
              f"test laws {len(test)} ({len(per_t)} targets; by depth "
              f"{dict(sorted({d: sum(1 for r in test if r['depth'] == d) for d in {r['depth'] for r in test}}.items()))})")
    return 0


def mirror(t):
    return t if kb9.is_var(t) else (mirror(t[1]), mirror(t[0]))


def mirror_text(s: str) -> str:
    a, b = parse_law(s)
    o = kb9.orient(a, b) or (a, b)
    return text(mirror(o[0]), mirror(o[1]))


def repairs_of(names) -> list:
    """certified repairs on record: [{id, law, derived, g, kind}] with kind 'law' (g is a one-step generalisation of
    the law itself, the class the one-step grammar walks) or 'family' (anything else: a generalised derived rule)"""
    out = []
    for name in names:
        f = OUT / f"land_{name}.jsonl"
        if not f.exists():
            continue
        for x in f.read_text().splitlines():
            r = json.loads(x)
            if r.get("direct"):
                continue
            gs = list(dict.fromkeys(v["hit"]["g"] for v in r["classes"].values() if v["hit"]))
            if not gs:
                continue
            L = parse_law(r["law"])
            one = {text(*g) for g in obgram9.gen_eq(L[1], L[0], 400)}
            for g in gs:
                out.append({"id": r["id"], "law": r["law"], "derived": r["derived"], "g": g, "kind": "law" if g in one else "family"})
    return out


def cmd_rows2(a):
    """training rows from certified repairs of development laws (no synthetic tasks): each repair and its mirror image;
    a tenth of the repaired laws (by id) held out as the in-distribution test; family repairs repeated --family-weight
    times, law repairs capped at --law-cap times the family rows"""
    reps = repairs_of(a.src.split(","))
    held = lambda i: int(__import__("hashlib").sha256(("held|" + i).encode()).hexdigest(), 16) % 10 == 0
    test_ids = sorted({r["id"] for r in reps if held(r["id"])})
    tr = [r for r in reps if not held(r["id"])]
    fam = [r for r in tr if r["kind"] == "family"]
    law = [r for r in tr if r["kind"] == "law"]
    random.Random("rows2").shuffle(law)
    law = law[:max(200, a.law_cap * max(1, len(fam)) * a.family_weight)]
    seen, test = set(), []
    for r in reps:
        if r["id"] in test_ids and r["id"] not in seen:
            seen.add(r["id"])
            test.append({"id": r["id"], "law": r["law"], "derived": r["derived"],
                         "kinds": sorted({q["kind"] for q in reps if q["id"] == r["id"]}), "target": r["g"]})
    (OUT / "test_held.json").write_text(json.dumps(test))
    for arm in ("trace", "facts"):
        rows = []
        for r, w in [(r, a.family_weight) for r in fam] + [(r, 1) for r in law]:
            pair = [(r["law"], r["derived"], r["g"])]
            try:
                pair.append((mirror_text(r["law"]), [mirror_text(d) for d in r["derived"]], mirror_text(r["g"])))
            except Exception:
                pass
            for lw, dv, g in pair:
                rows += [{"prompt": prompt(arm, lw, dv), "target": g, "law": r["kind"][0] + ":" + r["id"]}] * w
        random.Random(f"rows2|{arm}").shuffle(rows)
        (OUT / f"rows2_{arm}.json").write_text(json.dumps(rows))
        (OUT / f"rows2_{arm}_dev.json").write_text(json.dumps(rows[:120]))
    print(f"certified repairs {len(reps)} on {len({r['id'] for r in reps})} laws: family {sum(1 for r in reps if r['kind'] == 'family')}, "
          f"law {sum(1 for r in reps if r['kind'] == 'law')}; held out {len(test)} laws "
          f"({sum(1 for t in test if 'family' in t['kinds'])} with a family repair); training: family {len(fam)} x {a.family_weight}, law {len(law)}, "
          f"with mirror images {len(rows)} rows per arm")
    return 0


# ------------------------------------------------------------------ run: the adapter proposes repairs, exact check
def parse_eqs(s: str):
    eqs = []
    for part in s.strip().split("\n")[0].split(";"):
        part = part.strip()
        if not part:
            continue
        try:
            e = parse_law(part)
        except Exception:
            break
        eqs.append(e)
    return eqs[:3] or None


def _check(args):
    """(key, proposal text, law text, seconds per completion) -> (key, how, rules, seconds)"""
    key, s, law, t_each = args
    t0 = time.perf_counter()
    how, rules = "", None
    try:
        E = parse_eqs(s)
        L = parse_law(law)
        if E:
            for tag, Es in (("all", E), ("first", E[:1])) if len(E) > 1 else (("all", E),):
                c = kb9.complete(list(Es) + [(L[1], L[0])], time_limit=t_each, **CHECK_KW)
                if c["ok"] and c["rules"]:
                    how, rules = tag, [text(l, r) for l, r in c["rules"]]
                    break
    except RecursionError:
        pass
    return key, how, rules, time.perf_counter() - t0


check_text = _check          # name used by p8.strix_q35 --task repair


def _check_chain(args):
    """David's loop with two proposers (2026-11-19): the LoRA writes the first repair g1; when the completion of
    law + g1 neither ends nor collapses, the fixed classes (anti-unification lgg, law1, der1) are applied to the NEW
    trace and each candidate g2 is checked exactly.  (key, text, law, t_each, chain_secs) -> (key, how, rules, secs);
    how: 'all' / 'first' (the LoRA's rule alone), 'lora+<class>|<g2>' (two steps), '' (nothing certified)."""
    key, s, law, t_each, chain_secs = args
    t0 = time.perf_counter()
    try:
        L = parse_law(law)
        E = parse_eqs(s)
        if not E:
            return key, "", None, time.perf_counter() - t0
        st, rs, why = step_check(E, L, t_each)
        if st == "ok":
            return key, "all", [text(a, b) for a, b in rs], time.perf_counter() - t0
        if len(E) > 1:
            st1, rs1, _ = step_check(E[:1], L, t_each)
            if st1 == "ok":
                return key, "first", [text(a, b) for a, b in rs1], time.perf_counter() - t0
        if st != "open" or not rs:
            return key, "", None, time.perf_counter() - t0
        m = candidates(rs)
        for cls in ("lgg", "law1", "der1"):
            for g in m[cls][:40 if cls != "der1" else 20]:
                if time.perf_counter() - t0 > chain_secs:
                    return key, "", None, time.perf_counter() - t0
                st2, rs2, _ = step_check(list(E) + [g], L, 0.3)
                if st2 == "ok":
                    return key, f"lora+{cls}|{text(*g)}", [text(a, b) for a, b in rs2], time.perf_counter() - t0
    except RecursionError:
        pass
    return key, "", None, time.perf_counter() - t0


check_chain_text = _check_chain

WEAKEN = ("ident", "grow", "graft")        # edits that give an INSTANCE of a rule: a weaker conjecture


def _check_seed(args):
    """The LoRA's rule seeds a search on the CPU (run 9).  A rule that collapses the theory is a certified failure; by
    the cone lemma every generalisation of it collapses too, so only its INSTANCES are tried (identify two
    variables, grow a variable into a product, graft a subterm of the trace).  Every state that stays open (the
    LoRA's rule, or a surviving instance) gets the fixed repair classes on its NEW trace and random edits of them.
    (key, text, law, t_each, budget) -> (key, how, rules, secs)."""
    key, s, law, t_each, budget = args
    t0 = time.perf_counter()
    left = lambda: budget - (time.perf_counter() - t0)
    try:
        L = parse_law(law)
        E = parse_eqs(s)
        if not E:
            return key, "", None, time.perf_counter() - t0
        st, rs, why = step_check(E, L, t_each)
        if st == "ok":
            return key, "all", [text(a, b) for a, b in rs], time.perf_counter() - t0
        rng = random.Random(f"seed|{key}|{s}")
        o = kb9.orient(*E[0])
        g0 = kb9.canon_pair(*o) if o else None
        states = []
        if st == "open" and rs:
            states.append((list(E), rs, 0))
        if g0 is not None and (st == "dead" or not states):
            c = trace(L)
            terms = sorted({t for (l, r) in c["rules"][:4] for t in obgram9.subterms(l, set()) if kb9.size(t) <= 4}, key=str)
            seen = {g0}
            tries = 0
            while left() > budget * 0.6 and tries < 400 and len(states) < 6:
                tries += 1
                h = g0
                for _ in range(rng.choice((1, 1, 2))):
                    h2, _k = _edit(h, rng, terms)
                    if _k not in WEAKEN:
                        continue
                    h = h2 if h2 is not None else h
                if h is None or h in seen:
                    continue
                seen.add(h)
                st2, rs2, _ = step_check([h], L, 0.3)
                if st2 == "ok":
                    return key, f"lora-weakened|{text(*h)}", [text(a, b) for a, b in rs2], time.perf_counter() - t0
                if st2 == "open" and rs2:
                    states.append(([h], rs2, 1))
        states.sort(key=lambda z: sum(kb9.size(a) + kb9.size(b) for a, b in z[1][:8]))
        for G, rules, weak in states[:6]:
            m = candidates(rules)
            menu_ = m["lgg"] + m["law1"] + m["der1"][:20]
            for cls_, g in [("lgg", g) for g in m["lgg"]] + [("law1", g) for g in m["law1"]] + [("der1", g) for g in m["der1"][:20]]:
                if left() <= 0:
                    return key, "", None, time.perf_counter() - t0
                st3, rs3, _ = step_check(G + [g], L, 0.3)
                if st3 == "ok":
                    tag = "lora-weakened+" if weak else "lora+"
                    return key, f"{tag}{cls_}|{text(*G[0])} ; {text(*g)}", [text(a, b) for a, b in rs3], time.perf_counter() - t0
            terms2 = sorted({t for (l, r) in rules[:4] for t in obgram9.subterms(l, set()) if kb9.size(t) <= 4}, key=str)
            seen2 = set(menu_)
            for _ in range(60):
                if left() <= 0 or not menu_:
                    break
                g2, _k = _edit(rng.choice(menu_), rng, terms2)
                if g2 is None or g2 in seen2:
                    continue
                seen2.add(g2)
                st4, rs4, _ = step_check(G + [g2], L, 0.3)
                if st4 == "ok":
                    tag = "lora-weakened+" if weak else "lora+"
                    return key, f"{tag}edit|{text(*G[0])} ; {text(*g2)}", [text(a, b) for a, b in rs4], time.perf_counter() - t0
    except RecursionError:
        pass
    return key, "", None, time.perf_counter() - t0


check_seed_text = _check_seed


def laws_of(a) -> list:
    """[{id, law, derived}] of a set: 'syn' (test laws of the fold), a development split (needs its land file), or a json file"""
    if a.set == "syn":
        ts = json.loads((OUT / f"test_syn_f{a.fold}.json").read_text())
    elif a.set == "held":
        ts = json.loads((OUT / "test_held.json").read_text())
    elif a.set in ("train", "search", "reserve"):
        ts = [r for r in (json.loads(x) for x in (OUT / f"land_{a.set}.jsonl").read_text().splitlines()) if not r.get("direct")]
        ts.sort(key=lambda r: int(r["id"].split(":")[1]))
    else:
        ts = json.loads(open(a.set).read())
    ts = ts[a.offset:]
    return ts[:a.limit] if a.limit else ts


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    from src import qwen5
    tasks = laws_of(a)
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    cost = {"train_secs": 0.0, "gen_secs": 0.0, "trace_secs": 0.0, "check_cpu_secs": 0.0}
    if a.adapter and (K.LAB / a.adapter / "train_info.json").exists():
        cost["train_secs"] = float(json.loads((K.LAB / a.adapter / "train_info.json").read_text())["seconds_total"])
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
    prompts = [prompt(a.arm, r["law"], r["derived"]) for r in tasks]
    t0 = time.time()
    props = {}
    for c0 in range(0, len(tasks), a.gen_batch):
        outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=a.max_new, seed=a.seed * 100 + 7,
                              alphabet=ALPHABET, budget=30000)
        for r, o in zip(tasks[c0:c0 + a.gen_batch], outs):
            props[r["id"]] = [x.strip().split("\n")[0].strip() for x in o]
    cost["gen_secs"] = time.time() - t0
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "arm": a.arm, "adapter": a.adapter, "seed": a.seed, "k": a.k,
                                                  "set": a.set, "proposals": props}))                  # before any check
    jobs = []
    for r in tasks:
        for n, x in enumerate(dict.fromkeys(props[r["id"]])):
            if x:
                jobs.append(((r["id"], n), x, r["law"], a.t_each))
    res = {}
    with mp.Pool(a.workers) as pool:
        for key, how, rules, secs in pool.imap_unordered(_check, jobs, chunksize=4):
            res[key] = (how, rules)
            cost["check_cpu_secs"] += secs
    text_of = {(tid, n): x for (tid, n), x, _, _ in jobs}
    wins = []
    for r in tasks:
        for n in range(a.k):
            how, rules = res.get((r["id"], n), ("", None))
            if how:
                wins.append({"id": r["id"], "law": r["law"], "g": text_of[(r["id"], n)], "how": how, "rank": n, "rules": rules,
                             "expected": r.get("target")})
                break
    if a.arm == "trace":
        cost["trace_secs"] = sum(r.get("trace_secs", 0.0) for r in tasks)
    total = sum(cost.values())
    summ = {"name": a.name, "arm": a.arm, "set": a.set, "fold": a.fold, "seed": a.seed, "k": a.k, "laws": len(tasks), "settled": len(wins),
            "proposals": sum(len(v) for v in props.values()), "distinct": len(jobs), **{k: round(v, 1) for k, v in cost.items()},
            "total_secs": round(total, 1), "settled_per_1000s": round(1000 * len(wins) / max(total, 1e-9), 1),
            "same_as_expected": sum(1 for w in wins if w["expected"] and w["g"] == w["expected"]), "adapter": a.adapter, "finished": K.now()}
    (d / "wins.json").write_text(json.dumps(wins, indent=0))
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def cmd_export(a):
    """the law file of a box run (p8.strix_q35 --task repair --laws ...): the held-out repaired development laws first
    (a check that the adapter works), then every open target with its trace -> runs8/repair/open_trace.json.
    Law texts, ids and derived rules only (all derived rules are consequences of the law, computed by p8.kb9)."""
    held = json.loads((OUT / "test_held.json").read_text())
    out = [{"id": "dev:" + r["id"], "law": r["law"], "derived": r["derived"]} for r in held]
    recs = [json.loads(x) for x in (OUT / "land_open.jsonl").read_text().splitlines()]
    recs.sort(key=lambda r: r["id"])
    random.Random("export").shuffle(recs)
    out += [{"id": r["id"], "law": r["law"], "derived": r["derived"]} for r in recs if not r.get("direct")]
    (OUT / "open_trace.json").write_text(json.dumps(out))
    print(f"open_trace.json: {len(held)} held-out development laws, then {len(out) - len(held)} open targets; "
          f"{(OUT / 'open_trace.json').stat().st_size / 2 ** 20:.1f} MB")
    return 0


def _l3(args):
    from p8 import openled9
    key, rules = args
    _, ent = openled9._scan((key, rules))
    return key, [[n, j, h] for n, j, h in ent]


def cmd_l3(a):
    """Level 3: every completed system of every repair on record (controls on development and open laws, adapter runs)
    against the whole open list by normal forms -> runs8/repair/l3.json.  Attribution: 'control:<class>' or 'adapter:<run>'."""
    from p8 import harvest9
    from p8 import openled9
    systems = {}

    def add(rules, who, src):
        key = " ; ".join(rules)
        rec = systems.setdefault(key, {"rules": rules, "by": [], "from": []})
        if who not in rec["by"]:
            rec["by"].append(who)
        if len(rec["from"]) < 3:
            rec["from"].append(src)
    for f in sorted(OUT.glob("land_*.jsonl")):
        for x in f.read_text().splitlines():
            r = json.loads(x)
            for c, v in r.get("classes", {}).items():
                if v["hit"]:
                    add(v["hit"]["rules"], "control:" + c, r["id"])
    for f in sorted(OUT.glob("*/wins.json")) + sorted(OUT.glob("*/accepted.json")):
        for w in json.loads(f.read_text()):
            if w.get("rules"):
                add(w["rules"], "adapter:" + f.parent.name, w["id"])
    K.log(f"distinct repair systems on record: {len(systems)}")
    ent = {}
    with mp.Pool(a.workers, initializer=openled9._init) as pool:
        for key, es in pool.imap_unordered(_l3, [(k, v["rules"]) for k, v in systems.items()], chunksize=4):
            for n, j, h in es:
                ent.setdefault((n, str(j)), []).append(key)
    kn = {(n, str(j)): v for (n, j), v in harvest9.known().items()}
    rows = []
    for e, keys in sorted(ent.items()):
        by = sorted({b for k in keys for b in systems[k]["by"]})
        own = any(f"{e[0]}:{e[1]}" in systems[k]["from"] for k in keys)
        rows.append({"set": e[0], "open_id": e[1], "before": kn.get(e), "by": by, "systems": len(keys), "own_target": own,
                     "smallest": min((systems[k]["rules"] for k in keys), key=lambda rs: (len(rs), sum(map(len, rs)))),
                     "made_for": sorted({s for k in keys for s in systems[k]["from"]})[:4]})
    (OUT / "l3.json").write_text(json.dumps({"written": K.now(), "systems": len(systems), "rows": rows}, indent=0))
    new = [r for r in rows if not r["before"]]
    print(f"open entries that hold in some repair system: {len(rows)}; settled before tonight {len(rows) - len(new)}; NEW {len(new)}")
    for r in new:
        ad = [b for b in r["by"] if b.startswith("adapter")]
        ct = [b for b in r["by"] if b.startswith("control")]
        tag = "ADAPTER-ONLY" if ad and not ct else ("adapter+control" if ad else "control")
        print(f"  {r['set']:<9}{r['open_id']:<7}{tag:<16}{'own target' if r['own_target'] else 'LEVEL 3: system made for ' + ', '.join(r['made_for'][:2]):<60} {len(r['smallest'])} rules; by {r['by']}")
    print(f"NEW by a control: {sum(1 for r in new if any(b.startswith('control') for b in r['by']))}; NEW by adapters only: "
          f"{sum(1 for r in new if all(b.startswith('adapter') for b in r['by']))}; NEW through a system made for another law (Level 3): "
          f"{sum(1 for r in new if not r['own_target'])}")
    return 0


# ------------------------------------------------------------------ policy: the adapter as the step policy of the repair loop
def canon_text(s: str) -> str:
    a, b = parse_law(s)
    o = kb9.orient(a, b) or (a, b)
    return text(*kb9.canon_pair(*o))


def prompt_state(law: str, added: list, derived: list) -> str:
    """the prompt of a state: the law, the rules added so far, the rules the failed completion of both derived"""
    if not added:
        return prompt("trace", law, derived)
    skip = {law}
    for s in added:
        try:
            skip.add(canon_text(s))
        except Exception:
            pass
    ds = []
    for d in derived or []:
        if d in skip or len(d) > 90:
            continue
        if len(" ; ".join(ds + [d])) > 240:
            break
        ds.append(d)
    s = HEAD + f"Law: {law}\nAdded rules: " + " ; ".join(added) + "\n"
    if ds:
        s += "Derived rules: " + " ; ".join(ds) + "\n"
    return s + "Rule:"


def _check_state(args):
    """(key, chain of proposal texts, law, seconds) -> (key, 'ok' / 'dead' / 'open' / 'bad', rules, why, seconds, score)"""
    key, chain, law, t_each = args
    t0 = time.perf_counter()
    try:
        L = parse_law(law)
        G = []
        for s in chain:
            E = parse_eqs(s)
            if not E:
                return key, "bad", None, "unparsable", time.perf_counter() - t0, None
            G += E
        st, rs, why = step_check(G, L, t_each)
    except RecursionError:
        return key, "bad", None, "recursion", time.perf_counter() - t0, None
    rules = [text(a, b) for a, b in rs] if rs is not None else None
    score = [int(why == "unorientable equation"), sum(kb9.size(a) + kb9.size(b) for a, b in rs[:8])] if st == "open" else None
    return key, st, rules, why, time.perf_counter() - t0, score


def cmd_policy(a):
    """the adapter proposes the next rule from the state (law, rules added so far, current trace); the checker answers
    exactly; open states go on (beam), dead ones stop.  Laws: those of a chain file (no single fixed-class rule repairs
    them), so every depth-1 hit is a repair beyond the fixed classes."""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    from src import qwen5
    land = {r["id"]: r for r in (json.loads(x) for x in (OUT / f"land_{a.set}.jsonl").read_text().splitlines())}
    ids = [json.loads(x)["id"] for x in (OUT / f"chain_{a.set}.jsonl").read_text().splitlines()]
    tasks = [{"id": i, "law": land[i]["law"], "derived": land[i]["derived"]} for i in ids if not land[i].get("direct")]
    tasks = tasks[:a.limit] if a.limit else tasks
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter))
    pool = mp.Pool(a.workers)
    states = {t["id"]: [((), t["derived"])] for t in tasks}
    solved, cost = {}, {"gen_secs": 0.0, "check_cpu_secs": 0.0, "proposals": 0, "checks": 0, "dead": 0, "bad": 0}
    old = {}
    if a.resume and (d / "proposals.jsonl").exists():             # depth-1 proposals written by an earlier start
        for x in (d / "proposals.jsonl").read_text().splitlines():
            r = json.loads(x)
            if r["depth"] == 1:
                old[r["id"]] = r["proposals"]
        cost["gen_secs"] = float(a.resume)
    plog = (d / "proposals.jsonl").open("w")
    for depth in range(1, a.depth + 1):
        items = [(t, G, D) for t in tasks if t["id"] not in solved for G, D in states[t["id"]]]
        if not items:
            break
        k = a.k if depth == 1 else a.k2
        prompts = [prompt_state(t["law"], list(G), D) for t, G, D in items]
        t0 = time.time()
        outs = []
        if depth == 1 and old and all(t["id"] in old for t, _, _ in items):
            outs = [old[t["id"]] for t, _, _ in items]
        else:
            for c0 in range(0, len(prompts), a.gen_batch):
                outs += qwen5.generate(m, prompts[c0:c0 + a.gen_batch], k, T=a.T, top_p=0.95, max_new=a.max_new,
                                       seed=a.seed * 1000 + depth * 100 + c0, alphabet=ALPHABET, budget=30000)
            cost["gen_secs"] += time.time() - t0
        jobs, chain_of = [], {}
        for i, ((t, G, D), o) in enumerate(zip(items, outs)):
            xs = [x.strip().split("\n")[0].strip() for x in o]
            cost["proposals"] += len(xs)
            plog.write(json.dumps({"id": t["id"], "depth": depth, "added": list(G), "proposals": xs}) + "\n")
            for n, x in enumerate(dict.fromkeys(xs)):
                if x:
                    key = (t["id"], i, n)
                    chain_of[key] = list(G) + [x]
                    jobs.append((key, chain_of[key], t["law"], a.t_each))
        plog.flush()                                                     # provenance before any check
        nxt = {}
        for key, st, rules, why, secs, score in pool.imap_unordered(_check_state, jobs, chunksize=8):
            cost["check_cpu_secs"] += secs
            cost["checks"] += 1
            tid = key[0]
            if st == "ok":
                if tid not in solved:
                    solved[tid] = {"id": tid, "depth": depth, "chain": chain_of[key], "rules": rules}
            elif st == "dead":
                cost["dead"] += 1
            elif st == "bad":
                cost["bad"] += 1
            else:
                nxt.setdefault(tid, []).append((score, tuple(chain_of[key]), rules))
        for t in tasks:
            lst = sorted(nxt.get(t["id"], []), key=lambda z: z[0])
            states[t["id"]] = [(G, rs) for _, G, rs in lst[:a.beam]] if t["id"] not in solved else []
        K.log(f"depth {depth}: {len(items)} states, {len(jobs)} distinct proposals checked; solved so far {len(solved)} of {len(tasks)}; "
              f"dead {cost['dead']}, unparsable {cost['bad']}")
    plog.close()
    pool.close()
    L_ = {t["id"]: parse_law(t["law"]) for t in tasks}
    for s in solved.values():
        if s["depth"] > 1:
            E = parse_eqs(s["chain"][-1]) or []
            s["last_alone"] = bool(E) and step_check(E, L_[s["id"]], a.t_each)[0] == "ok"
    ch = {r["id"]: r for r in (json.loads(x) for x in (OUT / f"chain_{a.set}.jsonl").read_text().splitlines())}
    ex = {}
    ef = OUT / f"explore_{a.set}.jsonl"
    if ef.exists():
        ex = {r["id"]: r for r in (json.loads(x) for x in ef.read_text().splitlines())}
    for s in solved.values():
        s["chain_control"] = bool(ch.get(s["id"], {}).get("hit"))
        s["edit_control"] = None if s["id"] not in ex else bool(ex[s["id"]]["hits"])
    summ = {"name": a.name, "adapter": a.adapter, "model": a.model, "laws": len(tasks), "solved": len(solved),
            "by_depth": {str(k): sum(1 for s in solved.values() if s["depth"] == k) for k in range(1, a.depth + 1)},
            "also_by_chain_control": sum(1 for s in solved.values() if s["chain_control"]),
            **{k: round(v, 1) if isinstance(v, float) else v for k, v in cost.items()}, "k": a.k, "k2": a.k2, "beam": a.beam,
            "finished": K.now()}
    (d / "wins.json").write_text(json.dumps(list(solved.values()), indent=0))
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    for s in solved.values():
        print(f"   {s['id']:<14}depth {s['depth']}{' (last alone)' if s.get('last_alone') else ''}{' [chain control also]' if s['chain_control'] else ''}: "
              f"{' | '.join(s['chain'])[:150]}  ({len(s['rules'])} rules)")
    return 0


def cmd_export_fresh(a):
    """the open targets that NOTHING has settled yet (systems on record, the P16 stage, the grammar, the law's own
    completion, every repair system of runs8/repair/l3.json), each with its trace, in a fixed random order ->
    runs8/repair/open_fresh.json (law texts, ids and derived rules only)"""
    from p8 import harvest9
    kn = {(n, str(j)) for (n, j) in harvest9.known()}
    l3 = OUT / "l3.json"
    if l3.exists():
        kn |= {(r["set"], str(r["open_id"])) for r in json.loads(l3.read_text())["rows"]}
    recs = [json.loads(x) for x in (OUT / "land_open.jsonl").read_text().splitlines()]
    out = []
    for r in sorted(recs, key=lambda r: r["id"]):
        s, j = r["id"].split(":")
        if (s, j) in kn or r.get("direct"):
            continue
        out.append({"id": r["id"], "law": r["law"], "derived": r["derived"]})
    random.Random("fresh").shuffle(out)
    (OUT / "open_fresh.json").write_text(json.dumps(out))
    print(f"open targets {len(recs)}; settled in some way already {len(kn)} entries; fresh targets written: {len(out)}")
    return 0


def control_hits(set_name: str) -> dict:
    """{law id: {class: hit or None}} from the land file of a set, when it exists"""
    f = OUT / f"land_{set_name}.jsonl"
    if not f.exists():
        return {}
    return {r["id"]: {c: v["hit"] for c, v in r.get("classes", {}).items()} for r in (json.loads(x) for x in f.read_text().splitlines())}


def cmd_runs(a):
    """table of the adapter runs; for each, the laws it settles that no fixed class settles (when the set has a land file)"""
    print(f"{'run':<26}{'arm':<7}{'set':<10}{'laws':>6}{'settled':>8}{'share':>7}{'train':>7}{'gen':>6}{'trace':>7}{'check':>7}{'per 1000 s':>11}{'not by a fixed class':>22}")
    for sf in sorted(OUT.glob("*/summary.json")):
        s = json.loads(sf.read_text())
        ch = control_hits(s["set"] if s["set"] != "syn" else f"syn_f{s.get('fold', 0)}")
        wins = json.loads((sf.parent / "wins.json").read_text())
        only = sum(1 for w in wins if w["id"] in ch and not any(ch[w["id"]].values())) if ch else None
        print(f"{s['name']:<26}{s['arm']:<7}{s['set'][-9:]:<10}{s['laws']:>6}{s['settled']:>8}{s['settled'] / max(1, s['laws']):>7.1%}{s['train_secs']:>7.0f}"
              f"{s['gen_secs']:>6.0f}{s['trace_secs']:>7.0f}{s['check_cpu_secs']:>7.0f}{s['settled_per_1000s']:>11.1f}{('-' if only is None else str(only)):>22}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["land", "table", "syn", "syn_finish", "rows", "run", "runs", "pool", "rows2", "export", "l3", "explore", "chain", "policy", "export_fresh"])
    ap.add_argument("--k2", type=int, default=8, help="policy: proposals per state after the first step")
    ap.add_argument("--resume", type=float, default=0.0, help="policy: reuse the depth-1 proposals on file; the value is their generation seconds")
    ap.add_argument("--beam", type=int, default=10)
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--n-cand", dest="n_cand", type=int, default=250, help="explore: random edits per law")
    ap.add_argument("--split", default="train", choices=["train", "search", "reserve"])
    ap.add_argument("--from", dest="src", default="train", help="rows2: land files (names after land_) with certified repairs, comma-separated")
    ap.add_argument("--family-weight", dest="family_weight", type=int, default=4)
    ap.add_argument("--law-cap", dest="law_cap", type=int, default=2)
    ap.add_argument("--folds", type=int, default=3)
    ap.add_argument("--fold", type=int, default=0)
    ap.add_argument("--cap-target", dest="cap_target", type=int, default=12)
    ap.add_argument("--cap-test", dest="cap_test", type=int, default=6)
    ap.add_argument("--real-weight", dest="real_weight", type=int, default=1)
    ap.add_argument("--austin", action="store_true", help="rows: only laws without a model of size 2 or 3")
    ap.add_argument("--set", default="syn")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--arm", default="trace", choices=["trace", "facts"])
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--name", default="")
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=48)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=24)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--per", type=int, default=6, help="syn: draws per system and depth")
    ap.add_argument("--max-leaves", dest="max_leaves", type=int, default=10)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--classes", default="", help="land: only these candidate classes, e.g. lgg,law1")
    ap.add_argument("--tag", default="", help="land: suffix of the output file")
    ap.add_argument("--skip", default="", help="land: leave out the laws that this land file already repairs")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--minutes", type=float, default=25.0)
    ap.add_argument("--t-each", dest="t_each", type=float, default=0.3)
    ap.add_argument("--per-rule", dest="per_rule", type=int, default=25)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
