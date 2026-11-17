"""Phase 8: the LoRA proposes the rewrite system / term model of a law (user's directive of 2026-11-17 04:41).

Data, exact-checked only (I7).  A SYSTEM is a law G whose completion by p8.kb9 ends: its rules are terminating and
confluent, so G has a model with two elements; no prover is involved in that certificate.
  collect    every solver-accepted law on record (lattice nodes, laws that saturate alone, the accepted new laws of the
             random-edit and generator runs) goes through p8.kb9.complete -> runs8/tm/systems.jsonl
  families   systems that are comparable by instantiation (the law or its mirror image) form one family; folds hold
             out whole families -> runs8/tm/families.json
  build      tasks: instances L = G sigma of a system law (1 to 5 elementary substitution steps), kept when L's own
             completion does not end (exact) and L is not in a firewall class.  Target: the smallest system of the same
             family of which L is an instance.  Every row is exact-checked again: the target's completion ends and L
             has equal normal forms in it.  The obstruction is exact too: critical pairs of L's own failed completion
             whose normal forms differ.  LEDGER (free step of every arm, D6.13): a test law is settled for nothing when
             it follows by rewriting from a system of another fold or from one of the systems with at most 4 leaves
             (all of them enumerated); the test set of a fold is what the ledger leaves.
Task of the adapter: write rules E for L.  Acceptance: exact first (the completion of E, or of E with L, ends and L has
equal normal forms), every exact acceptance confirmed by ALPS's judge (E proves L; E plus two distinct elements
saturates; p8.saturate8); with --judge all the judge also sees the proposals that the exact checker did not accept.
Arms on held-out families, one cost ledger in seconds (training, generation, obstruction, exact checks, judge):
  act / facts / unrel   the adapter with the law's own obstruction, with the law only, with another law's obstruction
  frozen                the base model, three worked examples in the prompt, own obstruction
  randsys / randgen     random rule sets with the sizes of training systems / random generalisation walks of the law
  grammar / enum        the one-step generalisation grammar (first accepted) / the grammar iterated to --depth
  vampire / twee        the prover on the law alone at --direct-secs
  python -m p8.tm9 collect | families | build | run --arm act --adapter ... --fold 0 | control --kind grammar --fold 0 | table
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import sys
import time

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import cone9
from p8 import gen8
from p8 import kb9
from p8 import saturate8 as S8
from p8 import tptp as T

OUT = K.LAB / "runs8" / "tm"
PROMPT_ID = "p8tm-v2"
HEAD = "Write rewrite rules that prove the magma law and have a model with two elements.\n"
ALPHABET = set("xyzwuvabcdef*()= ;")
MAX_LEAVES, MAX_TARGET = 16, 120
KW = dict(max_rules=8, max_steps=200, time_limit=1.0, nf_cap=5000)


def eq_text(l, r) -> str:
    return show_law(canon(r, l)) if kb9.is_var(r) else show_law(canon(l, r))


def rule_of(text: str):
    a, b = parse_law(text)
    return kb9.orient(a, b)


def rules_text(texts) -> str:
    """the target text: the law of the system first, then further rules while the text stays short"""
    out = []
    for t in texts:
        if out and len(" ; ".join(out + [t])) > MAX_TARGET:
            break
        out.append(t)
    return " ; ".join(out)


def parse_rules(text: str):
    """[(a, b)] the equations of a proposal 'e1 ; e2 ; ...' (the parsable prefix, at most 5), or None"""
    eqs = []
    for part in text.strip().split("\n")[0].split(";"):
        part = part.strip()
        if not part:
            continue
        try:
            e = parse_law(part)
        except Exception:
            break
        eqs.append(e)
    return eqs[:5] or None


def nvars(t) -> int:
    return len(kb9.occ(t))


def mirror(t):
    return t if kb9.is_var(t) else (mirror(t[1]), mirror(t[0]))


# ------------------------------------------------------------------ collect
def sources() -> list:
    out = []
    for line in (K.LAB / "runs8" / "lattice" / "pool_d3.jsonl").read_text().splitlines():
        r = json.loads(line)
        if r["alone"] == "saturates":
            out.append(r["law"])
        out += [n["G"] for n in r["nodes"] if n["status"] == "saturates"]
    for d in ("lawgen", "ausgen"):
        for f in (K.LAB / "runs8" / d).glob("*/certified.json"):
            out += [a["G"] for a in json.loads(f.read_text())["artifacts"]]
        for f in (K.LAB / "runs8" / d).glob("*/austin.json"):
            out += json.loads(f.read_text())["artifacts"]
    seen, uniq = set(), []
    for g in out:
        if g not in seen:
            seen.add(g)
            uniq.append(g)
    return uniq


def _complete(text):
    L = parse_law(text)
    t0 = time.time()
    c = kb9.complete([(L[1], L[0])], max_rules=8, max_steps=250)
    rec = {"law": text, "ok": c["ok"], "why": c["why"], "secs": round(time.time() - t0, 3)}
    if c["ok"]:
        try:
            rec["rules"] = [eq_text(l, r) for l, r in c["rules"]]
        except Exception:
            rec.update(ok=False, why="rule text")
    return rec


def cmd_collect(a):
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / "systems.jsonl"
    done = {json.loads(l)["law"] for l in of.read_text().splitlines()} if of.exists() else set()
    todo = [g for g in sources() if g not in done]
    K.log(f"exact completion of {len(todo)} solver-accepted laws ({len(done)} done)")
    with mp.Pool(a.workers) as pool, of.open("a") as fh:
        for n, r in enumerate(pool.imap_unordered(_complete, todo, chunksize=8)):
            fh.write(json.dumps(r) + "\n")
    rs = [json.loads(l) for l in of.read_text().splitlines()]
    ok = [r for r in rs if r["ok"]]
    why, nr = {}, {}
    for r in rs:
        if not r["ok"]:
            why[r["why"]] = why.get(r["why"], 0) + 1
    for r in ok:
        nr[len(r["rules"])] = nr.get(len(r["rules"]), 0) + 1
    print(f"solver-accepted laws {len(rs)}; exact-checked systems (completion ends, confluent) {len(ok)} ({len(ok) / max(1, len(rs)):.1%}); "
          f"rules per system {dict(sorted(nr.items()))}; not certified: {why}")
    return 0


def systems() -> dict:
    return {r["law"]: r["rules"] for r in (json.loads(l) for l in (OUT / "systems.jsonl").read_text().splitlines()) if r["ok"]}


# ------------------------------------------------------------------ families and folds
def cmd_families(a):
    sy = systems()
    laws = sorted(sy)
    P = [parse_law(g) for g in laws]
    M = [(p[0], mirror(p[1])) for p in P]
    sz = [kb9.size(p[1]) for p in P]
    parent = list(range(len(laws)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    order = sorted(range(len(laws)), key=lambda i: sz[i])
    t0 = time.time()
    for ai, i in enumerate(order):                    # i: the smaller (possibly more general) law
        for j in order[ai + 1:]:
            if find(i) == find(j):
                continue
            if cone9.instance_of(P[j], P[i]) or cone9.instance_of(M[j], P[i]):
                parent[find(j)] = find(i)
    fam = {laws[i]: laws[find(i)] for i in range(len(laws))}
    roots = sorted(set(fam.values()))
    fold = {r: int(hashlib.sha256(("p8tm|" + r).encode()).hexdigest(), 16) % a.folds for r in roots}
    (OUT / "families.json").write_text(json.dumps({"written": K.now(), "family": fam, "fold": fold}))
    sizes = sorted((sum(1 for v in fam.values() if v == r) for r in roots), reverse=True)
    print(f"systems {len(laws)}; families {len(roots)}; largest {sizes[:8]}; per fold: "
          f"{[sum(1 for r in roots if fold[r] == f) for f in range(a.folds)]} families, "
          f"{[sum(1 for g in laws if fold[fam[g]] == f) for f in range(a.folds)]} systems; {time.time() - t0:.0f} s")
    return 0


# ------------------------------------------------------------------ the systems with at most n leaves (enumerated)
def tiny_systems(max_leaves: int) -> dict:
    def shapes(n):
        if n == 1:
            yield None
            return
        for k in range(1, n):
            for s in shapes(k):
                for t in shapes(n - k):
                    yield (s, t)

    def labelings(n):
        def go(i, mx, acc):
            if i == n:
                if 0 in acc:
                    yield tuple(acc)
                return
            for v in range(0, mx + 2):
                acc.append(v)
                yield from go(i + 1, max(mx, v), acc)
                acc.pop()
        yield from go(0, 0, [])

    def fill(shape, it):
        if shape is None:
            return next(it)
        s = fill(shape[0], it)
        return (s, fill(shape[1], it))
    out = {}
    for n in range(2, max_leaves + 1):
        for sh in shapes(n):
            for lab in labelings(n):
                L = canon(0, fill(sh, iter(lab)))
                text = show_law(L)
                if text in out:
                    continue
                c = kb9.complete([(L[1], L[0])], max_rules=8, max_steps=250)
                if c["ok"] and c["rules"]:
                    out[text] = [eq_text(l, r) for l, r in c["rules"]]
    return out


# ------------------------------------------------------------------ tasks: instances whose own completion does not end
def instance(G, rng, steps: int):
    x, Tm = G
    for _ in range(steps):
        vs = sorted(kb9.occ(Tm))
        others = [v for v in vs if v != x]
        if not others:
            return None
        v = rng.choice(others)
        if rng.random() < 0.7:
            pool = vs + [max(vs + [x]) + 1]
            s = {v: (rng.choice(pool), rng.choice(pool))}
        else:
            s = {v: rng.choice([u for u in vs if u != v])}
        Tm = kb9.subst(Tm, s)
        if kb9.size(Tm) > MAX_LEAVES:
            return None
    if nvars(Tm) > 6 or x not in kb9.occ(Tm):
        return None
    return canon(x, Tm)


def _task(args):
    g, seed, steps = args
    rng = random.Random(f"{g}|{seed}|{steps}")
    G = parse_law(g)
    for _ in range(6):
        L = instance(G, rng, steps)
        if L is None or L == G or cone9.instance_of(G, L):
            continue
        t0 = time.perf_counter()
        c = kb9.complete([(L[1], L[0])], max_rules=6, max_steps=120, time_limit=2.0)
        secs = time.perf_counter() - t0
        if c["ok"] or not c["obstructions"]:
            continue
        try:
            obst = []
            for s, t in c["obstructions"]:
                o = kb9.orient(s, t)
                obst.append(eq_text(*o) if o else show_law(canon(s, t)))
        except Exception:
            continue
        obst = sorted(set(obst), key=len)[:2]
        if len(obst[0]) > 150:
            continue
        if sum(len(o) for o in obst) > 220:
            obst = obst[:1]
        return {"law": show_law(L), "from": g, "steps": steps, "obst": obst, "why": c["why"], "obst_secs": round(secs, 4)}
    return None


_LED = {}


def _init_ledger(folds: int):
    sy = systems()
    fj = json.loads((OUT / "families.json").read_text())
    tiny = json.loads((OUT / "tiny.json").read_text())["systems"]
    for f in range(folds):
        rs = [[rule_of(t) for t in rules] for g, rules in sy.items() if fj["fold"][fj["family"][g]] != f]
        rs += [[rule_of(t) for t in rules] for rules in tiny.values()]
        _LED[f] = rs


def _ledger(args):
    law, fold = args
    x, Tm = parse_law(law)
    Mm = mirror(Tm)
    for rules in _LED[fold]:
        try:
            if kb9.normalise(Tm, rules, 2000) == x or kb9.normalise(Mm, rules, 2000) == x:
                return law, True
        except kb9.Budget:
            pass
    return law, False


def prompt(arm: str, law: str, obst: list) -> str:
    s = HEAD + f"Law: {law}\n"
    if obst and arm in ("act", "unrel", "frozen"):
        s += "Critical pair that does not join: " + " ; ".join(obst) + "\n"
    return s + "Rules:"


def cmd_build(a):
    sy = systems()
    fj = json.loads((OUT / "families.json").read_text())
    fam, fold = fj["family"], fj["fold"]
    t0 = time.time()
    tiny = tiny_systems(a.tiny)
    (OUT / "tiny.json").write_text(json.dumps({"written": K.now(), "max_leaves": a.tiny, "systems": tiny}))
    K.log(f"systems with at most {a.tiny} leaves (enumerated, exact): {len(tiny)} ({time.time() - t0:.0f} s)")
    by_fam = {}
    for g in sy:
        P = parse_law(g)
        by_fam.setdefault(fam[g], []).append((kb9.size(P[1]), len(sy[g]), g, P))
    for v in by_fam.values():
        v.sort(key=lambda z: z[:3])
    jobs = [(g, k, steps) for g in sorted(sy) for steps in (1, 2, 3, 4, 5) for k in range(a.per)]
    t0 = time.time()
    with mp.Pool(a.workers) as pool:
        raw = [r for r in pool.imap_unordered(_task, jobs, chunksize=16) if r]
    raw.sort(key=lambda r: (r["law"], r["from"], r["steps"]))
    seen, tasks = set(), []
    for r in raw:
        if r["law"] in seen or r["law"] in sy:
            continue
        L = parse_law(r["law"])
        if S8.dev_excluded([L]):
            continue
        seen.add(r["law"])
        # the target: the smallest system of the family of which L is an instance; exact check of the row
        f0 = fam[r["from"]]
        S = next((g for _, _, g, P in by_fam[f0] if cone9.instance_of(L, P)), None)
        if S is None:
            continue
        PS = parse_law(S)
        c = kb9.certify([(PS[1], PS[0])], L, max_rules=8, max_steps=250)
        if not c["exact"]:
            continue
        r.update(G=S, family=f0, fold=fold[f0], target=rules_text(sy[S]), leaves=kb9.size(L[1]),
                 gap=kb9.size(L[1]) - kb9.size(PS[1]))
        tasks.append(r)
    K.log(f"exact-checked tasks (the law's own completion does not end; the target system is confluent and proves it): "
          f"{len(tasks)} from {len(jobs)} draws ({time.time() - t0:.0f} s)")
    t0 = time.time()
    with mp.Pool(a.workers, initializer=_init_ledger, initargs=(a.folds,)) as pool:
        led = dict(pool.imap_unordered(_ledger, [(r["law"], r["fold"]) for r in tasks], chunksize=16))
    led_secs = time.time() - t0
    random.Random(0).shuffle(tasks)
    for i, r in enumerate(tasks):
        r["id"] = f"T{i:05d}"
        r["ledger"] = led[r["law"]]
    (OUT / "tasks.json").write_text(json.dumps({"written": K.now(), "prompt": PROMPT_ID, "tasks": tasks,
                                               "ledger_wall_secs": round(led_secs, 1)}))
    info = {"written": K.now(), "systems": len(sy), "tiny_systems": len(tiny), "tasks": len(tasks),
            "ledger_wall_secs": round(led_secs, 1), "folds": {}}
    for f in range(a.folds):
        tr = [r for r in tasks if r["fold"] != f]
        te = [r for r in tasks if r["fold"] == f]
        res = [r for r in te if not r["ledger"]]
        rr = random.Random(f)
        per_target, kept = {}, []
        for r in tr:                                   # at most --cap-target rows per target text
            n = per_target.get(r["target"], 0)
            if n < a.cap_target:
                per_target[r["target"]] = n + 1
                kept.append(r)
        sysrows = [(g, rules_text(sy[g])) for g in sorted(sy) if fold[fam[g]] != f]
        for arm in ("act", "facts"):
            rows = [{"prompt": prompt(arm, r["law"], r["obst"]), "target": r["target"], "law": r["id"]} for r in kept]
            rows += [{"prompt": prompt("facts", g, []), "target": t, "law": "S:" + g} for g, t in sysrows]
            rr2 = random.Random(f"{f}|rows")
            rr2.shuffle(rows)
            (OUT / f"rows_{arm}_f{f}.json").write_text(json.dumps(rows))
            (OUT / f"rows_{arm}_dev_f{f}.json").write_text(json.dumps(rows[:120]))
        info["folds"][f] = {"train_tasks": len(tr), "train_rows": len(kept) + len(sysrows), "train_targets": len(per_target),
                            "test_tasks": len(te), "settled_by_the_ledger": len(te) - len(res), "test_residual": len(res),
                            "residual_targets": len({r["G"] for r in res}), "residual_families": len({r["family"] for r in res}),
                            "residual_by_steps": {s: sum(1 for r in res if r["steps"] == s) for s in (1, 2, 3, 4, 5)},
                            "residual_by_gap": {g: sum(1 for r in res if min(r["gap"], 6) == g) for g in range(0, 7)}}
    (OUT / "build_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))
    return 0


def all_tasks() -> list:
    return json.loads((OUT / "tasks.json").read_text())["tasks"]


TESTSET = {"name": "std", "cap": 12}


def cmd_rowsl(a):
    """lean rows: the target is the law of the system only (no further rules); same tasks, caps and prompts as build"""
    sy = systems()
    fj = json.loads((OUT / "families.json").read_text())
    fam, fold = fj["family"], fj["fold"]
    tasks = all_tasks()
    for f in list(range(a.folds)) + ["all"]:
        tr = [r for r in tasks if f == "all" or r["fold"] != f]
        per_target, kept = {}, []
        for r in tr:
            n = per_target.get(r["target"], 0)
            if n < a.cap_target:
                per_target[r["target"]] = n + 1
                kept.append(r)
        sysrows = [g for g in sorted(sy) if f == "all" or fold[fam[g]] != f]
        tag = "fall" if f == "all" else f"f{f}"
        for arm in ("act", "facts"):
            rows = [{"prompt": prompt(arm, r["law"], r["obst"]), "target": r["G"], "law": r["id"]} for r in kept]
            rows += [{"prompt": prompt("facts", g, []), "target": g, "law": "S:" + g} for g in sysrows]
            random.Random(f"{f}|rowsL").shuffle(rows)
            (OUT / f"rowsL_{arm}_{tag}.json").write_text(json.dumps(rows))
            (OUT / f"rowsL_{arm}_dev_{tag}.json").write_text(json.dumps(rows[:120]))
        print(f"lean rows {tag}: {len(kept)} task rows ({len(per_target)} targets) + {len(sysrows)} system rows; "
              f"test laws of the fold with the cap {TESTSET['cap']}: {len(load_tasks(f)) if f != 'all' else '-'}")
    return 0


def load_tasks(fold: int, limit: int = 0, cap_test: int = 0) -> list:
    """the test set of a fold: laws of held-out families that the ledger does not settle, at most cap_test per target.
    With --testset deep: the laws of runs8/tm/tasks_deep.json (the ledger AND the one-step grammar fail on them)."""
    cap_test = cap_test or TESTSET["cap"]
    if TESTSET["name"] == "deep":
        te = [r for r in json.loads((OUT / "tasks_deep.json").read_text())["tasks"] if r["fold"] == fold]
        cap_test = 10 ** 9
    else:
        te = [r for r in all_tasks() if r["fold"] == fold and not r["ledger"]]
    random.Random(f"test|{fold}").shuffle(te)
    n, out = {}, []
    for r in te:
        if n.get(r["G"], 0) < cap_test:
            n[r["G"]] = n.get(r["G"], 0) + 1
            out.append(r)
    return out[:limit] if limit else out


# ------------------------------------------------------------------ the deep set: the one-step grammar fails too
def grammar_fails(L):
    """True when no one-step generalisation of L completes (exact; smaller candidates first; 0.5 s each).  L is an
    instance of each candidate, so a candidate that completes proves L."""
    for _, G1 in sorted(S8.generalisations(L, 40), key=lambda z: kb9.size(z[1][1])):
        c = kb9.complete([(G1[1], G1[0])], max_rules=8, max_steps=150, time_limit=0.5, nf_cap=5000)
        if c["ok"] and c["rules"]:
            return False
    return True


def _deep(args):
    """one draw: an instance of a system law (3 to 7 steps, at most --deep-leaves leaves) whose own completion does not
    end and on which the ledger and every one-step generalisation fail (exact)"""
    g, seed, steps, max_leaves = args
    rng = random.Random(f"deep|{g}|{seed}|{steps}")
    G = parse_law(g)
    global MAX_LEAVES
    MAX_LEAVES = max_leaves
    for _ in range(2):
        L = instance(G, rng, steps)
        if L is None or L == G or cone9.instance_of(G, L):
            continue
        t0 = time.perf_counter()
        c = kb9.complete([(L[1], L[0])], max_rules=6, max_steps=120, time_limit=1.0)
        secs = time.perf_counter() - t0
        if c["ok"] or not c["obstructions"]:
            continue
        try:
            obst = []
            for s, t in c["obstructions"]:
                o = kb9.orient(s, t)
                obst.append(eq_text(*o) if o else show_law(canon(s, t)))
        except Exception:
            continue
        obst = [o for o in sorted(set(obst), key=len) if len(o) <= 150][:2]
        if not obst:
            continue
        if sum(len(o) for o in obst) > 220:
            obst = obst[:1]
        law = show_law(L)
        if _ledger((law, _FOLD[g]))[1]:
            continue
        t1 = time.perf_counter()
        if grammar_fails(L):
            return {"law": law, "from": g, "steps": steps, "obst": obst, "why": c["why"], "obst_secs": round(secs, 4),
                    "grammar_secs": round(time.perf_counter() - t1, 3)}
    return None


_FOLD = {}


def _init_deep(folds: int):
    _init_ledger(folds)
    fj = json.loads((OUT / "families.json").read_text())
    for g, r in fj["family"].items():
        _FOLD[g] = fj["fold"][r]


def cmd_deep(a):
    sy = systems()
    fj = json.loads((OUT / "families.json").read_text())
    fam, fold = fj["family"], fj["fold"]
    by_fam = {}
    for g in sy:
        P = parse_law(g)
        by_fam.setdefault(fam[g], []).append((kb9.size(P[1]), len(sy[g]), g, P))
    for v in by_fam.values():
        v.sort(key=lambda z: z[:3])
    use = [g for g in sorted(sy) if a.fold < 0 or fold[fam[g]] == a.fold]
    jobs = [(g, k, steps, a.deep_leaves) for k in range(a.per) for g in use for steps in (3, 4, 5, 6, 7)]
    random.Random(1).shuffle(jobs)
    t0 = time.time()
    raw, done = [], 0
    pool = mp.Pool(a.workers, initializer=_init_deep, initargs=(a.folds,))
    try:                                               # time box: what is found within --minutes is the set
        for r in pool.imap_unordered(_deep, jobs, chunksize=2):
            done += 1
            if r:
                raw.append(r)
            if time.time() - t0 > 60 * a.minutes:
                break
    finally:
        pool.terminate()
    K.log(f"deep: {done} of {len(jobs)} draws examined in {time.time() - t0:.0f} s, {len(raw)} kept before the row checks")
    raw.sort(key=lambda r: (r["law"], r["from"], r["steps"]))
    seen, tasks = set(), []
    for r in raw:
        if r["law"] in seen or r["law"] in sy:
            continue
        L = parse_law(r["law"])
        if S8.dev_excluded([L]):
            continue
        seen.add(r["law"])
        f0 = fam[r["from"]]
        S = next((g for _, _, g, P in by_fam[f0] if cone9.instance_of(L, P)), None)
        if S is None:
            continue
        PS = parse_law(S)
        if not kb9.certify([(PS[1], PS[0])], L, max_rules=8, max_steps=250)["exact"]:
            continue
        r.update(G=S, family=f0, fold=fold[f0], target=rules_text(sy[S]), leaves=kb9.size(L[1]),
                 gap=kb9.size(L[1]) - kb9.size(PS[1]), ledger=False)
        tasks.append(r)
    random.Random(2).shuffle(tasks)
    for i, r in enumerate(tasks):
        r["id"] = f"D{i:05d}"
    (OUT / "tasks_deep.json").write_text(json.dumps({"written": K.now(), "prompt": PROMPT_ID, "tasks": tasks,
                                                    "draws": len(jobs), "wall_secs": round(time.time() - t0, 1)}))
    info = {f: {"deep_tasks": sum(1 for r in tasks if r["fold"] == f), "targets": len({r["G"] for r in tasks if r["fold"] == f}),
                "families": len({r["family"] for r in tasks if r["fold"] == f}),
                "by_steps": {s: sum(1 for r in tasks if r["fold"] == f and r["steps"] == s) for s in (3, 4, 5, 6, 7)}}
            for f in range(a.folds)}
    print(f"deep tasks {len(tasks)} from {len(jobs)} draws ({time.time() - t0:.0f} s): the law's own completion, the ledger and "
          f"every one-step generalisation fail (exact); a system of a held-out family proves the law\n" + json.dumps(info, indent=1))
    return 0


# ------------------------------------------------------------------ acceptance: exact first, then the judge
KWS = {"std": KW, "fast": dict(max_rules=8, max_steps=150, time_limit=0.3, nf_cap=5000)}


def exact_try(args):
    key, E, L = args[:3]
    KW = KWS[args[3]] if len(args) > 3 else KWS["std"]      # the limits travel with the job (workers are spawned)
    t0 = time.perf_counter()
    how = ""

    def alone(Es):
        c = kb9.complete(list(Es), **KW)
        if not (c["ok"] and c["rules"]):
            return False
        try:
            return kb9.normalise(L[0], c["rules"], 5000) == kb9.normalise(L[1], c["rules"], 5000)
        except kb9.Budget:
            return False

    def with_law(Es):
        c = kb9.complete(list(Es) + [L], **KW)
        return bool(c["ok"] and c["rules"])
    try:
        if alone(E):
            how = "alone"
        elif with_law(E):
            how = "with_law"
        elif len(E) > 1:
            if alone(E[:1]):
                how = "first"
            elif with_law(E[:1]):
                how = "first_with_law"
    except RecursionError:
        how = ""
    return key, how, time.perf_counter() - t0


def pipeline(cands: dict, laws: dict, d, a, exclude=S8.dev_excluded) -> dict:
    """cands {task id: [(text, E)]} in the order of proposal; laws {task id: L}.  Checks stop at the first acceptance
    of a task and only the checks up to it are charged.  Returns {task id: {...}}.  exclude: the guard in front of the
    judge (default: the development firewall; the open-law stage of p8.tmopen9 passes None explicitly)."""
    per = {tid: {"exact_secs": 0.0, "judge_secs": 0.0, "settled": False, "exact": False, "how": "", "checked": 0,
                 "candidates": len(cs)} for tid, cs in cands.items()}
    jobs = [((tid, n), E, laws[tid], getattr(a, "kw", "std")) for tid, cs in cands.items() for n, (_, E) in enumerate(cs)]
    res = {}
    if jobs:
        with mp.Pool(a.workers) as pool:
            for key, how, secs in pool.imap_unordered(exact_try, jobs, chunksize=4):
                res[key] = (how, secs)
    winners = {}
    for tid, cs in cands.items():
        for n in range(len(cs)):
            how, secs = res[(tid, n)]
            per[tid]["exact_secs"] += secs
            per[tid]["checked"] += 1
            if how:
                winners[tid] = (n, how)
                break
    items = []
    for tid, (n, how) in winners.items():
        E = cands[tid][n][1]
        used = list(E[:1]) if how.startswith("first") else list(E)
        if how.endswith("with_law"):
            used = used + [laws[tid]]
        items.append((f"{tid}|c", used, laws[tid]))
    conf = S8.check_many(items, d / "confirm.jsonl", a.t_confirm, a.workers, True, lambda *x: None, exclude) if items else {}
    for tid, (n, how) in winners.items():
        v = conf[f"{tid}|c"]
        per[tid]["judge_secs"] += float(v.get("a_secs") or 0.0) + float(v.get("b_secs") or 0.0)
        per[tid].update(exact=True, how=how, settled=bool(v["certified"]), confirm=[v["a_status"], v["b_status"]],
                        winner=cands[tid][n][0])
    if a.judge == "all":
        items, order = [], {}
        for tid, cs in cands.items():
            if tid in winners:
                continue
            seen = set()
            for n, (text, E) in enumerate(cs):
                if text in seen:
                    continue
                seen.add(text)
                items.append((f"{tid}|{n}", list(E) + [laws[tid]], laws[tid]))
                order.setdefault(tid, []).append(n)
        res2 = S8.check_many(items, d / "judge.jsonl", a.t, a.workers, True, lambda *x: None, exclude) if items else {}
        for tid, ns in order.items():
            for n in ns:
                v = res2[f"{tid}|{n}"]
                per[tid]["judge_secs"] += float(v.get("a_secs") or 0.0) + float(v.get("b_secs") or 0.0)
                per[tid]["checked"] += 1
                if v["certified"]:
                    per[tid].update(settled=True, how="judge", winner=cands[tid][n][0])
                    break
    return per


def summarise(a, name, arm, tasks, per, shared, extra):
    d = OUT / name
    d.mkdir(parents=True, exist_ok=True)
    cost = dict(shared)
    cost["exact_secs"] = sum(p["exact_secs"] for p in per.values())
    cost["judge_secs"] = sum(p["judge_secs"] for p in per.values())
    total = sum(cost.values())
    settled = [r for r in tasks if per.get(r["id"], {}).get("settled")]
    by = {s: [sum(1 for r in tasks if r["steps"] == s), sum(1 for r in settled if r["steps"] == s)] for s in (1, 2, 3, 4, 5)}
    summ = {"name": name, "arm": arm, "fold": a.fold, "seed": a.seed, "judge": a.judge, "tasks": len(tasks),
            "settled": len(settled), "settled_exact": sum(1 for r in settled if per[r["id"]]["exact"]),
            "exact_not_confirmed": sum(1 for p in per.values() if p["exact"] and not p["settled"]),
            "targets_settled": len({r["G"] for r in settled}), "targets": len({r["G"] for r in tasks}),
            "families_settled": len({r["family"] for r in settled}), "families": len({r["family"] for r in tasks}),
            "by_steps": by, **{k: round(v, 1) for k, v in cost.items()}, "total_secs": round(total, 1),
            "settled_per_1000s": round(1000 * len(settled) / max(total, 1e-9), 2), **extra, "finished": K.now()}
    (d / "summary.json").write_text(json.dumps(summ, indent=1))
    (d / "per_task.json").write_text(json.dumps({"shared": shared, "per": per}))
    print(json.dumps(summ))
    return 0


def few_shot(fold: int) -> str:
    tr = [r for r in all_tasks() if r["fold"] != fold]
    random.Random(f"shots|{fold}").shuffle(tr)
    return "".join(prompt("act", r["law"], r["obst"]) + " " + r["target"] + "\n\n" for r in tr[:3])


def cmd_run(a):
    """the adapter (or the frozen model): k proposals per task; exact check, then the judge"""
    from src import qwen5
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    tasks = load_tasks(a.fold, a.limit)
    d = OUT / a.name
    d.mkdir(parents=True, exist_ok=True)
    shared = {"train_secs": 0.0, "gen_secs": 0.0, "obst_secs": 0.0}
    ad = None if a.arm == "frozen" else a.adapter
    if ad and (K.LAB / ad / "train_info.json").exists():
        shared["train_secs"] = float(json.loads((K.LAB / ad / "train_info.json").read_text())["seconds_total"])
    if a.arm in ("act", "unrel", "frozen"):              # the obstruction comes from the law's own failed completion
        shared["obst_secs"] = sum(r["obst_secs"] for r in tasks)
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / ad) if ad else None)
    shots = few_shot(a.fold) if a.arm == "frozen" else ""
    obst = {r["id"]: r["obst"] for r in tasks}
    if a.arm == "unrel":                                 # another law's obstruction (the next task of the list)
        obst = {r["id"]: tasks[(i + 1) % len(tasks)]["obst"] for i, r in enumerate(tasks)}
    prompts = [shots + prompt(a.arm, r["law"], obst[r["id"]]) for r in tasks]
    t0 = time.time()
    props = {}
    for c0 in range(0, len(tasks), a.gen_batch):
        outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=a.max_new, seed=a.seed * 100 + 3,
                              alphabet=ALPHABET, budget=30000)
        for r, o in zip(tasks[c0:c0 + a.gen_batch], outs):
            props[r["id"]] = [x.strip().split("\n")[0].strip() for x in o]
    shared["gen_secs"] = time.time() - t0
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "arm": a.arm, "adapter": a.adapter, "seed": a.seed,
                                                  "prompt": PROMPT_ID, "proposals": props}))        # before any check
    cands, laws, n_parsed = {}, {}, 0
    for r in tasks:
        laws[r["id"]] = parse_law(r["law"])
        seen, cs = set(), []
        for x in props[r["id"]]:
            E = parse_rules(x)
            if E is None or x in seen:
                continue
            seen.add(x)
            cs.append((x, E))
        n_parsed += len(cs)
        cands[r["id"]] = cs
    per = pipeline(cands, laws, d, a)
    hit = sum(1 for r in tasks if any(x == r["target"] or x.split(" ; ")[0] == r["G"] for x in props[r["id"]]))
    return summarise(a, a.name, a.arm, tasks, per, shared,
                     {"proposals": sum(len(v) for v in props.values()), "distinct_parsed": n_parsed,
                      "tasks_with_the_stored_law_proposed": hit, "adapter": a.adapter, "k": a.k})


def random_term(rng, leaves: int, nv: int):
    if leaves == 1:
        return rng.randrange(nv)
    k = rng.randint(1, leaves - 1)
    return (random_term(rng, k, nv), random_term(rng, leaves - k, nv))


def cmd_control(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    tasks = load_tasks(a.fold, a.limit)
    name = a.name or f"{a.kind}_f{a.fold}"
    d = OUT / name
    d.mkdir(parents=True, exist_ok=True)
    shared = {"train_secs": 0.0, "gen_secs": 0.0, "obst_secs": 0.0}
    laws = {r["id"]: parse_law(r["law"]) for r in tasks}
    extra = {}
    if a.kind in ("vampire", "twee"):
        from p8 import prov8
        if a.kind == "vampire":
            jobs = [gen8.b_job(r["id"], [laws[r["id"]]], a.direct_secs) for r in tasks]
        else:
            jobs = [prov8.twee_job(r["id"], laws[r["id"]], (), None, a.direct_secs) for r in tasks]
        res = T.run_batch(jobs, d / "direct.jsonl", a.workers, lambda *x: None)
        st, per = {}, {}
        for r in tasks:
            rec = res.get(r["id"], {})
            s = gen8.status_of(rec) if a.kind == "vampire" else str(rec.get("status"))
            st[s] = st.get(s, 0) + 1
            per[r["id"]] = {"exact_secs": 0.0, "judge_secs": float(rec.get("secs") or 0.0), "exact": False,
                            "settled": s in ("saturates", "Satisfiable", "CounterSatisfiable"), "how": a.kind, "checked": 1}
        extra = {"direct_secs": a.direct_secs, "statuses": st}
        return summarise(a, name, a.kind, tasks, per, shared, extra)
    t0 = time.time()
    cands = {}
    if a.kind == "grammar":
        for r in tasks:
            cands[r["id"]] = [(show_law(G), [G]) for _, G in S8.generalisations(laws[r["id"]], 40)]
    elif a.kind == "enum":
        for r in tasks:
            seen, level, out = {laws[r["id"]]}, [laws[r["id"]]], []
            for _ in range(a.depth):
                nxt = []
                for Lc in level:
                    for _, G in S8.generalisations(Lc, 40):
                        if G not in seen and len(out) < a.cap:
                            seen.add(G)
                            nxt.append(G)
                            out.append((show_law(G), [G]))
                level = nxt
            cands[r["id"]] = out
    elif a.kind == "randgen":
        rng = random.Random(a.seed)
        for r in tasks:
            out = []
            for _ in range(a.k):
                G = laws[r["id"]]
                for _ in range(rng.randint(1, 4)):
                    gs = S8.generalisations(G, 40)
                    if not gs:
                        break
                    G = rng.choice(gs)[1]
                if G != laws[r["id"]]:
                    out.append((show_law(G), [G]))
            cands[r["id"]] = out
    elif a.kind == "randsys":
        sy = systems()
        fj = json.loads((OUT / "families.json").read_text())
        shapes = [rules for g, rules in sy.items() if fj["fold"][fj["family"][g]] != a.fold]
        rng = random.Random(a.seed)
        for r in tasks:
            out = []
            for _ in range(a.k):
                E = []
                for t in rng.choice(shapes)[:3]:                       # the number of rules and their sizes
                    l, rr = rule_of(t)
                    Tm = random_term(rng, kb9.size(l), max(2, nvars(l)))
                    if kb9.is_var(rr):
                        if 0 in kb9.occ(Tm):
                            E.append(canon(0, Tm))
                    else:
                        E.append(canon(Tm, random_term(rng, kb9.size(rr), max(1, nvars(rr)))))
                if E:
                    out.append((" ; ".join(show_law(e) for e in E), E))
            cands[r["id"]] = out
    shared["gen_secs"] = time.time() - t0
    (d / "proposals.json").write_text(json.dumps({"written": K.now(), "kind": a.kind, "seed": a.seed,
                                                  "proposals": {t: [x for x, _ in cs] for t, cs in cands.items()}}))
    per = pipeline(cands, laws, d, a)
    extra = {"candidates": sum(len(v) for v in cands.values()), "depth": a.depth if a.kind == "enum" else None, "k": a.k}
    return summarise(a, name, a.kind, tasks, per, shared, extra)


def readings(name: str, ids=None) -> dict:
    """the two readings of a run on the tasks `ids` (default all): acceptance as stated (exact or judge) and exact-only
    acceptance (the judge is then paid only for the confirmation of exact acceptances).  Shared costs (training,
    generation, obstruction) are charged in proportion to the number of tasks."""
    pj = json.loads((OUT / name / "per_task.json").read_text())
    per, shared = pj["per"], pj["shared"]
    use = [t for t in per if ids is None or t in ids]
    share = len(use) / max(1, len(per)) * sum(shared.values())
    direct = any(per[t]["how"] in ("vampire", "twee") for t in use)
    full = share + sum(per[t]["exact_secs"] + per[t]["judge_secs"] for t in use)
    st = sum(1 for t in use if per[t]["settled"])
    if direct:
        return {"n": len(use), "settled": st, "secs": full, "settled_x": st, "secs_x": full}
    stx = sum(1 for t in use if per[t]["settled"] and per[t]["exact"])
    cx = share + sum(per[t]["exact_secs"] + (per[t]["judge_secs"] if per[t]["exact"] else 0.0) for t in use)
    return {"n": len(use), "settled": st, "secs": full, "settled_x": stx, "secs_x": cx}


def cmd_table(a):
    rows = [json.loads(f.read_text()) for f in sorted(OUT.glob("*/summary.json"))]
    rows = [s for s in rows if (a.fold < 0 or s["fold"] == a.fold) and s["name"].startswith(a.prefix)]
    hdr = (f"{'run':<20}{'arm':<9}{'f':>2}{'sd':>3}{'tasks':>6}{'settled':>8}{'targets':>9}  {'by steps 1..5 (settled/tasks)':<32}"
           f"{'train':>6}{'gen':>5}{'obst':>5}{'exact':>6}{'judge':>7}{'total s':>8}{'/1000s':>8} | {'exact-only':>10}{'secs':>7}{'/1000s':>8}")
    print(hdr)
    for s in sorted(rows, key=lambda s: (s["fold"], s["name"])):
        by = " ".join(f"{v[1]}/{v[0]}" for v in s["by_steps"].values())
        rd = readings(s["name"])
        print(f"{s['name']:<20}{s['arm']:<9}{s['fold']:>2}{s['seed']:>3}{s['tasks']:>6}{s['settled']:>8}"
              f"{str(s['targets_settled']) + '/' + str(s['targets']):>9}  {by:<32}{s['train_secs']:>6.0f}{s['gen_secs']:>5.0f}"
              f"{s['obst_secs']:>5.0f}{s['exact_secs']:>6.0f}{s['judge_secs']:>7.0f}{s['total_secs']:>8.0f}{s['settled_per_1000s']:>8.1f} | "
              f"{rd['settled_x']:>10}{rd['secs_x']:>7.0f}{1000 * rd['settled_x'] / max(rd['secs_x'], 1e-9):>8.1f}")
    # the deep residual: tasks that the one-step grammar of the same fold did not settle
    for f in sorted({s["fold"] for s in rows}):
        gf = OUT / f"grammar_f{f}" / "per_task.json"
        if not gf.exists():
            continue
        g = json.loads(gf.read_text())["per"]
        deep = {t for t, p in g.items() if not p["settled"]}
        print(f"\nfold {f}: deep residual = the {len(deep)} tasks that the one-step grammar did not settle (of {len(g)})")
        print(f"{'run':<20}{'arm':<9}{'tasks':>6}{'settled':>8}{'secs':>8}{'/1000s':>8} | {'exact-only':>10}{'secs':>7}{'/1000s':>8}")
        for s in sorted((s for s in rows if s["fold"] == f), key=lambda s: s["name"]):
            rd = readings(s["name"], deep)
            if not rd["n"]:
                continue
            print(f"{s['name']:<20}{s['arm']:<9}{rd['n']:>6}{rd['settled']:>8}{rd['secs']:>8.0f}{1000 * rd['settled'] / max(rd['secs'], 1e-9):>8.1f} | "
                  f"{rd['settled_x']:>10}{rd['secs_x']:>7.0f}{1000 * rd['settled_x'] / max(rd['secs_x'], 1e-9):>8.1f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["collect", "families", "build", "deep", "rowsl", "run", "control", "table"])
    ap.add_argument("--testset", default="std", choices=["std", "deep"])
    ap.add_argument("--cap-test", dest="cap_test", type=int, default=12, help="test laws per target (std test set)")
    ap.add_argument("--prefix", default="", help="table: only the runs whose name starts with this")
    ap.add_argument("--deep-leaves", dest="deep_leaves", type=int, default=20)
    ap.add_argument("--minutes", type=float, default=6.0, help="deep: time box of the search for deep laws")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--folds", type=int, default=3)
    ap.add_argument("--per", type=int, default=3, help="build: draws per system and number of steps")
    ap.add_argument("--tiny", type=int, default=4, help="build: the ledger holds every system with at most this many leaves")
    ap.add_argument("--cap-target", dest="cap_target", type=int, default=40)
    ap.add_argument("--fold", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--name", default="")
    ap.add_argument("--arm", default="act", choices=["act", "facts", "unrel", "frozen"])
    ap.add_argument("--kind", default="vampire", choices=["vampire", "twee", "randsys", "randgen", "grammar", "enum"])
    ap.add_argument("--judge", default="all", choices=["all", "exact"])
    ap.add_argument("--kw", default="std", choices=["std", "fast"], help="limits of the exact check: 1 s or 0.3 s per completion")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--t", type=float, default=1.0, help="judge time limit per query on proposals without an exact certificate")
    ap.add_argument("--t-confirm", dest="t_confirm", type=float, default=5.0)
    ap.add_argument("--direct-secs", dest="direct_secs", type=float, default=10.0)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--cap", type=int, default=600, help="enum: candidates per task")
    ap.add_argument("--max-new", dest="max_new", type=int, default=96)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=12)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd in ("table", "deep") and "--fold" not in (argv or sys.argv):
        a.fold = -1
    TESTSET["name"] = a.testset
    TESTSET["cap"] = a.cap_test
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
