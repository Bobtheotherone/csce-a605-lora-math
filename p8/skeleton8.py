"""Phase 8: proof skeletons.  The dominators of the final step of a refutation DAG as training targets.

A refutation is a DAG of inference steps (p8.tptp.proof_steps: name, formula, rule, parents).  A step d DOMINATES the
final $false when every path from a virtual source (joined to a chosen set of input clauses) to $false passes through
d.  Dominators form a chain, so they come with an order: the waypoints of the proof.

Which inputs the virtual source is joined to matters:
  roots = the AXIOM inputs (the law)   -> the Skolem-free unit equations every derivation path from the law to $false
                                          passes through.  This is the definition used for skeletons.
  roots = ALL inputs                   -> the negated conjecture (sK0 != sK1) reaches $false through Skolem clauses
                                          only, so no Skolem-free equation can dominate; kept as a measured control
                                          (field n_dom_allinputs).

Commands (all output under runs8/agents/skeleton/, non-target laws only, firewall asserted):
  python -m p8.skeleton8 skel       skeletons_<S>.jsonl: per proof the ordered dominators and per-lemma features
  python -m p8.skeleton8 stats      stats.json + a printed table
  python -m p8.skeleton8 rows       skel_rows.json / skel_rows_dev.json (prompt p8step-v1, target = next dominator)
  python -m p8.skeleton8 pilotset   pilot_set.json: 40 held-out laws, dominator / random / bare candidate lists
  python -m p8.skeleton8 pilot --arm dom|rand|bare --tag T     one arm of the pilot (p8.chain.legs, b = 1 s)
  python -m p8.skeleton8 table --tag T                          pilot_table_<T>.json + a printed table
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import random
import re
import statistics
import time

from protected.phase5.terms5 import canon, parse_law, show_law
from p8 import common as K
from p8 import steps8 as S8
from p8 import tptp as T

OUT = K.LAB / "runs8" / "agents" / "skeleton"
DATA = K.LAB / "runs8" / "data"
SRC = "<source>"
PRE_RULES = {"file", "introduced", "cnf_transformation", "negated_conjecture", "ennf_transformation", "rectify",
             "flattening", "skolemisation", "skolemize", "nnf_transformation"}
STRATS = ("D10", "LRS")


# ------------------------------------------------------------------ dominators
def idoms(parents: dict, roots) -> dict:
    """parents: {node: [parent nodes]} (edges run parent -> child); roots: the nodes the virtual source SRC is joined
    to.  Returns {node: immediate dominator} for every node reachable from SRC (SRC maps to itself).
    Iterative algorithm of Cooper, Harvey and Kennedy over a reverse postorder; on a DAG the first pass is final."""
    children = collections.defaultdict(list)
    for n, ps in parents.items():
        for p in ps:
            children[p].append(n)
    roots = [r for r in dict.fromkeys(roots)]
    children[SRC] = list(roots)
    post, seen = [], {SRC}
    stack = [(SRC, iter(children[SRC]))]
    while stack:
        n, it = stack[-1]
        for c in it:
            if c not in seen:
                seen.add(c)
                stack.append((c, iter(children.get(c, ()))))
                break
        else:
            post.append(n)
            stack.pop()
    rpo = post[::-1]
    num = {n: i for i, n in enumerate(rpo)}
    rootset = set(roots)
    preds = {n: [p for p in parents.get(n, ()) if p in num] + ([SRC] if n in rootset else []) for n in rpo[1:]}
    idom = {SRC: SRC}

    def meet(a, b):
        while a != b:
            while num[a] > num[b]:
                a = idom[a]
            while num[b] > num[a]:
                b = idom[b]
        return a

    changed = True
    while changed:
        changed = False
        for n in rpo[1:]:
            new = None
            for p in preds[n]:
                if p in idom:
                    new = p if new is None else meet(new, p)
            if new is not None and idom.get(n) != new:
                idom[n] = new
                changed = True
    return idom


def dominators(parents: dict, roots, sink) -> list:
    """the dominators of sink (sink included, SRC excluded), from the source side to the sink; [] if unreachable."""
    idom = idoms(parents, roots)
    if sink not in idom:
        return []
    out, n = [], sink
    while n != SRC:
        out.append(n)
        n = idom[n]
    return out[::-1]


def dominators_brute(parents: dict, roots, sink) -> set:
    """reference implementation: d dominates sink iff removing d cuts every path from the roots to sink."""
    children = collections.defaultdict(list)
    nodes = set(parents) | set(roots) | {sink}
    for n, ps in parents.items():
        for p in ps:
            children[p].append(n)
            nodes.add(p)

    def reach(removed):
        seen, stack = set(), [r for r in roots if r != removed]
        while stack:
            n = stack.pop()
            if n in seen or n == removed:
                continue
            seen.add(n)
            stack.extend(children.get(n, ()))
        return sink in seen

    if not reach(None):
        return set()
    return {d for d in nodes if d == sink or not reach(d)}


# ------------------------------------------------------------------ refutation DAGs
_ROLE = re.compile(r"(?m)^fof\((f\d+),(\w+),")


def proof_graph(proof_text: str) -> dict:
    """the refutation core as a DAG: steps (proof order), parents, sink ($false), axiom inputs, all inputs."""
    k = proof_text.rfind("SZS output start Proof")
    roles = dict(_ROLE.findall(proof_text[k:] if k >= 0 else proof_text))
    steps = T.refutation_core(T.proof_steps(proof_text))
    by = {s[0]: s for s in steps}
    sink = next((s[0] for s in reversed(steps) if s[1].strip() == "$false"), None)
    parents = {s[0]: [p for p in s[3] if p in by] for s in steps}
    axioms = [s[0] for s in steps if s[2] == "file" and roles.get(s[0]) == "axiom"]
    inputs = [s[0] for s in steps if not parents[s[0]]]
    return {"steps": steps, "parents": parents, "sink": sink, "axioms": axioms, "inputs": inputs}


def node_eq(formula: str):
    """canonical Skolem-free positive unit equation of a step, or None."""
    u = T.parse_unit(formula)
    if u is None or not u[2] or T.has_skolem(u[0]) or T.has_skolem(u[1]):
        return None
    return canon(u[0], u[1])


def sym_text(eq) -> str:
    """orientation-free text of an equation (the smaller of the two canonical orientations)."""
    return min(show_law(canon(eq[0], eq[1])), show_law(canon(eq[1], eq[0])))


def collapse_equivalent(text: str) -> bool:
    """one side is a variable that does not occur in the other side: such an equation implies x = y in one step
    (x = t and x' = t give x = x'), so it is equivalent to the goal and is no easier to prove than the goal."""
    from protected.phase5.terms5 import variables
    l, r = parse_law(text)
    return (isinstance(l, int) and l not in variables(r)) or (isinstance(r, int) and r not in variables(l))


def analyse(proof_text: str, law_text: str = None):
    """Skeleton and lemma features of one refutation.  Returns None when the text has no $false step, else
    {"n_core", "dominators": [equation text, law side first], "collapse_dom": x = y is a dominator,
     "n_dom_allinputs": Skolem-free unit dominators when the source is joined to every input (control),
     "lemmas": [{"eq", "depth", "pos", "desc", "last3", "dom", "size", "collapse"}]}.
    A lemma is a Skolem-free positive unit equation derived by an inference, other than the law itself.
    depth = longest path from an input; desc = number of descendants in the core; last3 = a step in the last third
    of the core (proof order) has it as a parent; dom = one of its steps dominates $false from the axioms."""
    g = proof_graph(proof_text)
    steps, parents, sink = g["steps"], g["parents"], g["sink"]
    if sink is None:
        return None
    law_sym = sym_text(parse_law(law_text)) if law_text else None
    order = [s[0] for s in steps]
    idx = {n: i for i, n in enumerate(order)}
    n = len(order)
    children = {x: [] for x in order}
    for x in order:
        for p in parents[x]:
            children[p].append(x)
    indeg = {x: len(parents[x]) for x in order}
    depth = {x: 0 for x in order}
    queue = [x for x in order if indeg[x] == 0]
    while queue:
        a = queue.pop()
        for c in children[a]:
            depth[c] = max(depth[c], depth[a] + 1)
            indeg[c] -= 1
            if indeg[c] == 0:
                queue.append(c)

    def n_desc(x):
        seen, stack = set(), list(children[x])
        while stack:
            y = stack.pop()
            if y not in seen:
                seen.add(y)
                stack.extend(children[y])
        return len(seen)

    dom_ax = dominators(parents, g["axioms"], sink)
    dom_all = dominators(parents, g["inputs"], sink)
    domset = set(dom_ax)
    late = {p for x in order[(2 * n) // 3:] for p in parents[x]}
    lem, name_text = {}, {}
    for name, f, rule, ps in steps:
        if rule in PRE_RULES:
            continue
        eq = node_eq(f)
        if eq is None or (law_sym is not None and sym_text(eq) == law_sym):
            continue
        text = show_law(eq)
        name_text[name] = text
        rec = {"eq": text, "depth": depth[name], "pos": round(idx[name] / n, 3), "desc": n_desc(name),
               "last3": name in late, "dom": name in domset, "size": S8.eq_size(text),
               "collapse": isinstance(eq[0], int) and isinstance(eq[1], int)}
        if text in lem:                                             # the same equation derived twice: merge
            old = lem[text]
            old["dom"] = old["dom"] or rec["dom"]
            old["last3"] = old["last3"] or rec["last3"]
            old["desc"] = max(old["desc"], rec["desc"])
        else:
            lem[text] = rec
    doms = []
    for name in dom_ax:
        t = name_text.get(name)
        if t is not None and not lem[t]["collapse"] and t not in doms:
            doms.append(t)
    return {"n_core": n, "dominators": doms,
            "collapse_dom": any(name_text.get(x) is not None and lem[name_text[x]]["collapse"] for x in dom_ax),
            "n_dom_allinputs": sum(1 for x in dom_all if x in name_text),
            "lemmas": list(lem.values())}


# ------------------------------------------------------------------ data
def pid(law_text: str) -> str:
    return "P" + hashlib.sha1(law_text.encode()).hexdigest()[:12]


def load_laws() -> dict:
    """{proof id: proof_rows record}; asserts the firewall for every law."""
    rows = json.loads((DATA / "proof_rows.json").read_text())
    bad = K.firewall_keys()
    for r in rows:
        assert K.key(parse_law(r["law"])) not in bad, "target or calibration law in the training material"
    return {pid(r["law"]): r for r in rows}


def read_skeletons(strategy: str) -> list:
    p = OUT / f"skeletons_{strategy}.jsonl"
    return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []


def cmd_skel(a):
    laws = load_laws()
    OUT.mkdir(parents=True, exist_ok=True)
    done = {s: {r["id"] for r in read_skeletons(s)} for s in STRATS}
    secs_file = OUT / "prove_secs.json"
    secs = json.loads(secs_file.read_text()) if secs_file.exists() else {}
    t0, n_new, stopped = time.time(), 0, False
    fh = {s: open(OUT / f"skeletons_{s}.jsonl", "a", encoding="utf-8") for s in STRATS}
    with open(DATA / "prove_clean_t5.jsonl", encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            i, s = rec["id"].split("|")
            if i not in laws or s not in STRATS:
                continue
            secs.setdefault(i, {})[s] = rec.get("secs") if rec.get("status") == "Theorem" else None
            if rec.get("status") != "Theorem" or i in done[s]:
                continue
            if time.time() - t0 > a.max_secs:
                stopped = True
                break
            an = analyse(rec["proof"], laws[i]["law"])
            if an is None:
                continue
            an.update({"id": i, "strategy": s, "law": laws[i]["law"], "secs": rec.get("secs")})
            fh[s].write(json.dumps(an) + "\n")
            n_new += 1
    for h in fh.values():
        h.close()
    secs_file.write_text(json.dumps(secs))
    print(json.dumps({"time": K.now(), "new": n_new, "stopped_early": stopped,
                      "have": {s: len(read_skeletons(s)) for s in STRATS}, "wall": round(time.time() - t0, 1)}))


def _mean(xs):
    return round(statistics.fmean(xs), 3) if xs else None


def cmd_stats(a):
    small = S8.eq_size("x*y = z*w")
    named = {"x*x = x": "idempotent", "x*y = x": "left projection", "x*y = y": "right projection",
             "x*y = z*w": "constant product", "x*y = x*z": "left factor only", "x*y = z*y": "right factor only",
             "x*x = y*y": "constant squares", "x*y = y*x": "commutative"}
    named = {sym_text(parse_law(k)): v for k, v in named.items()}
    res = {"time": K.now(), "small_threshold_eq_size": small, "by_strategy": {}}
    for s in STRATS:
        sk = read_skeletons(s)
        nd = [len(r["dominators"]) for r in sk]
        hist = collections.Counter(min(k, 5) for k in nd)
        dom_l, oth_l, rel, keep, tot = [], [], [], 0, 0
        top, pat, as_lemma, nd_inf = collections.Counter(), collections.Counter(), collections.Counter(), []
        for r in sk:
            ls = S8.eq_size(r["law"])
            for w in r["lemmas"]:
                if w["collapse"]:
                    continue
                w["ceq"] = collapse_equivalent(w["eq"])
                (dom_l if w["dom"] else oth_l).append(w)
            for k in {sym_text(parse_law(w["eq"])) for w in r["lemmas"] if not w["collapse"]} & set(named):
                as_lemma[named[k]] += 1
            nd_inf.append(sum(1 for w in r["dominators"] if not collapse_equivalent(w)))
            syms = {sym_text(parse_law(w)) for w in r["dominators"]}
            for w in syms:
                top[w] += 1
                if w in named:
                    pat[named[w]] += 1
            if any(S8.eq_size(w) <= small for w in r["dominators"]):
                pat["any dominator of eq size <= %d" % small] += 1
            for w in r["dominators"]:
                tot += 1
                rel.append(S8.eq_size(w) / ls)
                keep += S8.eq_size(w) <= 2.0 * ls

        def feats(ws):
            return {"n": len(ws), "mean_size": _mean([w["size"] for w in ws]),
                    "median_size": statistics.median([w["size"] for w in ws]) if ws else None,
                    "share_small": _mean([w["size"] <= small for w in ws]),
                    "share_collapse_equivalent": _mean([w["ceq"] for w in ws]),
                    "mean_depth": _mean([w["depth"] for w in ws]), "mean_pos": _mean([w["pos"] for w in ws]),
                    "mean_desc": _mean([w["desc"] for w in ws]), "share_last3": _mean([w["last3"] for w in ws])}
        res["by_strategy"][s] = {
            "proofs": len(sk), "mean_core_steps": _mean([r["n_core"] for r in sk]),
            "dominators_per_proof_mean": _mean(nd), "dominators_per_proof_median": statistics.median(nd) if nd else None,
            "dominators_per_proof_hist_0_1_2_3_4_5plus": [hist.get(k, 0) for k in range(6)],
            "share_proofs_with_a_dominator": _mean([k > 0 for k in nd]),
            "informative_dominators_per_proof_mean": _mean(nd_inf),
            "share_proofs_with_an_informative_dominator": _mean([k > 0 for k in nd_inf]),
            "proofs_with_named_equation_as_lemma": dict(as_lemma.most_common()),
            "share_proofs_where_x_eq_y_dominates": _mean([r["collapse_dom"] for r in sk]),
            "unit_dominators_with_all_inputs_as_roots_total": sum(r["n_dom_allinputs"] for r in sk),
            "lemmas_per_proof_mean": _mean([sum(1 for w in r["lemmas"] if not w["collapse"]) for r in sk]),
            "dominator_lemmas": feats(dom_l), "other_lemmas": feats(oth_l),
            "dominator_size_over_law_size_mean": _mean(rel),
            "share_dominators_within_2x_law_size": round(keep / tot, 3) if tot else None,
            "proofs_with_named_dominator": {k: [v, round(v / len(sk), 4)] for k, v in pat.most_common()} if sk else {},
            "top_dominators_by_proofs": top.most_common(15)}
    (OUT / "stats.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


# ------------------------------------------------------------------ training rows
def skeleton_rows(law_text: str, doms: list, max_factor: float = 2.0, drop_ceq: bool = True) -> list:
    """rows in the format of p8.steps8: the target is the next dominator given the law and the earlier dominators
    (the same size filter as steps8.build: equation size at most max_factor times the law's).
    drop_ceq (reviewer's fix, 2026-11-16): a collapse-equivalent dominator (x = T with x not in T) is equivalent to
    x = y, which every leg already has as a disjunct, so it is useless as a cut and can slow a leg down
    (pilot_diag2_c1.json); it is dropped as a target and as a context line, as p8.steps8_v2.usable does."""
    lim = max_factor * S8.eq_size(law_text)
    ds = [w for w in doms if S8.eq_size(w) <= lim and set(w) <= S8.ALPHABET
          and not (drop_ceq and collapse_equivalent(w))]
    return [{"prompt": S8.prompt(law_text, ds[:j]), "target": w, "law": law_text, "ceq": collapse_equivalent(w)}
            for j, w in enumerate(ds)]


def cmd_rows(a):
    laws = load_laws()                                              # asserts the firewall
    bad = K.firewall_keys()
    # leakage fix (2026-11-16): no row for a law, and no dominator line, whose duality class is in the phase-5 HARD
    # development pool (it contains runs8/sets/dev.json, the laws the arms are evaluated on)
    pool = {K.key(parse_law(t)) for _, t in K.dev_laws("train", ("HARD",))}
    tr, dv, seen, per, n_pool = [], [], set(), collections.Counter(), collections.Counter()
    for s in STRATS:
        for r in read_skeletons(s):
            assert r["id"] in laws and laws[r["id"]]["law"] == r["law"]
            assert K.key(parse_law(r["law"])) not in bad, "target or calibration law in a skeleton row"
            if K.key(parse_law(r["law"])) in pool:
                n_pool["laws_skipped"] += 1
                continue
            doms = [w for w in r["dominators"] if K.key(parse_law(w)) not in pool]
            n_pool["dominators_dropped"] += len(r["dominators"]) - len(doms)
            for e in skeleton_rows(r["law"], doms, drop_ceq=not a.keep_ceq):
                k = (e["prompt"], e["target"])
                if k in seen:
                    continue
                seen.add(k)
                e["strategy"] = s
                (dv if S8.is_dev(r["law"]) else tr).append(e)
                per[r["law"]] += 1
    (OUT / "skel_rows.json").write_text(json.dumps(tr, indent=0))
    (OUT / "skel_rows_dev.json").write_text(json.dumps(dv, indent=0))
    info = {"prompt": S8.PROMPT_ID, "time": K.now(), "train_rows": len(tr), "dev_rows": len(dv),
            "train_laws": len({e["law"] for e in tr}), "dev_laws": len({e["law"] for e in dv}),
            "train_rows_collapse_equivalent_target": sum(e["ceq"] for e in tr),
            "dev_rows_collapse_equivalent_target": sum(e["ceq"] for e in dv),
            "train_rows_informative_target": sum(not e["ceq"] for e in tr),
            "train_laws_informative_target": len({e["law"] for e in tr if not e["ceq"]}),
            "laws_total": len(laws), "rows_per_law_max": max(per.values()) if per else 0,
            "proof_rows_sha256": K.sha_file(DATA / "proof_rows.json"),
            "skel_rows_sha256": K.sha_file(OUT / "skel_rows.json"),
            "skel_rows_dev_sha256": K.sha_file(OUT / "skel_rows_dev.json"),
            "firewall": "asserted with p8.common.firewall_keys for every law of proof_rows.json and every row",
            "collapse_equivalent_targets": "kept" if a.keep_ceq else "dropped (targets and context lines)",
            "hard_dev_pool_exclusion": dict(n_pool),
            "split": "p8.steps8.is_dev"}
    (OUT / "skel_rows_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info))
    if tr:
        print("example:\n" + tr[-1]["prompt"] + " " + tr[-1]["target"])


# ------------------------------------------------------------------ pilot
def _pool_clean():
    """held-out (steps8.is_dev) laws of proof_rows.json with their clean proof (D10 when there is one)."""
    laws = load_laws()
    secs = json.loads((OUT / "prove_secs.json").read_text())
    sk = {}
    for s in reversed(STRATS):
        for r in read_skeletons(s):
            if S8.is_dev(r["law"]):
                sk[r["id"]] = r
    hard = {}
    for i in sk:
        d10 = (secs.get(i) or {}).get("D10")
        hard[i] = d10 if d10 is not None else 5.0
    return sk, hard, sum(1 for i in laws if S8.is_dev(laws[i]["law"]))


_LID = re.compile(r'\{"id": "(L\d{4})"')


def _pool_dev():
    """held-out development laws of runs8/sets/dev.json, ids below L0300 ONLY, with a portfolio-mode proof
    (runs8/probe/triv_tier1.jsonl, triv_tier2.jsonl); records of other ids are skipped without being parsed."""
    laws = json.loads((K.LAB / "runs8" / "sets" / "dev.json").read_text())["laws"]
    bad = K.firewall_keys()
    sk, hard = {}, {}
    for nm in ("triv_tier1.jsonl", "triv_tier2.jsonl"):
        with open(K.LAB / "runs8" / "probe" / nm, encoding="utf-8") as f:
            for line in f:
                m = _LID.match(line)
                if not m or m.group(1) >= "L0300" or m.group(1) in sk:
                    continue
                rec = json.loads(line)
                i = rec["id"]
                if rec.get("status") != "Theorem":
                    continue
                assert K.key(parse_law(laws[i])) not in bad, "target law in the development set"
                an = analyse(rec["proof"], laws[i])
                if an is None:
                    continue
                an.update({"id": i, "strategy": "portfolio:" + nm.split(".")[0], "law": laws[i], "secs": rec.get("secs")})
                sk[i], hard[i] = an, rec.get("secs") or 0.0
    return sk, hard, sum(1 for i in laws if i < "L0300")


def _set_file(a):
    return OUT / (f"pilot_set_{a.set}" + ("_noceq" if getattr(a, "noceq", False) else "") + ".json")


def cmd_pilotset(a):
    """--noceq (reviewer's variant, 2026-11-16): collapse-equivalent equations are removed from BOTH candidate lists
    (dominators and the random lemmas), so that neither arm carries candidates that are equivalent to x = y."""
    sk, hard, n_pool = _pool_dev() if a.set == "dev" else _pool_clean()
    ok = (lambda w: not collapse_equivalent(w)) if a.noceq else (lambda w: True)
    elig = []
    for i, r in sk.items():
        lem = [w["eq"] for w in r["lemmas"] if not w["collapse"] and ok(w["eq"])]
        doms = [w for w in r["dominators"] if ok(w)]
        if doms and len(lem) > len(doms):
            elig.append((-hard[i], i, lem, doms))
    elig.sort()
    rng = random.Random(a.seed)
    out = {}
    for neg, i, lem, doms in elig[:a.n]:
        r = sk[i]
        rnd = rng.sample(lem, len(doms))
        out[i] = {"law": r["law"], "proof_strategy": r["strategy"], "hardness_secs": -neg, "n_lemmas": len(lem),
                  "dom": doms, "rand": rnd, "bare": [],
                  "dom_collapse_equivalent": sum(collapse_equivalent(w) for w in doms),
                  "rand_collapse_equivalent": sum(collapse_equivalent(w) for w in rnd),
                  "rand_overlap": len(set(rnd) & set(doms))}
    rule = {"clean": "held-out (steps8.is_dev) laws of proof_rows.json; hardness = D10 seconds of the stored proof "
                     "(timeout counted as 5 s)",
            "dev": "laws of runs8/sets/dev.json with id below L0300 and a portfolio-mode proof in runs8/probe/"
                   "triv_tier1/2.jsonl; hardness = the portfolio's seconds"}[a.set]
    res = {"time": K.now(), "set": a.set, "seed": a.seed, "pool_laws": n_pool, "with_proof": len(sk),
           "with_a_dominator": sum(1 for r in sk.values() if r["dominators"]),
           "eligible": len(elig), "selected": len(out), "noceq": bool(a.noceq),
           "rule": rule + "; eligible = at least one dominator and more lemmas than dominators; the %d hardest" % a.n,
           "laws": out}
    _set_file(a).write_text(json.dumps(res, indent=1))
    hs = [v["hardness_secs"] for v in out.values()]
    print(json.dumps({k: v for k, v in res.items() if k != "laws"}))
    if out:
        print("hardness secs of the selection: max %.2f median %.2f min %.2f; candidates per law mean %.2f; "
              "collapse-equivalent per law: dom %.2f rand %.2f; overlap mean %.2f"
              % (max(hs), statistics.median(hs), min(hs), _mean([len(v["dom"]) for v in out.values()]),
                 _mean([v["dom_collapse_equivalent"] for v in out.values()]),
                 _mean([v["rand_collapse_equivalent"] for v in out.values()]),
                 _mean([v["rand_overlap"] for v in out.values()])))


def cmd_pilot(a):
    from p8 import chain as C
    sel = json.loads(_set_file(a).read_text())["laws"]
    bad = K.firewall_keys()
    for r in sel.values():
        assert K.key(parse_law(r["law"])) not in bad
    states = {i: C.new_state(r["law"]) for i, r in sel.items()}
    cands = {i: [parse_law(w) for w in r[a.arm]] for i, r in sel.items()}
    t0 = time.time()
    C.legs(states, cands, a.b, OUT / "pilot" / a.tag, a.arm, workers=2, max_rounds=a.rounds, strategies=("D10",))
    res = {"time": K.now(), "set": a.set, "arm": a.arm, "b": a.b, "strategies": ["D10"], "max_rounds": a.rounds,
           "wall": round(time.time() - t0, 1),
           "laws": {i: {"solved": s["solved"], "legs": s["legs"], "secs": s["secs"], "n_cands": len(cands[i]),
                        "cuts": [show_law(c) for c in s["cuts"]]} for i, s in states.items()}}
    (OUT / f"pilot_{a.tag}_{a.arm}.json").write_text(json.dumps(res, indent=1))
    v = list(res["laws"].values())
    print(json.dumps({"arm": a.arm, "laws": len(v), "solved": sum(x["solved"] for x in v),
                      "legs": sum(x["legs"] for x in v), "secs": round(sum(x["secs"] for x in v), 2),
                      "wall": res["wall"]}))


def cmd_table(a):
    arms = {}
    for arm in ("dom", "rand", "bare"):
        p = OUT / f"pilot_{a.tag}_{arm}.json"
        if p.exists():
            arms[arm] = json.loads(p.read_text())
    rows = []
    for arm, d in arms.items():
        v = list(d["laws"].values())
        ok = [x for x in v if x["solved"]]
        rows.append({"arm": arm, "laws": len(v), "solved": len(ok), "legs": sum(x["legs"] for x in v),
                     "prover_secs": round(sum(x["secs"] for x in v), 2),
                     "secs_per_solved": round(sum(x["secs"] for x in v) / len(ok), 3) if ok else None,
                     "cuts_proved": sum(len(x["cuts"]) for x in v), "candidates": sum(x["n_cands"] for x in v),
                     "laws_with_a_cut": sum(1 for x in v if x["cuts"]), "wall": d["wall"], "time": d["time"]})
    pair = {}
    if "dom" in arms and "rand" in arms:
        A, B = arms["dom"]["laws"], arms["rand"]["laws"]
        both = [i for i in A if A[i]["solved"] and B[i]["solved"]]
        pair = {"both": len(both), "dom_only": sum(1 for i in A if A[i]["solved"] and not B[i]["solved"]),
                "rand_only": sum(1 for i in A if B[i]["solved"] and not A[i]["solved"]),
                "neither": sum(1 for i in A if not A[i]["solved"] and not B[i]["solved"]),
                "secs_on_both_dom": round(sum(A[i]["secs"] for i in both), 2),
                "secs_on_both_rand": round(sum(B[i]["secs"] for i in both), 2),
                "dom_faster_on_both": sum(1 for i in both if A[i]["secs"] < B[i]["secs"]),
                "rand_faster_on_both": sum(1 for i in both if B[i]["secs"] < A[i]["secs"])}
    res = {"time": K.now(), "tag": a.tag, "arms": rows, "paired_dom_vs_rand": pair}
    (OUT / f"pilot_table_{a.tag}.json").write_text(json.dumps(res, indent=1))
    print("| arm | laws | solved | legs | prover s | s per solved | candidates | cuts proved | laws with a cut |")
    print("|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        print("| %s | %d | %d | %d | %.2f | %s | %d | %d | %d |" % (
            r["arm"], r["laws"], r["solved"], r["legs"], r["prover_secs"], r["secs_per_solved"], r["candidates"],
            r["cuts_proved"], r["laws_with_a_cut"]))
    print(json.dumps(pair))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["skel", "stats", "rows", "pilotset", "pilot", "table"])
    ap.add_argument("--max-secs", type=float, default=95.0)
    ap.add_argument("--arm", choices=["dom", "rand", "bare"], default="dom")
    ap.add_argument("--tag", default="p1")
    ap.add_argument("--set", choices=["clean", "dev"], default="clean")
    ap.add_argument("--n", type=int, default=40)
    ap.add_argument("--seed", type=int, default=8)
    ap.add_argument("--b", type=float, default=1.0)
    ap.add_argument("--rounds", type=int, default=4)
    ap.add_argument("--keep-ceq", action="store_true", help="rows: keep collapse-equivalent dominators (old behaviour)")
    ap.add_argument("--noceq", action="store_true", help="pilotset/pilot: no collapse-equivalent candidates in any arm")
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
