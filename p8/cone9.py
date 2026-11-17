"""Phase 8, cone calculus (research/PHASE8_CONE_CALCULUS.md; directive research/LORA_PHASE_DIRECTIVE.md).

Objects.  A magma law G: x = T is MORE GENERAL than L (written G >= L) when L = G sigma for a substitution sigma.
  (down)  G has a model with two elements  =>  every instance of G has one (the same model).
  (up)    G |- x = y                        =>  every generalisation of G proves x = y.
So a certified nontrivial G settles its whole down-cone, and a certified collapse of G prunes its whole up-cone.

  instance_of(B, G)       B = G sigma (law shape kept: sigma maps the left variable of G to the left variable of B)
  rewrites_to_var(G, B)   the right side of B normalises to B's left variable with the rule T_G -> x (then G |- B)
  l3      every certified artifact of the proof-side episodes (a generalisation G that saturates with two distinct
          elements) against (a) the other laws of the non-target pool: the dev measurement of 'settles laws it was
          not asked on'; (b) the frozen open sets: the automatic ledger check.  Open laws are matched by program;
          only counts and ids are printed, never law texts.
  cones   the cone identities on the stored one-step episodes: violations of (up) (must be 0) and the number of
          candidates whose verdict follows from another verdict without a checker call.
No answer file is read.  python -m p8.cone9 l3 | cones
"""
from __future__ import annotations

import argparse
import json
import sys

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import common as K
from p8 import gen8

OUT = K.LAB / "runs8" / "cone"


def is_var(t) -> bool:
    return isinstance(t, int)


def match(p, t, s: dict) -> bool:
    """extend the substitution s (pattern variable -> term) so that p s = t; False when impossible."""
    if is_var(p):
        if p in s:
            return s[p] == t
        s[p] = t
        return True
    if is_var(t):
        return False
    return match(p[0], t[0], s) and match(p[1], t[1], s)


def instance_of(B, G) -> bool:
    """B = G sigma as laws x = T: sigma(lhs of G) is the left variable of B."""
    s = {}
    return match(G[0], B[0], s) and match(G[1], B[1], s)


def more_general(G, B) -> bool:
    return instance_of(B, G)


def subst(t, s):
    if is_var(t):
        return s.get(t, t)
    return (subst(t[0], s), subst(t[1], s))


def normalise(t, G, cap: int = 100000):
    """innermost normal form of t for the rule T_G -> x_G (terminates: the right side is a proper subterm of the
    left side whenever x_G occurs in T_G)."""
    x, T = G
    n = [0]

    def nf(u):
        if is_var(u):
            return u
        u = (nf(u[0]), nf(u[1]))
        while not is_var(u):
            s = {}
            if match(T, u, s):
                n[0] += 1
                if n[0] > cap:
                    raise RuntimeError("normalisation cap")
                u = s[x]                       # already in normal form (a subterm of a normal-form term)
            else:
                break
        return u
    return nf(t)


def occurs(x, t) -> bool:
    return t == x if is_var(t) else occurs(x, t[0]) or occurs(x, t[1])


def rewrites_to_var(G, B) -> bool:
    """B: xb = Tb follows from G: x = T by rewriting with T -> x (sufficient for G |- B, not necessary)."""
    if not is_var(G[0]) or is_var(G[1]) or not occurs(G[0], G[1]):
        return False
    try:
        return normalise(B[1], G) == B[0]
    except RuntimeError:
        return False


def _leaves(t) -> int:
    return 1 if is_var(t) else _leaves(t[0]) + _leaves(t[1])


def settles(G, B) -> str:
    """'' or how the certified nontrivial law G gives B a model with two elements (B or its dual: a model of the
    dual law is the opposite magma)."""
    if _leaves(G[1]) > _leaves(B[1]):               # an instance and a rewriting target are at least as large as T_G
        return ""
    for name, C in (("", B), ("dual:", dual(B))):
        if instance_of(C, G):
            return name + "instance"
    for name, C in (("", B), ("dual:", dual(B))):
        if rewrites_to_var(G, C):
            return name + "rewrite"
    return ""


def _occurrences(t, p=()):
    if is_var(t):
        yield p, t
    else:
        yield from _occurrences(t[0], p + (0,))
        yield from _occurrences(t[1], p + (1,))


def _put(t, p, w):
    if not p:
        return w
    return (_put(t[0], p[1:], w), t[1]) if p[0] == 0 else (t[0], _put(t[1], p[1:], w))


def covers(law) -> list:
    """the UPPER COVERS of the law L: x = T in the instantiation order, as [(name, G, trivially_collapses)].
    Every substitution is a product of elementary ones (a variable to a product of two fresh variables; two
    variables identified), so every proper generalisation of L lies above one of:
      split   the occurrences of one variable divided into two nonempty blocks, one block renamed to a fresh
              variable (the left-hand x counts as an occurrence and keeps its name);
      fold    a product u*v of two different variables that occur nowhere else (not the left-hand variable):
              every occurrence replaced by one fresh variable.
    trivially_collapses: the right side lost the left-hand variable, so G gives x = y at once (no checker call)."""
    from itertools import combinations
    from protected.phase5.terms5 import canon
    x, T = law
    occ = list(_occurrences(T))
    fresh = 1 + max([x] + [v for _, v in occ])
    out, seen = [], set()

    def add(name, T2):
        G = canon(x, T2)
        if G == canon(x, T) or G in seen:
            return
        seen.add(G)
        out.append((name, G, not occurs(G[0], G[1])))
    by_var = {}
    for p, v in occ:
        by_var.setdefault(v, []).append(p)
    for v, ps in by_var.items():
        m = len(ps)
        if v == x:                                   # the left-hand occurrence stays in the kept block
            blocks = [c for k in range(1, m + 1) for c in combinations(range(m), k)]
        else:                                        # unordered two-block partitions: the first occurrence is kept
            blocks = [c for k in range(1, m) for c in combinations(range(1, m), k)]
        for B in blocks:
            T2 = T
            for j in B:
                T2 = _put(T2, ps[j], fresh)
            add(f"split:{v}:{','.join(map(str, B))}", T2)

    def sub_occ(t, p=()):
        if not is_var(t):
            yield p, t
            yield from sub_occ(t[0], p + (0,))
            yield from sub_occ(t[1], p + (1,))
    prods = {}
    for p, s in sub_occ(T):
        if p and is_var(s[0]) and is_var(s[1]) and s[0] != s[1] and x not in s:
            prods.setdefault(s, []).append(p)
    for (u, v), ps in prods.items():
        if len(by_var[u]) == len(ps) and len(by_var[v]) == len(ps):       # u and v occur only inside these products
            T2 = T
            for p in ps:
                T2 = _put(T2, p, fresh)
            add(f"fold:{u}*{v}", T2)
    return out


def certified(set_name: str = "", depth: int = 0) -> list:
    """[(source law id, candidate name, G)] for the certified artifacts of the episodes of a set; with depth > 1 also
    the certified nodes of the explored lattice (p8.lattice9) above level 1."""
    out = []
    for r in gen8.records(set_name):
        for c in r["cands"]:
            if c["status"] == "saturates":
                out.append((r["id"], c["name"], parse_law(c["G"])))
        if r["alone"]["status"] == "saturates":
            out.append((r["id"], "L", parse_law(r["law"])))
    if depth > 1:
        f = K.LAB / "runs8" / "lattice" / f"{set_name or 'pool'}_d{depth}.jsonl"
        for line in f.read_text().splitlines():
            r = json.loads(line)
            for n in r["nodes"]:
                if n["status"] == "saturates" and n["depth"] > 1:
                    out.append((r["id"], f"d{n['depth']}", parse_law(n["G"])))
    return out


def open_sets() -> dict:
    out = {}
    for name in ("hard_all", "open_all"):
        f = K.LAB / "runs8" / "sets" / f"{name}.json"
        if f.exists():
            out[name] = {i: parse_law(t) for i, t in json.loads(f.read_text())["laws"].items()}
    return out


def cmd_l3(a):
    OUT.mkdir(parents=True, exist_ok=True)
    pool = {r["id"]: parse_law(r["law"]) for r in gen8.records("")}
    alone = {r["id"]: r["alone"]["status"] for r in gen8.records("")}
    arts = certified("", a.depth)
    seen, uniq = set(), []
    for src, name, G in arts:                      # one entry per distinct artifact law (the first source is kept)
        k = show_law(G)
        if k not in seen:
            seen.add(k)
            uniq.append((src, name, G))
    print(f"certified artifacts: {len(arts)}, distinct laws: {len(uniq)}")
    arts_all, arts = arts, uniq
    gens = [(i, n, G) for i, n, G in arts if n != "L"]
    print(f"non-target pool: {len(pool)} laws; certified artifacts: {len(arts)} "
          f"({len(gens)} generalisations from {len({i for i, _, _ in gens})} laws, {len(arts) - len(gens)} laws that saturate alone)")
    rows, per_art = [], []
    for src, name, G in gens:
        hit = []
        for j, B in pool.items():
            if j == src:
                continue
            how = settles(G, B)
            if how:
                hit.append((j, how))
        per_art.append(len(hit))
        for j, how in hit:
            rows.append({"artifact_from": src, "cand": name, "G": show_law(G), "settles": j, "how": how,
                         "status_alone": alone.get(j)})
    n_art = len(gens)
    settled = {r["settles"] for r in rows}
    new = {r["settles"] for r in rows if r["status_alone"] == "open"}
    print(f"(a) dev transfer: {sum(1 for x in per_art if x)} of {n_art} certified generalisations settle at least one OTHER pool law; "
          f"{len(rows)} (artifact, law) pairs; {len(settled)} distinct other laws settled, "
          f"{len(new)} of them laws whose own saturation did not end")
    by_how = {}
    for r in rows:
        by_how[r["how"]] = by_how.get(r["how"], 0) + 1
    print(f"    by mechanism: {by_how};  laws settled per artifact: mean {sum(per_art) / max(1, n_art):.3f}, max {max(per_art, default=0)}")
    tag = f"_d{a.depth}" if a.depth > 1 else ""
    (OUT / f"l3_dev{tag}.json").write_text(json.dumps({"written": K.now(), "artifacts": n_art, "pairs": rows}, indent=0))
    # (b) the automatic ledger check against the frozen open sets: counts and ids only
    led = []
    for sname, laws in open_sets().items():
        for src, name, G in arts:
            for j, B in laws.items():
                how = settles(G, B)
                if how:
                    led.append({"set": sname, "open_id": j, "artifact_from": src, "cand": name, "G": show_law(G), "how": how})
        ids = sorted({x["open_id"] for x in led if x["set"] == sname})
        print(f"(b) ledger check, {sname} ({len(laws)} open entries): {len(ids)} entries matched by a certified artifact "
              f"{ids[:12]}{' ...' if len(ids) > 12 else ''}")
    (OUT / f"ledger_matches{tag}.json").write_text(json.dumps({"written": K.now(), "note": "matches by instance or rewriting only; "
                                                               "each needs the judge's two queries before any claim", "matches": led}, indent=0))
    return 0


def cmd_cones(a):
    viol = free_collapse = pairs = 0
    n_c = n_open = 0
    for r in gen8.records(""):
        cs = [(c["name"], parse_law(c["G"]), c["status"]) for c in r["cands"]]
        for i, (n1, G1, s1) in enumerate(cs):
            n_c += 1
            n_open += s1 == "open"
            for j, (n2, G2, s2) in enumerate(cs):
                if i == j or not more_general(G2, G1):
                    continue
                pairs += 1                                   # G2 >= G1
                if s1 == "collapses" and s2 == "saturates":
                    viol += 1
                if s1 == "collapses" and s2 != "collapses":
                    free_collapse += 1                       # the verdict of G2 follows from that of G1
    print(f"one-step episodes: {n_c} candidates ({n_open} undecided); comparable pairs G2 >= G1: {pairs}; "
          f"violations of up-closure of collapse: {viol}; undecided or saturating G2 above a collapsed G1: {free_collapse}")
    return 0


def cmd_closure(a):
    """The closure theorem on dev laws.  (1) exact check of the cover lemma on the stored lattice: every node lies
    above an upper cover of its law.  (2) for the non-saturating pool laws without a certified node: one saturation
    call per cover that has no stored verdict; a law all of whose covers collapse has NO nontrivial generalisation
    (cone lemma + cover lemma): its generalisation menu is certified empty."""
    from p8 import saturate8 as S8, tptp as T
    f = K.LAB / "runs8" / "lattice" / f"pool_d{a.depth or 3}.jsonl"
    recs = [json.loads(l) for l in f.read_text().splitlines()]
    n_nodes = n_above = 0
    for r in recs:
        L = parse_law(r["law"])
        cs = [G for _, G, _ in covers(L)]
        for n in r["nodes"]:
            n_nodes += 1
            n_above += any(more_general(parse_law(n["G"]), C) for C in cs)
    print(f"(1) cover lemma on the stored lattice: {n_above} of {n_nodes} nodes lie above an upper cover of their law")
    tasks = [r for r in recs if r["alone"] == "open" and not any(n["status"] == "saturates" for n in r["nodes"])]
    OUT.mkdir(parents=True, exist_ok=True)
    jobs, meta, state = [], {}, {}
    for r in tasks:
        L = parse_law(r["law"])
        known = {n["G"]: n["status"] for n in r["nodes"]}
        st = {}
        for name, G, triv in covers(L):
            key = show_law(G)
            if triv:
                st[key] = "collapses"                 # x does not occur on the right: G |- x = y at once
            elif key in known:
                st[key] = known[key]
            else:
                jid = f"{r['id']}|{len(jobs)}"
                jobs.append(gen8.b_job(jid, [G], a.t))
                meta[jid] = (r["id"], key)
                st[key] = None
        state[r["id"]] = st
    K.log(f"(2) {len(tasks)} laws, {sum(len(s) for s in state.values())} covers, {len(jobs)} saturation calls")
    res = T.run_batch(jobs, OUT / "closure_legs.jsonl", a.workers, lambda *x: None) if jobs else {}
    for jid, (i, key) in meta.items():
        state[i][key] = gen8.status_of(res.get(jid, {}))
    closed = [i for i, s in state.items() if all(v == "collapses" for v in s.values())]
    cert = [i for i, s in state.items() if any(v == "saturates" for v in s.values())]
    und = [i for i, s in state.items() if i not in closed and i not in cert]
    nc = sorted(len(s) for s in state.values())
    print(f"    covers per law: median {nc[len(nc) // 2]}, max {nc[-1]}")
    print(f"    certified closed (every cover collapses: no nontrivial generalisation exists): {len(closed)} of {len(tasks)} "
          f"({len(closed) / max(1, len(tasks)):.1%})")
    print(f"    laws with a certified cover (a new certified artifact): {len(cert)}; laws with an undecided cover and none certified: {len(und)}")
    (OUT / "closure_pool.json").write_text(json.dumps({"written": K.now(), "closed": closed, "certified": cert, "undecided": und,
                                                        "covers": state}, indent=0))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["l3", "cones", "closure"])
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--depth", type=int, default=0, help="l3: also the certified lattice nodes of p8.lattice9 to this depth")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
