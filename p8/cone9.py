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


def settles(G, B) -> str:
    """'' or how the certified nontrivial law G gives B a model with two elements (B or its dual: a model of the
    dual law is the opposite magma)."""
    for name, C in (("", B), ("dual:", dual(B))):
        if instance_of(C, G):
            return name + "instance"
    for name, C in (("", B), ("dual:", dual(B))):
        if rewrites_to_var(G, C):
            return name + "rewrite"
    return ""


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


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["l3", "cones"])
    ap.add_argument("--depth", type=int, default=0, help="l3: also the certified lattice nodes of p8.lattice9 to this depth")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
