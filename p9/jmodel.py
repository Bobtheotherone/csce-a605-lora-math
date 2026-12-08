"""p9.jmodel: joint models of two laws from pairs of their masks, and the unsettled laws they would settle.

BACKGROUND (NOTEBOOK 2026-11-30).  The partner screen found, for unsettled open laws L, many pairs of certified laws
(H_a, H_b) with a main-line derivation of L from both (H_a and H_b imply L; neither alone does within the screening
settings).  In no case was the union of the two CERTIFIED programs a model of L.  The implication is a conditional
settlement: any nontrivial model of H_a and H_b together is a model of L.  This module looks for such a model among
the unions of one accepted mask of H_a with one accepted mask of H_b.

  python -m p9.jmodel masks --lib runs9/joint/<u>_lib.json --out runs9/jmodel/<u>_masks.jsonl [--only-pairs <pairs.json>]
        every mask clause of each library law that wcheck accepts for that law (all of them, not the first)
  python -m p9.jmodel pairs --cands ... --screen ... --lib ... --out runs9/jmodel/<name>_pairs.json
        law pairs (base law of a candidate, partner law) with the candidates each would settle, most candidates first
  python -m p9.jmodel run --pairs ... --masks ... --lib ... --cands ... --out runs9/jmodel/<name>.jsonl
        for each law pair: every union of an accepted mask of each; JOINT MODEL = wcheck accepts both home laws in
        the union and clause6.check_F accepts the union; then wcheck of every candidate law of the pair in it
  python -m p9.jmodel table --out ...
Symbolic control arm (masks are the lab's published family); no model, no learning.  Human-written machinery:
this module, p9.wcheck, p9.partner (2026-11-30), p8.variants (phase 8).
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

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3"
WCFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000}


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


_G = {}


# ---------------------------------------------------------------------------------------------------------- masks
def _mask_task(j):
    from protected.phase5.terms5 import parse_law
    from p8 import variants as V
    from p9.wcheck import wcheck
    it = _G["lib"][j]
    L = parse_law(it["home"])
    c0 = time.process_time()
    acc, tried = [], 0
    for m in V.all_masks(L):
        tried += 1
        clause = V.base_clause(L, m)
        try:
            ok, _, _ = wcheck(L, [clause], **WCFG)
        except RecursionError:
            ok = False
        if ok:
            acc.append({"mask": list(m), "program": V.text(L, [clause])})
    return {"j": j, "lid": it["lid"], "home": it["home"], "tried": tried, "accepted": acc,
            "secs": round(time.process_time() - c0, 2)}


def cmd_masks(a):
    from p9 import pool9
    lib = json.loads((LAB / a.lib).read_text(encoding="utf-8"))["library"]
    _G["lib"] = lib
    order = list(range(len(lib)))
    if a.only_pairs:
        prs = json.loads((LAB / a.only_pairs).read_text())["pairs"]
        need = {p["a"] for p in prs[:a.top]} | {p["b"] for p in prs[:a.top]}
        order = [j for j in order if j in need]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["j"] for r in prev if "j" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "lib": a.lib, "lib_sha256": sha(LAB / a.lib),
                                 "wcheck_settings": WCFG, "host": os.uname().nodename,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/jmodel.py", "p9/wcheck.py", "p8/variants.py")}}) + "\n")
    todo = [j for j in order if j not in done]
    print(f"{now()} masks: {len(order)} laws, {len(done)} done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"j": item, "lid": lib[item]["lid"], "home": lib[item]["home"], "tried": 0, "accepted": [], **res}
        fh.write(json.dumps(res) + "\n")
    t0 = time.time()
    dn, k, st = pool9.run(_mask_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    rows = [r for r in rj(out) if "j" in r]
    n = sorted(len(r["accepted"]) for r in rows)
    print(f"{now()} masks this call: {dn} laws, {k} killed at {a.per_task} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s; total {len(rows)} laws: accepted masks per law min {n[0]}, median {n[len(n) // 2]}, "
          f"max {n[-1]}, sum {sum(n)}; laws with none {sum(1 for x in n if x == 0)}; cpu {sum(r.get('secs', 0) for r in rows):.0f} s")


# ---------------------------------------------------------------------------------------------------------- pairs
def cmd_pairs(a):
    cands = json.loads((LAB / a.cands).read_text(encoding="utf-8"))["cands"]
    lib = json.loads((LAB / a.lib).read_text(encoding="utf-8"))["library"]
    idx = {it["lid"]: j for j, it in enumerate(lib)}
    by = collections.defaultdict(set)
    skipped = 0
    for r in rj(LAB / a.screen):
        if "ci" not in r or not r["joint"]:
            continue
        base = idx.get(cands[r["ci"]]["pid"])
        if base is None:                                  # the candidate's program is not a one-clause library program
            skipped += 1
            continue
        for j in r["joint"]:
            by[(base, j)].add(r["ci"])
    pairs = [{"a": k[0], "b": k[1], "cands": sorted(v),
              "classes": len({cands[c]["class_key"] for c in v})} for k, v in by.items()]
    pairs.sort(key=lambda p: (-p["classes"], -len(p["cands"]), p["a"], p["b"]))
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "cands": a.cands, "screen": a.screen, "lib": a.lib, "pairs": pairs}))
    cover = set()
    for p in pairs:
        cover |= set(p["cands"])
    print(f"{len(pairs)} law pairs with a joint derivation of at least one candidate; candidates covered {len(cover)} "
          f"on {len({cands[c]['class_key'] for c in cover})} classes; screen chunks skipped (base not in the library) "
          f"{skipped}; most classes per pair {[p['classes'] for p in pairs[:8]]}; base laws {len({p['a'] for p in pairs})}, "
          f"partner laws {len({p['b'] for p in pairs})}; sha256 {sha(out)[:16]}")


# ------------------------------------------------------------------------------------------------------------ run
def _run_task(pi):
    """Every union Q of an accepted mask of each law of the pair.  For each candidate law L of the pair:
    main-line derivation in Q (cheap), then wcheck of L in Q, then clause6.check_F of Q: L is SETTLED IN Q.
    (15:3x, after the development run: the first version required both home laws to hold in Q; that is a joint
    model, and a joint model is sufficient but not necessary for L to hold in Q.)  Whether the two home laws hold
    in Q is recorded for every Q that settles a law."""
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from p8 import serendip10 as S10
    from p9.implies import mainline
    from p9.partner import LIGHT
    from p9.wcheck import wcheck
    p = _G["pairs"][pi]
    lib, masks, cands = _G["lib"], _G["masks"], _G["cands"]
    A, B = lib[p["a"]], lib[p["b"]]
    HA, HB = parse_law(A["home"]), parse_law(B["home"])
    c0 = time.process_time()
    rec = {"pi": pi, "a": p["a"], "b": p["b"], "unions": 0, "derivations": 0, "wcheck": 0, "models": [], "settled": []}
    laws = [(ci, parse_law(cands[ci]["law"])) for ci in p["cands"]]
    for x in masks.get(p["a"], []):
        for y in masks.get(p["b"], []):
            rec["unions"] += 1
            text = x["program"] + " ; " + y["program"]
            try:
                Q = S10.parse_clauses(text)
                got, func = [], None
                for ci, L in laws:
                    if mainline(L, Q, LIGHT) is None:
                        continue
                    rec["derivations"] += 1
                    ok, _, _ = wcheck(L, Q, assume_functional=True, **WCFG)
                    if not ok:
                        continue
                    rec["wcheck"] += 1
                    if func is None:
                        func = bool(C.check_F(Q)[0])
                    if func:
                        got.append(ci)
                if got:
                    ha, _, _ = wcheck(HA, Q, assume_functional=True, **WCFG)
                    hb, _, _ = wcheck(HB, Q, assume_functional=True, **WCFG)
                    rec["models"].append({"program": text, "laws": got, "home_a": bool(ha), "home_b": bool(hb)})
                    rec["settled"] += got
            except RecursionError:
                rec["error"] = "recursion"
    rec["settled"] = sorted(set(rec["settled"]))
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


def cmd_run(a):
    from p9 import pool9
    P = json.loads((LAB / a.pairs).read_text(encoding="utf-8"))["pairs"]
    if a.top:
        P = P[:a.top]
    lib = json.loads((LAB / a.lib).read_text(encoding="utf-8"))["library"]
    cands = json.loads((LAB / a.cands).read_text(encoding="utf-8"))["cands"]
    masks = {r["j"]: r["accepted"] for r in rj(LAB / a.masks) if "j" in r}
    _G.update(pairs=P, lib=lib, cands=cands, masks=masks)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["pi"] for r in prev if "pi" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "pairs": a.pairs, "pairs_sha256": sha(LAB / a.pairs),
                                 "masks": a.masks, "masks_sha256": sha(LAB / a.masks), "lib": a.lib, "cands": a.cands,
                                 "n_pairs": len(P), "wcheck_settings": WCFG, "host": os.uname().nodename,
                                 "sha256": {f: sha(LAB / f) for f in ("p9/jmodel.py", "p9/wcheck.py")}}) + "\n")
    todo = [i for i in range(len(P)) if i not in done]
    print(f"{now()} joint-model search: {len(P)} law pairs, {len(done)} done, {len(todo)} to do; wall {a.wall} s", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"pi": item, "a": P[item]["a"], "b": P[item]["b"], "unions": 0, "derivations": 0, "wcheck": 0,
                   "models": [], "settled": [], **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_run_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} pairs, {k} killed at {a.per_task} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "pi" in r]
    cands = json.loads((LAB / a.cands).read_text(encoding="utf-8"))["cands"] if a.cands else []
    st = set()
    for r in rows:
        st |= set(r["settled"])
    nm = sum(len(r["models"]) for r in rows)
    print(f"file {a.out}: law pairs examined {len(rows)} (killed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}); "
          f"unions of accepted masks tried {sum(r['unions'] for r in rows)}; (union, candidate law) main-line derivations "
          f"{sum(r['derivations'] for r in rows)}; wcheck accepts {sum(r['wcheck'] for r in rows)}; unions that settle a "
          f"candidate law (functional too) {nm} on {sum(1 for r in rows if r['models'])} law pairs; cpu "
          f"{sum(r.get('secs', 0) for r in rows):.0f} s")
    hm = collections.Counter((m["home_a"], m["home_b"]) for r in rows for m in r["models"])
    print("settling unions by (home law a holds, home law b holds):", {str(k): v for k, v in hm.items()})
    if cands:
        cls = {cands[c]["class_key"] for c in st}
        print(f"candidate laws settled in a union: {len(st)} on {len(cls)} classes; by ALPS status "
              f"{dict(collections.Counter(cands[c]['status'] for c in st))}; ids "
              f"{sorted({i for c in st for i in cands[c].get('ids', [])})[:60]}")
        tr = [c for c in st if "TRIVIAL" in cands[c].get("status", "") or cands[c].get("kind") == "trivial-alarm"]
        print("CONSISTENCY ALARMS (a TRIVIAL law accepted in a union):", len(tr))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.jmodel")
    ap.add_argument("cmd", choices=["masks", "pairs", "run", "table"])
    ap.add_argument("--lib", default="runs9/joint/main_lib.json")
    ap.add_argument("--cands", default="")
    ap.add_argument("--screen", default="")
    ap.add_argument("--pairs", default="")
    ap.add_argument("--only-pairs", dest="only_pairs", default="")
    ap.add_argument("--masks", default="")
    ap.add_argument("--out", required=True)
    ap.add_argument("--top", type=int, default=0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=60.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
