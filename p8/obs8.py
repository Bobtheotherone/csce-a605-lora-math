"""Phase 8, obstruction channel (research/LORA_BREAKTHROUGH_BRIEF.md; spec section 4.2): repair episodes for clause programs.

A candidate clause program for a law (a free magma with exceptional products) is checked by
protected.phase6.clause6.check_law.  When it fails, the checker's failing branch is the OBSTRUCTION: the root inputs
A and B, the value x the law requires for A*B there, and the products computed on that branch.  The repair grammar
of the spec (NG_s: subsets S of the countermodel's diagram) is here: a clause with head C(A, B, x) and premises S, a
subset of the branch's exceptional products that share a variable with the head (p8.variants.obstruction).

  mine   for non-target laws: from the empty program and from mask bases, every candidate repair of the first
         obstruction is checked (all premise subsets up to 2^max_k; beyond that all, none and random subsets); a repair
         whose program is accepted is CERTIFIED.  One level deeper, the greedy choices (all premises, no premises) are
         followed once.  Output: runs8/obs/episodes.jsonl, one record per (law, orientation, start program):
         {id, law, o, start, program, obstruction, k, candidates: [{keep, clause, ok}], second: [...]}.
  stats  counts: laws, obstructions, obstructions with a certified repair, and how many of those are certified ONLY by
         a proper premise subset (neither all nor none): the head-room over CEGIS without learning (baseline 8).
Non-target pool: ALPS rows with status HAS_FINITE_MODEL, SATISFIABLE_ONLY or AUSTIN_PROVEN and the phase-5 development
pool, one law per duality class, outside every firewall class (p8.common.firewall_keys).  No answer file is read.
  python -m p8.obs8 mine --workers 12 [--limit N]      python -m p8.obs8 stats
"""
from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations

from protected.phase5.terms5 import parse_law, show_law
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import variants as V

OUT = K.LAB / "runs8" / "obs"


def pool() -> dict:
    """{id: law text (training notation)} of the non-target mining pool."""
    bad = K.firewall_keys()
    out, seen = {}, set()
    rows = json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    n = 0
    for r in rows:
        if r["status"] not in ("HAS_FINITE_MODEL", "SATISFIABLE_ONLY", "AUSTIN_PROVEN"):
            continue
        law = parse_law(r["law"])
        k = K.key(law)
        if k in bad or k in seen or not D.x_ok(law):
            continue
        seen.add(k)
        out[f"A{n:04d}"] = show_law(law)
        n += 1
    n = 0
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads((K.LAB / p).read_text())["laws"]:
            if r.get("split") != "train":
                continue
            law = parse_law(r["law"])
            k = K.key(law)
            if k in bad or k in seen or not D.x_ok(law):
                continue
            seen.add(k)
            out[f"D{n:04d}"] = show_law(law)
            n += 1
    return out


def subsets(k: int, max_k: int, rng) -> list:
    if k <= max_k:
        return [set(c) for size in range(k, -1, -1) for c in combinations(range(k), size)]
    out = [set(range(k)), set()]
    seen = {frozenset(out[0]), frozenset(out[1])}
    while len(out) < 2 ** max_k:
        s = frozenset(i for i in range(k) if rng.random() < 0.5)
        if s not in seen:
            seen.add(s)
            out.append(set(s))
    return out


def trace(L, ob) -> str:
    """the obstruction as text: every exceptional product of the failing branch as a premise, the failing root and
    the required value as the head.  (It is also the text of the 'all premises' repair.)"""
    return V.text(L, [V.repair_clause(ob, set(range(len(ob[3]))))])


class _Eps(list):
    """a list that reports every appended episode at once (a killed child still leaves its finished episodes)."""

    def __init__(self, emit):
        super().__init__()
        self.emit = emit

    def append(self, e):
        super().append(e)
        if self.emit:
            self.emit(e)


def mine_law(law_text: str, calls: int, mb: int, max_k: int, seed: int = 0, emit=None) -> list:
    law = parse_law(law_text)
    s = V.Search(law, mb=mb, depth=2)
    rng = random.Random(seed)
    eps = _Eps(emit)
    for o, L in s.orient.items():
        if not D.x_ok(L):
            continue
        starts = [("empty", [])] + [("mask:" + ",".join(map(str, m)), [V.base_clause(L, m)]) for m in V.all_masks(L)]
        for name, prog in starts:
            if s.calls >= calls:
                break
            ok, ob = s.check(o, prog)
            if ok:
                eps.append({"o": o, "start": name, "program": V.text(L, prog) if prog else "", "accepted": True})
                continue
            if ob is None:
                continue
            k = len(ob[3])
            rec = {"o": o, "start": name, "program": V.text(L, prog) if prog else "", "accepted": False,
                   "obstruction": trace(L, ob), "k": k, "candidates": [], "second": []}
            for keep in subsets(k, max_k, rng):
                if s.calls >= calls:
                    break
                R = V.repair_clause(ob, keep)
                ok2, ob2 = s.check(o, prog + [R])
                rec["candidates"].append({"keep": sorted(keep), "clause": V.text(L, [R]), "ok": bool(ok2)})
                if not ok2 and ob2 is not None and (len(keep) == k or len(keep) == 0):
                    k2 = len(ob2[3])                       # one more level, greedy choices only
                    for keep2 in ([set(range(k2)), set()] if k2 else [set()]):
                        if s.calls >= calls:
                            break
                        R2 = V.repair_clause(ob2, keep2)
                        ok3, _ = s.check(o, prog + [R, R2])
                        if ok3:
                            rec["second"].append({"first": V.text(L, [R]), "obstruction": trace(L, ob2), "k": k2,
                                                  "keep": sorted(keep2), "clause": V.text(L, [R2])})
            eps.append(rec)
    return eps


def cmd_one(a):
    laws = json.loads((OUT / "pool.json").read_text())
    t0 = time.time()
    eps = mine_law(laws[a.id], a.calls, a.mb, a.max_k, emit=lambda e: print("EP " + json.dumps(e), flush=True))
    print("REC " + json.dumps({"id": a.id, "law": laws[a.id], "secs": round(time.time() - t0, 1), "episodes": eps}), flush=True)
    return 0


def cmd_mine(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    pf = OUT / "pool.json"
    if not pf.exists():
        pf.write_text(json.dumps(pool()))
    laws = json.loads(pf.read_text())
    of = OUT / "episodes.jsonl"
    done = {json.loads(l)["id"] for l in of.read_text().splitlines()} if of.exists() else set()
    todo = [i for i in laws if i not in done]
    random.Random(0).shuffle(todo)
    if a.limit:
        todo = todo[:a.limit]
    K.log(f"mining repair episodes: {len(todo)} non-target laws to run ({len(done)} done, pool {len(laws)})")

    def one(i):
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, "-m", "p8.obs8", "one", "--id", i, "--calls", str(a.calls), "--mb", str(a.mb),
                                "--max-k", str(a.max_k)], capture_output=True, text=True, timeout=a.wall, cwd=K.LAB)
            line = next((l for l in r.stdout.splitlines() if l.startswith("REC ")), None)
            if line:
                return json.loads(line[4:])
            return {"id": i, "law": laws[i], "secs": round(time.time() - t0, 1), "episodes": [], "error": (r.stderr or "")[-200:]}
        except subprocess.TimeoutExpired as e:
            so = e.stdout or ""
            so = so.decode("utf-8", "replace") if isinstance(so, bytes) else so
            eps = []
            for l in so.splitlines():
                if l.startswith("EP "):
                    try:
                        eps.append(json.loads(l[3:]))
                    except ValueError:
                        pass
            return {"id": i, "law": laws[i], "secs": round(time.time() - t0, 1), "episodes": eps, "killed": True}

    with ThreadPoolExecutor(a.workers) as ex, of.open("a") as fh:
        for n, r in enumerate(ex.map(one, todo)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            if (n + 1) % 100 == 0:
                K.log(f"  {n + 1}/{len(todo)} laws mined")
    K.log("mining finished")
    return 0


def records():
    of = OUT / "episodes.jsonl"
    return [json.loads(l) for l in of.read_text().splitlines() if l.strip()] if of.exists() else []


def cmd_stats(a):
    rs = records()
    n_ob = n_cert = n_all = n_none = n_proper_only = n_second = n_mask_laws = n_killed = 0
    laws_cert = set()
    ks = []
    for r in rs:
        n_killed += bool(r.get("killed"))
        if any(e.get("accepted") and e["start"] != "empty" for e in r["episodes"]):
            n_mask_laws += 1
        for e in r["episodes"]:
            if e.get("accepted"):
                continue
            n_ob += 1
            ks.append(e["k"])
            okc = [c for c in e["candidates"] if c["ok"]]
            n_second += bool(e["second"])
            if okc:
                n_cert += 1
                laws_cert.add(r["id"])
                a_ok = any(len(c["keep"]) == e["k"] for c in okc)
                z_ok = any(len(c["keep"]) == 0 for c in okc)
                n_all += a_ok
                n_none += z_ok
                n_proper_only += not (a_ok or z_ok)
    ks.sort()
    print(f"laws mined {len(rs)} (killed at the wall limit {n_killed}); laws with an accepted mask {n_mask_laws}")
    print(f"obstructions {n_ob}; exceptional products per obstruction: median {ks[len(ks) // 2] if ks else 0}, max {ks[-1] if ks else 0}")
    print(f"obstructions with a certified one-clause repair {n_cert} (on {len(laws_cert)} laws): by 'all premises' {n_all}, "
          f"by 'no premises' {n_none}, ONLY by a proper subset {n_proper_only}")
    print(f"obstructions with a certified two-clause repair (greedy second step) {n_second}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["mine", "one", "stats"])
    ap.add_argument("--id", default=None)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--calls", type=int, default=160)
    ap.add_argument("--mb", type=int, default=3000)
    ap.add_argument("--max-k", dest="max_k", type=int, default=5)
    ap.add_argument("--wall", type=float, default=25)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
