"""p9.msweep: the mask family (Trace-Tree's published family; the lab's symbolic generator) with two acceptors.

For a law L: every mask clause of L and of dual(L), masks in order of size (p8.variants.all_masks).  For each mask
program:   (0) functionality is part of both checkers;
           (1) clause6.check_F (functionality), once;
           (2) protected.phase6.clause6.check_law (the lab's acceptor until 2026-11-30);
           (3) p9.wcheck.wcheck (witness-aware), only if (2) did not accept;
           (4) on a wcheck-only acceptance, serendip10's exact evaluator on the 3-atom maps and 200 random assignments
               as independent evidence: a definite counterexample there is recorded as a CONSISTENCY ALARM.
(14:19, before any measurement was read: the evaluator was first used as a filter in front of the checkers; it costs
about 600 ms per mask against under 1 ms for either checker's rejection, so it was moved behind the acceptance.)
Per law the first mask each acceptor takes is recorded.  The question: how many laws have a mask model that only the
witness-aware checker can certify?  On laws known to be TRIVIAL every acceptance is a CONSISTENCY ALARM.

  python -m p9.msweep run --set dev-hard|dev-trivial|dev-fin --out runs9/msweep/<name>.jsonl [--cap 15] [--wall 280]
  python -m p9.msweep run --set targets --out ...      (frozen open list + open_all entries without a program in the lab;
                                                        only after the module is frozen on development laws)
  python -m p9.msweep table --out runs9/msweep/<name>.jsonl
Symbolic control arm: no model, no learning.  Human-written machinery: this module, p9.wcheck (2026-11-30), p8.variants
and clause6 (phases 6 and 8), serendip10's evaluator (D3).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import os
import random
import signal
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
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


def law_set(name):
    """[(id, law text, tag)]"""
    from p8 import common as K
    if name.endswith(".jsonl"):                     # a stored list of laws: rows {id, law, tag}
        return [(r["id"], r["law"], r.get("tag", "?")) for r in rj(LAB / name) if "id" in r]
    if name.startswith("dev-"):
        st = {"dev-hard": ("HARD",), "dev-trivial": ("TRIVIAL",), "dev-fin": ("FIN",)}[name]
        return [(f"{pool}:{i:04d}", t, st[0]) for i, (pool, t) in enumerate(K.dev_laws("train", st))]
    if name == "targets":
        return target_set()
    if name in ("targets-open", "targets-frozen"):
        # 2026-11-30 15:5x: the unsettled entries of one list, minus the classes a later arm of today settled
        # (shared masks, dropped premises): they have a model already
        from protected.phase5.terms5 import parse_law
        from p8.common import key
        got = set()
        for f in ("main_shared.jsonl", "main_drop.jsonl"):
            for r in rj(LAB / "runs9" / "vsearch" / f):
                if r.get("solved"):
                    got.add(key(parse_law(r["law"])))
        want = "open_all" if name == "targets-open" else "frozen-list"
        return [t for t in target_set() if t[2] == want and key(parse_law(t[1])) not in got]
    raise SystemExit("unknown set")


def target_set():
    """Open entries whose class has no program in the lab and no ledger entry: frozen-list targets and open_all laws.
    Law texts and ids only (rule A4)."""
    from protected.phase5.terms5 import parse_law
    from p8.common import key, open_list
    d = LAB / "runs8" / "swarm" / "D3" / "main"
    P = json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]
    owned = {k for p in P for k in p["home_keys"]}
    settled = set(owned)
    for z in json.loads((d / "level3.json").read_text(encoding="utf-8"))["rows"]:
        settled.add(z["class_key"])
    led = LAB / "runs9" / "ledger" / "level3_v2.json"
    if led.exists():
        for e in json.loads(led.read_text(encoding="utf-8"))["entries"]:
            settled.add(e["class_key"])
    out, seen = [], set()
    for e in open_list()["entries"]:
        if not e.get("target"):
            continue
        k = key(parse_law(e["law"]))
        if k in settled or k in seen:
            continue
        seen.add(k)
        out.append((e["id"], e["law"], "frozen-list"))
    oa = json.loads((LAB / "runs8" / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"]
    for oid, t in sorted(oa.items()):
        k = key(parse_law(t))
        if k in settled or k in seen:
            continue
        seen.add(k)
        out.append((f"open_all:{oid}", t, "open_all"))
    return out


class _Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise _Timeout()


def _task(item):
    lid, law_text, tag, cap = item
    from protected.phase5.terms5 import dual, parse_law
    from protected.phase6 import clause6 as C
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    from p8 import serendip10 as S10
    from p9.wcheck import wcheck
    c0 = time.process_time()
    L0 = parse_law(law_text)
    rec = {"id": lid, "law": law_text, "tag": tag, "ops": len(C.internal_nodes(L0[1])), "masks": 0, "tried": 0,
           "refuted": 0, "nonfunctional": 0, "c6": None, "w": None, "capped": False}
    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, cap)
    try:
        cands = []
        for o, L in (("law", L0), ("dual", dual(L0))):
            if not D.x_ok(L):
                continue
            for m in V.all_masks(L):
                cands.append((len(m), o, L, m))
        cands.sort(key=lambda z: (z[0], z[1] != "law"))             # by mask size, the law's own orientation first
        rec["masks"] = len(cands)
        for _, o, L, m in cands:
            if rec["c6"] is not None:
                break
            clause = V.base_clause(L, m)
            text = V.text(L, [clause])
            rec["tried"] += 1
            # (1) functionality (shared by both acceptors)
            try:
                okF, _ = C.check_F([clause])
            except RecursionError:
                okF = False
            if not okF:
                rec["nonfunctional"] += 1
                continue
            # (2) the old acceptor
            try:
                ok6, info6 = C.check_law(L, [clause], max_branches=20000)
            except RecursionError:
                ok6, info6 = False, "recursion"
            if ok6:
                rec["c6"] = {"orientation": o, "mask": list(m), "program": text}
                if rec["w"] is None:
                    rec["w"] = {"orientation": o, "mask": list(m), "program": text, "also_c6": True}
                break
            # (3) the witness-aware acceptor (only until its first acceptance)
            if rec["w"] is None:
                okw, infow, cert = wcheck(L, [clause], **WCFG)
                if okw:
                    # exact evaluator as independent evidence on an acceptance (a definite counterexample here
                    # would be a CONSISTENCY ALARM); 5 CPU-s at most
                    try:
                        T = S10.Trees()
                        model = S10.Model(T, S10.Prog(text), deadline=time.process_time() + 5)
                        pool, _ = S10.build_pool(model, random.Random("pool:" + text))
                        r = S10.test_law(model, L, pool, random.Random("law:" + text))
                        ev = [r["verdict"], r["tested"], r["unknown"]]
                        if r["verdict"] == "reject":
                            rec["alarm"] = {"program": text, "env": r.get("env"), "value": r.get("value")}
                    except (RecursionError, S10.NonFunctional) as e:
                        ev = ["error", repr(e)[:60], 0]
                    rec["w"] = {"orientation": o, "mask": list(m), "program": text, "also_c6": False,
                                "c6_info": str(info6)[:80], "branches": len(cert), "evaluator": ev}
    except _Timeout:
        rec["capped"] = True
    except Exception as e:                                   # noqa: BLE001
        rec["error"] = repr(e)[:200]
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    rec["secs"] = round(time.process_time() - c0, 2)
    rec["time"] = now()
    return rec


def cmd_run(a):
    items = law_set(a.set)
    if a.limit:
        items = items[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r and not (a.redo_capped and r.get("capped"))}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "set": a.set, "laws": len(items), "cap_s": a.cap,
                                 "wcheck_settings": WCFG, "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/msweep.py", "p9/wcheck.py", "p8/variants.py",
                                                                      "protected/phase6/clause6.py",
                                                                      "p8/serendip10.py")}}) + "\n")
    todo = [it + (a.cap,) for it in items if it[0] not in done]
    print(f"{now()} set {a.set}: {len(items)} laws, {len(done)} done, {len(todo)} to do; cap {a.cap} s per law, "
          f"{a.workers} workers, wall {a.wall} s", flush=True)
    from p9 import pool9
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item[0], "law": item[1], "tag": item[2], "ops": 0, "masks": 0, "tried": 0, "refuted": 0,
                   "nonfunctional": 0, "c6": None, "w": None, "capped": True, "secs": a.cap, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    n, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.cap + 25, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {n} laws, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    last = {}
    for r in rows:
        if "id" in r:
            last[r["id"]] = r                      # a law redone with a larger cap replaces its earlier row
    rows = list(last.values())
    print(f"file {a.out}: set {head.get('set')}, started {head.get('time')}, laws recorded {len(rows)} of "
          f"{head.get('laws')}, wcheck {str(head.get('sha256', {}).get('p9/wcheck.py'))[:12]}")
    tab = {}
    for r in rows:
        t = tab.setdefault(r["tag"], {"n": 0, "c6": 0, "w": 0, "w_only": 0, "none": 0, "capped": 0, "err": 0,
                                      "secs": 0.0, "tried": 0, "refuted": 0})
        t["n"] += 1
        t["secs"] += r["secs"]
        t["tried"] += r["tried"]
        t["refuted"] += r["refuted"]
        if r.get("error"):
            t["err"] += 1
        if r.get("alarm"):
            t["alarm"] = t.get("alarm", 0) + 1
        if r["c6"]:
            t["c6"] += 1
        if r["w"]:
            t["w"] += 1
            if not r["c6"]:
                t["w_only"] += 1
        if not r["w"] and not r["c6"]:
            t["none"] += 1
            if r["capped"]:
                t["capped"] += 1
    print(f"{'set':12} {'laws':>5} {'mask: check_law':>16} {'mask: wcheck':>13} {'wcheck only':>12} {'no mask':>8} "
          f"{'(capped)':>9} {'errors':>6} {'masks tried':>12} {'refuted':>8} {'cpu s':>8}")
    for k in sorted(tab):
        t = tab[k]
        print(f"{k:12} {t['n']:5d} {t['c6']:16d} {t['w']:13d} {t['w_only']:12d} {t['none']:8d} {t['capped']:9d} "
              f"{t['err']:6d} {t['tried']:12d} {t['refuted']:8d} {t['secs']:8.1f}")
    print("CONSISTENCY ALARMS (exact evaluator refutes a wcheck-only acceptance):", sum(t.get("alarm", 0) for t in tab.values()))
    wo = [r for r in rows if r["w"] and not r["c6"]]
    if wo:
        print("wcheck-only laws: capped before check_law had seen every mask:", sum(r["capped"] for r in wo),
              "| by ops:", {o: sum(1 for r in wo if r["ops"] == o) for o in sorted({r["ops"] for r in wo})})


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.msweep")
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--set", default="dev-hard")
    ap.add_argument("--out", required=True)
    ap.add_argument("--cap", type=float, default=15.0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--redo-capped", dest="redo_capped", action="store_true")
    a = ap.parse_args(argv)
    cmd_run(a) if a.cmd == "run" else cmd_table(a)


if __name__ == "__main__":
    main()
