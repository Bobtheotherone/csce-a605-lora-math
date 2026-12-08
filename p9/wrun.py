"""p9.wrun: run the witness-aware checker (p9.wcheck) over pairs (program, oriented law) of a D3 universe.

  python -m p9.wrun run   --universe dev|main --set stageC|leads --out runs9/wcheck/<name>.jsonl
                          [--workers N] [--timeout S] [--wall S] [--limit N] [--shard i/n] [--strong-only]
  python -m p9.wrun table --run runs9/wcheck/<name>.jsonl

Sets:
  stageC  every pair D3's stage C examined (survivors, home sample, instance sample/representatives, cross = pairs
          with a definite counterexample on disk, trivial sample).  Used for validation: the acceptances of check_law
          must be kept, and an acceptance of a cross / trivial pair is a CONSISTENCY ALARM.
  leads   the uncertified leads of D3's report (leads.json): pairs on open-entry classes that pass every exact test.
A run appends one JSON line per pair and resumes where it stopped; the first line of a new file is a header with the
clock time, the hashes of the code and inputs, and the settings (provenance before checking).  The wall limit stops
the run cleanly; unfinished pairs are picked up by the next call (a short burst is a call with --wall 280).
Human-written machinery: this module and p9.wcheck (Claude, lab agent, 2026-11-30); the pairs and their kinds are D3's.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import os
import signal
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3"


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read_jsonl(p):
    p = Path(p)
    out = []
    if p.exists():
        for line in p.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                try:
                    out.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
    return out


class _Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise _Timeout()


def _task(item):
    """One pair in a worker process.  A crash or a timeout is recorded and never read as an acceptance."""
    from protected.phase5.terms5 import parse_law
    from p8.serendip10 import parse_clauses
    from p9 import wcheck as W
    pid, ol, kind, law_text, prog_text, timeout, cfg = item
    c0 = time.process_time()
    signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, timeout)
    try:
        ok, info, cert = W.wcheck(parse_law(law_text), parse_clauses(prog_text), **cfg)
        nb = len(cert) if cert else 0
        depth = _proof_depth(cert) if cert else 0
        out = {"accepted": bool(ok), "info": str(info)[:240], "branches": nb, "proof_depth": depth}
    except _Timeout:
        out = {"accepted": None, "info": "timeout"}
    except Exception as e:                                   # noqa: BLE001  (recorded, never an acceptance)
        out = {"accepted": None, "info": f"error {e!r}"[:240]}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    out.update(pid=pid, ol=ol, kind=kind, law=law_text, secs=round(time.process_time() - c0, 3), time=now())
    return out


def _proof_depth(cert):
    def d(node):
        if node is None or node[0] != "cl":
            return 0
        return 1 + max([d(c) for c in node[3]] or [0])
    return max(d(b["proof"]) for b in cert)


def load_pairs(universe, which, strong_only=False):
    d = D3 / universe
    U = json.loads((d / "universe.json").read_text(encoding="utf-8"))
    P = {p["pid"]: p for p in json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]}
    items = []
    if which == "stageC":
        for r in read_jsonl(d / "stageC.jsonl"):
            items.append((r["pid"], r["ol"], r["kind"], r["law"], P[r["pid"]]["text"]))
    elif which == "leads":
        lk = {}
        for o in U["olaws"]:
            lk[o["law"]] = o["ol"]
        rows = json.loads((d / "leads.json").read_text(encoding="utf-8"))["rows"]
        for z in rows:
            if strong_only and z["B_unknown"] != 0:
                continue
            kind = "lead:decided" if z["B_unknown"] == 0 else ("lead:undecided" if z["B_unknown"] == z["B_tested"]
                                                              else "lead:partial")
            items.append((z["pid"], lk[z["law"]], kind, z["law"], z["program"]))
    else:
        raise SystemExit("unknown set")
    return items, d


def cmd_run(a):
    from p9 import wcheck as W
    cfg = dict(W.DEFAULTS)
    for kv in a.set_cfg or []:
        k, v = kv.split("=")
        cfg[k] = int(v)
    items, d = load_pairs(a.universe, a.set, a.strong_only)
    if a.shard:
        i, n = (int(z) for z in a.shard.split("/"))
        items = [it for j, it in enumerate(items) if j % n == i]
    if a.limit:
        items = items[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = read_jsonl(out)
    done = {(r["pid"], r["ol"]) for r in prev if "pid" in r}
    if not prev:
        head = {"header": True, "time": now(), "universe": a.universe, "set": a.set, "settings": cfg,
                "timeout_s": a.timeout, "workers": a.workers, "pairs_in_set": len(items),
                "sha256": {"p9/wcheck.py": sha(LAB / "p9" / "wcheck.py"), "p9/wrun.py": sha(LAB / "p9" / "wrun.py"),
                           "protected/phase6/clause6.py": sha(LAB / "protected" / "phase6" / "clause6.py"),
                           "universe.json": sha(d / "universe.json"), "programs.json": sha(d / "programs.json")},
                "python": sys.version.split()[0], "host": os.uname().nodename}
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(head) + "\n")
    else:
        h = prev[0]
        cur = sha(LAB / "p9" / "wcheck.py")
        if h.get("header") and h["sha256"]["p9/wcheck.py"] != cur:
            raise SystemExit("p9/wcheck.py changed since this run file was started: use a new --out")
    todo = [it + (a.timeout, cfg) for it in items if (it[0], it[1]) not in done]
    print(f"{now()} {a.universe}/{a.set}: {len(items)} pairs, {len(done)} done, {len(todo)} to do, "
          f"{a.workers} workers, timeout {a.timeout} s, wall {a.wall} s", flush=True)
    t0 = time.time()
    n = 0
    ctx = mp.get_context("fork")
    with ctx.Pool(a.workers, maxtasksperchild=200) as pool, out.open("a", encoding="utf-8") as fh:
        for rec in pool.imap_unordered(_task, todo, chunksize=1):
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            n += 1
            if time.time() - t0 > a.wall:
                print(f"{now()} wall limit reached after {n} pairs; resume with the same command", flush=True)
                pool.terminate()
                break
    print(f"{now()} done this call: {n} pairs in {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    rows = read_jsonl(LAB / (a.run or a.out))
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "pid" in r]
    print(f"run file {a.run or a.out}: header time {head.get('time')}, wcheck sha256 "
          f"{head.get('sha256', {}).get('p9/wcheck.py', '?')[:16]}, pairs recorded {len(rows)} of "
          f"{head.get('pairs_in_set')}")
    tab = {}
    for r in rows:
        k = r["kind"]
        t = tab.setdefault(k, {"n": 0, "acc": 0, "rej": 0, "timeout": 0, "error": 0, "secs": 0.0})
        t["n"] += 1
        t["secs"] += r["secs"]
        if r["accepted"] is True:
            t["acc"] += 1
        elif r["accepted"] is False:
            t["rej"] += 1
        elif r["info"] == "timeout":
            t["timeout"] += 1
        else:
            t["error"] += 1
    print(f"{'kind':20} {'pairs':>6} {'accepted':>8} {'rejected':>8} {'timeout':>7} {'error':>5} {'cpu s':>8}")
    for k in sorted(tab):
        t = tab[k]
        print(f"{k:20} {t['n']:6d} {t['acc']:8d} {t['rej']:8d} {t['timeout']:7d} {t['error']:5d} {t['secs']:8.1f}")
    why = {}
    for r in rows:
        if r["accepted"] is not True:
            w = r["info"].split(":")[0][:40]
            why[w] = why.get(w, 0) + 1
    print("not accepted, by reason:", dict(sorted(why.items(), key=lambda z: -z[1])))
    acc = [r for r in rows if r["accepted"] is True]
    if acc:
        dd = {}
        for r in acc:
            dd[r.get("proof_depth", 0)] = dd.get(r.get("proof_depth", 0), 0) + 1
        print("accepted pairs by deepest derivation (clause nesting):", dict(sorted(dd.items())))
        print("accepted: distinct programs", len({r["pid"] for r in acc}), "| distinct oriented laws",
              len({r["ol"] for r in acc}))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.wrun")
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--universe", default="dev", choices=["dev", "main"])
    ap.add_argument("--set", default="stageC", choices=["stageC", "leads"])
    ap.add_argument("--out", default="")
    ap.add_argument("--run", default="")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--shard", default="")
    ap.add_argument("--strong-only", dest="strong_only", action="store_true")
    ap.add_argument("--set-cfg", dest="set_cfg", action="append", help="override a wcheck setting, e.g. sld_depth=4")
    a = ap.parse_args(argv)
    if a.cmd == "run":
        if not a.out:
            raise SystemExit("--out is required")
        cmd_run(a)
    else:
        cmd_table(a)


if __name__ == "__main__":
    main()
