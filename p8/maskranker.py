"""Role E1 (swarm 2026-11-20): the LoRA as the MASK proposer, trained on certified-valid SETS.

General machinery (rule A1): nothing here is specific to a law; development and tuning use non-target laws only.

Mask format (swarm convention): '<o>:<bits>', o = L (the law as written, canonical) or D (terms5.dual of the law);
bits over clause6.internal_nodes(rhs)[:-1] of the oriented law in post-order, '1' = active.
Program = clause6.mask_clause(oriented_law, {i : bits[i] == '1'}).

The model.  A proposer q(m | law) over the finite mask space M(law) = {L, D} x {0,1}^n.  The language model scores a
mask autoregressively: first the orientation token, then one bit per non-root node; every scored position is
renormalised over its two admissible tokens, and every other token of the target text is forced.  Hence
sum_{m in M(law)} q(m | law) = 1 exactly, and the exact decreasing-probability order of M(law) is obtained by
scoring every mask (|M| <= 2^(n+1), n <= 9 here).

The objective (derivation in research/swarm_20261120/E1.md).  With V(law) the certified-valid set,
  SET     loss = -log q(V)        = -log sum_{m in V} q(m)          (marginal likelihood of the valid set)
  SINGLE  loss = -log q(r)          for one representative r in V    (imitation; r = first valid in default order)
  UNIFORM loss = -(1/|V|) sum_{m in V} log q(m)                     (multi-target imitation)
-log q(r) = -log q(V) - log q(r | V): imitation adds a selection term that is irrelevant to the checker, and the
uniform loss adds at least log|V|.  Effort (T12.3, EffortSharp): the first valid mask in decreasing-probability
order has rank <= 1 + (1 - q(V)) / max_V q.

Commands (run from lab/, PYTHONPATH = lab/compat;lab):
  python -m p8.maskranker pool                 build the law pool (non-target dev laws + certified rows), held-out split
  python -m p8.maskranker validsets [--part dev|eval|...] [--timeout 3]   certified-valid sets (resumable)
  python -m p8.maskranker baselines            default order, interleaved order, retrieval, per-node logistic ranker
  python -m p8.maskranker train --obj set|single|uniform --model Qwen3-0.6B ...   (GPU lock runs8/swarm/GPU.lock)
  python -m p8.maskranker score --adapter DIR  rank every mask of every evaluation law
  python -m p8.maskranker evaluate             hit@k and checker seconds to the first accepted mask
  python -m p8.maskranker boxdata              training rows for Qwen3.5-27B on the box (mask mode)
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import os
import random
import sys
import threading
import time
from itertools import combinations
from pathlib import Path

from protected.phase5.terms5 import parse_law, class_key, dual, show_law, show
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K

LAB = K.LAB
OUT = LAB / "runs8" / "swarm" / "E1"
REPORT = LAB / "research" / "swarm_20261120" / "E1.md"
GPU_LOCK = LAB / "runs8" / "swarm" / "GPU.lock"
ROLE = "E1"


# ------------------------------------------------------------------ split, orientation, masks
def held_out(law_text: str) -> bool:
    """Swarm HELD-OUT RULE: held out iff the first hex digit of sha256(class key) is one of 0123."""
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def orient(law, o: str):
    return law if o == "L" else dual(law)


def n_bits(L) -> int:
    return len(C.internal_nodes(L[1])) - 1


def bit_strings(n: int):
    """All bit strings of length n in the symbolic default order: by number of active nodes, then lexicographic
    order of the active index tuple (clausedsl6.masks / p8.variants.all_masks)."""
    for size in range(n + 1):
        for m in combinations(range(n), size):
            s = set(m)
            yield "".join("1" if i in s else "0" for i in range(n))


def mask_set(bits: str) -> set:
    return {i for i, b in enumerate(bits) if b == "1"}


def mask_program(L, bits: str):
    assert len(bits) == n_bits(L), (bits, show_law(L))
    return [C.mask_clause(L, mask_set(bits))]


def mask_text(law, m: str) -> str:
    o, bits = m.split(":")
    L = orient(law, o)
    return D.show_program(mask_program(L, bits), D.nvars(L))


def all_masks(law):
    """Every mask of the law in the symbolic default order of p8.variants.greedy: every mask of the law as written
    (by size, then lexicographic), then every mask of the dual."""
    n = n_bits(law)
    return [f"{o}:{b}" for o in "LD" for b in bit_strings(n)]


def interleaved_order(law):
    """A stronger symbolic order: by size, the law's and the dual's masks of one size alternating."""
    n = n_bits(law)
    out = []
    for size in range(n + 1):
        for m in combinations(range(n), size):
            s = set(m)
            b = "".join("1" if i in s else "0" for i in range(n))
            out += [f"L:{b}", f"D:{b}"]
    return out


def recover_mask(law_text: str, prog_text: str, o_hint: str | None = None) -> list:
    """Masks (in the swarm format) whose program text equals prog_text."""
    law = parse_law(law_text)
    out = []
    for o in "LD":
        if o_hint and o != o_hint:
            continue
        L = orient(law, o)
        nv = D.nvars(L)
        for b in bit_strings(n_bits(L)):
            if D.show_program(mask_program(L, b), nv) == prog_text:
                out.append(f"{o}:{b}")
    return out


# ------------------------------------------------------------------ the exact checker with a wall-clock limit
class CheckTimeout(Exception):
    pass


_SET = ctypes.PYFUNCTYPE(ctypes.c_int, ctypes.c_ulong, ctypes.py_object)(("PyThreadState_SetAsyncExc", ctypes.pythonapi))
_CLR = ctypes.PYFUNCTYPE(ctypes.c_int, ctypes.c_ulong, ctypes.c_void_p)(("PyThreadState_SetAsyncExc", ctypes.pythonapi))


class _FT(ctypes.Structure):
    _fields_ = [("lo", ctypes.c_uint32), ("hi", ctypes.c_uint32)]


def _thread_cpu_reader():
    """A function returning the CPU seconds (user + kernel) of the CALLING thread's OS thread, readable from another
    thread (Windows: OpenThread + GetThreadTimes).  None where unavailable (then the limit is wall-clock)."""
    if not K.WINDOWS:
        return None
    k32 = ctypes.windll.kernel32
    k32.OpenThread.restype = ctypes.c_void_p
    k32.OpenThread.argtypes = [ctypes.c_uint32, ctypes.c_int, ctypes.c_uint32]
    k32.GetThreadTimes.argtypes = [ctypes.c_void_p] + [ctypes.POINTER(_FT)] * 4
    k32.CloseHandle.argtypes = [ctypes.c_void_p]
    h = k32.OpenThread(0x0800, 0, threading.get_native_id())        # THREAD_QUERY_LIMITED_INFORMATION
    if not h:
        return None

    def read():
        a, b, c, d = _FT(), _FT(), _FT(), _FT()
        if not k32.GetThreadTimes(h, ctypes.byref(a), ctypes.byref(b), ctypes.byref(c), ctypes.byref(d)):
            return None
        return ((c.hi << 32 | c.lo) + (d.hi << 32 | d.lo)) * 1e-7

    read.close = lambda: k32.CloseHandle(h)
    return read


def timed_call(fn, args, timeout: float, wall_factor: float = 8.0):
    """Run fn(*args) in this thread; once the thread has used `timeout` CPU seconds (Windows; elsewhere wall-clock
    seconds), or after wall_factor * timeout wall seconds, an exception is injected into it (the checker is pure
    Python, so it stops at the next bytecode boundary).  A CPU-time limit makes the verdicts independent of how
    loaded the shared machine is.  Returns (result, timed_out).  A late timer is cancelled under a lock and a pending
    injected exception is cleared, so a call that finished is never reported as timed out."""
    tid = threading.get_ident()
    cpu = _thread_cpu_reader()
    c0 = cpu() if cpu else None
    done = threading.Event()
    lock = threading.Lock()
    st = {"finished": False}

    def killer():
        w0 = time.perf_counter()
        while True:
            if cpu is None or c0 is None:
                if done.wait(timeout):
                    return
                break
            if done.wait(0.05):
                return
            used = (cpu() or 0.0) - c0
            if used >= timeout or time.perf_counter() - w0 >= wall_factor * timeout:
                break
        with lock:
            if not st["finished"]:
                _SET(tid, CheckTimeout)

    th = threading.Thread(target=killer, daemon=True)
    th.start()
    try:
        try:
            res = fn(*args)
        finally:
            with lock:
                st["finished"] = True
                _CLR(tid, None)
            done.set()
    except CheckTimeout:
        th.join()
        if cpu:
            cpu.close()
        return None, True
    th.join()
    if cpu:
        cpu.close()
    return res, False


def check_mask(law, m: str, mb: int = 20000, timeout: float = 3.0):
    """Exact clause checker (protected.phase6.clause6.check_law, branch limit mb, depth 2) on the mask program.
    Returns (verdict, seconds, why): verdict 1 = accepted, 0 = rejected, -1 = wall-clock limit reached (not accepted).
    Thread CPU time is measured (time.thread_time), so a loaded machine does not inflate the cost."""
    o, bits = m.split(":")
    L = orient(law, o)
    prog = mask_program(L, bits)
    c0, w0 = time.thread_time(), time.perf_counter()
    try:
        res, to = timed_call(C.check_law, (L, prog, mb, 2), timeout)
    except RecursionError:
        res, to = (False, "recursion"), False
    secs = time.thread_time() - c0
    if to:
        return -1, round(secs, 4), "timeout"
    ok, why = res
    return (1 if ok else 0), round(secs, 4), (why if not ok else "ok")[:60]


# ------------------------------------------------------------------ io helpers
def jload(p):
    return json.loads(Path(p).read_text(encoding="utf-8"))


def jdump(obj, p):
    Path(p).parent.mkdir(parents=True, exist_ok=True)
    tmp = Path(str(p) + ".tmp")
    tmp.write_text(json.dumps(obj, indent=1), encoding="utf-8")
    os.replace(tmp, p)


def jsonl(p):
    p = Path(p)
    if not p.exists():
        return []
    out = []
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass                      # a line cut by a stop; it is recomputed on resume
    return out


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def power_ok() -> bool:
    return K.on_ac()


# ------------------------------------------------------------------ the law pool (non-target) and the held-out split
DEV_POOLS = ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json")


def cmd_pool(a):
    """Non-target law pool: phase-5 development pools (every split; status HARD, MODEL, FIN), the laws of the
    certified clause rows (runs8/clause/rows_clause.json) and the ten public Austin laws; firewall applied
    (p8.common.firewall_keys: open list, listed order-five laws, ALPS proven-Austin ladder units).  Plus 30
    TRIVIAL laws as a soundness sanity set (no mask may be accepted on a trivial law).  Held-out rule applied."""
    from protected.phase5 import record5
    fw = K.firewall_keys()
    seen, laws = set(), []
    pri = {"HARD": 0, "MODEL": 0, "AUSTIN10": 0, "ROWS": 0, "FIN": 1, "TRIVIAL": 2}

    def add(text, status, src):
        law = parse_law(text)
        k = str(class_key(law))
        if k in fw or k in seen or not D.x_ok(law):
            return
        seen.add(k)
        laws.append({"id": f"d{len(laws):05d}", "law": text, "key": k, "status": status, "src": src,
                     "n": n_bits(law), "held_out": held_out(text)})
    for p in DEV_POOLS:
        for r in jload(LAB / p)["laws"]:
            if r["status"] in ("HARD", "MODEL", "FIN"):
                add(r["law"], r["status"], f"{Path(p).stem}/{r['split']}")
    for r in jload(LAB / "runs8/clause/rows_clause.json"):
        add(r["law"], "ROWS", "rows_clause")
    for i, t in record5.KNOWN_AUSTIN_10.items():
        add(t, "AUSTIN10", f"KNOWN_AUSTIN_10/{i}")
    triv = []
    for p in DEV_POOLS:
        for r in jload(LAB / p)["laws"]:
            if r["status"] == "TRIVIAL":
                triv.append(r["law"])
    random.Random(11).shuffle(triv)
    nt = 0
    for t in triv:
        if nt >= 30:
            break
        before = len(laws)
        add(t, "TRIVIAL", "sanity")
        nt += len(laws) - before
    rng = random.Random(2026)
    order = list(range(len(laws)))
    rng.shuffle(order)
    # computation order: held-out laws first (the evaluation set must be complete), HARD-like before FIN
    order.sort(key=lambda i: (not laws[i]["held_out"], pri[laws[i]["status"]]))
    for r, i in enumerate(order):
        laws[i]["rank"] = r
    srcs = [LAB / p for p in DEV_POOLS] + [LAB / "runs8/clause/rows_clause.json"]
    prov = {"built": K.now(), "role": ROLE, "sources": {str(s.relative_to(LAB)): K.sha_file(s) for s in srcs},
            "open_list_sha256": K.OPEN_LIST_SHA, "firewall_keys": len(fw),
            "held_out_rule": "sha256(str(class_key(parse_law(law)))).hexdigest()[0] in '0123'"}
    jdump({"prov": prov, "laws": laws}, OUT / "pool.json")
    from collections import Counter
    c = Counter((r["status"], r["held_out"]) for r in laws)
    log("pool:", len(laws), "laws;", dict(sorted(c.items())))
    return 0


# ------------------------------------------------------------------ the system's own certified mask programs (targets)
def cmd_hdata(a):
    """Certified mask programs the system found on frozen-list and ALPS-OPEN entries (rule A3: the system's own
    verified successes): the symbolic sweep (runs8/sweep/clause.jsonl), its budget probe, the ALPS-OPEN probe and the
    vetted r10 programs.  For a sweep row with `calls` = c, the first c - 1 masks of the default order were checked
    and rejected (the sweep checks masks in exactly that order), so those are KNOWN-REJECTED labels.  Nothing is
    checked here."""
    rows = []
    def add(eid, law, prog, o, src, calls=None):
        oo = {"law": "L", "dual": "D", None: None}[o]
        ms = recover_mask(law, prog, oo)
        if not ms:
            return
        m = ms[0]
        rec = {"id": eid, "law": law, "key": str(class_key(parse_law(law))), "mask": m, "src": src,
               "held_out": held_out(law), "n": n_bits(parse_law(law))}
        if calls is not None:
            order = all_masks(parse_law(law))
            pos = order.index(m)
            rec["default_rank"] = pos + 1
            rec["calls"] = calls
            rec["consistent"] = (pos + 1 == calls)
            if rec["consistent"]:
                rec["rejected_prefix"] = pos           # masks order[:pos] were checker-rejected
        rows.append(rec)
    for r in jsonl(LAB / "runs8/sweep/clause.jsonl"):
        if r.get("accepted") and r.get("kind") == "mask":
            add(r["id"], r["law"], r["program"], r["orientation"], "sweep", r["calls"])
    for r in jsonl(LAB / "runs8/sweep/budget_probe.jsonl"):
        if r.get("accepted") and r.get("kind") == "mask":
            add(r["id"], r["law"], r["program"], r["orientation"], "budget_probe", r["calls"])
    for r in jsonl(LAB / "runs8/clause/open_probe.jsonl"):
        if r.get("accepted"):
            add(r["id"], r["law"], r["program"], r.get("orientation"), "open_probe")
    for r in jsonl(LAB / "runs8/clause/r10_s0_vet.jsonl"):
        if r.get("check_law", [False])[0]:
            add(r["id"], r["law"], r["program"], None, "r10_vet:" + r.get("by", "?"))
    # one row per class: the sweep row first (it carries the rejected prefix)
    best = {}
    for r in rows:
        k = r["key"]
        if k not in best or ("rejected_prefix" in r and "rejected_prefix" not in best[k]):
            best[k] = r
    rows = list(best.values())
    srcs = ["runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl", "runs8/clause/open_probe.jsonl",
            "runs8/clause/r10_s0_vet.jsonl"]
    prov = {"built": K.now(), "role": ROLE, "sources": {s: K.sha_file(LAB / s) for s in srcs}}
    jdump({"prov": prov, "rows": rows}, OUT / "hdata.json")
    from collections import Counter
    log("hdata:", len(rows), "classes;", dict(Counter((r["src"].split(":")[0], r["held_out"]) for r in rows)),
        "| sweep rows consistent with the default order:", sum(1 for r in rows if r.get("consistent")),
        "of", sum(1 for r in rows if "consistent" in r))
    return 0


# ------------------------------------------------------------------ certified-valid sets (non-target laws only)
def cmd_validsets(a):
    """For every law of the pool (shard a.shard of a.shards, in pool rank order): check every mask of both
    orientations with the exact checker (branch limit a.mb, CPU limit a.timeout s per mask).  One JSON line per law
    (resumable).  Non-target laws only: the pool is firewall-filtered."""
    # 13:25: 64 of the 74 python processes on the shared machine run at Normal priority; at BELOW_NORMAL this job got
    # about 5 % of a core.  It runs at Normal (our own process; no system setting is touched) unless --lowprio 1.
    if a.lowprio:
        K.low_priority()
    if not power_ok():
        log("on battery: not starting")
        return 2
    pool = jload(OUT / "pool.json")["laws"]
    # 13:06: on the saturated machine, laws known to have a certified program come first (MODEL status, and the
    # classes of runs8/clause/rows_clause.json -- non-target laws with certified clause programs)
    # (training part only: the evaluation part keeps the random order, so a partial evaluation set stays unbiased)
    rk = {str(class_key(parse_law(r["law"]))) for r in jload(LAB / "runs8/clause/rows_clause.json")}
    if a.part == "train":
        pool.sort(key=lambda r: (0 if r["status"] == "MODEL" else 1 if r["key"] in rk else 2, r["rank"]))
    else:
        pool.sort(key=lambda r: r["rank"])
    if a.part:
        # 12:55: the shared machine is saturated (49 python processes, CPU 100 %): the evaluation part keeps the full
        # settings; the training part uses branch limit 2000 and 1 CPU-s per mask (certified = still certified; a
        # training valid set may miss slow masks); FIN laws are left for later.
        want = a.statuses.split(",")
        mine = [r for r in pool if r["status"] in want and r["held_out"] == (a.part == "eval")]
    else:
        mine = [r for r in pool if r["rank"] % a.shards == a.shard]
    if a.limit:
        mine = mine[:a.limit]
    done = set(load_validsets())
    of = OUT / (f"validsets_{a.part}.jsonl" if a.part else f"validsets_s{a.shard}.jsonl")
    todo = [r for r in mine if r["id"] not in done]
    log(f"validsets {a.part or a.shard}: {len(todo)} laws to do ({len(done)} done in all files); mb {a.mb}, cpu limit {a.timeout} s")
    t_start = time.time()
    for i, r in enumerate(todo):
        if a.stop_at and time.time() - t_start > a.stop_at:
            log("time limit of this run reached (resumable)")
            return 3
        law = parse_law(r["law"])
        t0 = time.time()
        checks = {}
        for m in all_masks(law):
            v, s, why = check_mask(law, m, a.mb, a.timeout)
            checks[m] = [v, s]
        rec = {"id": r["id"], "law": r["law"], "key": r["key"], "status": r["status"], "held_out": r["held_out"],
               "n": r["n"], "mb": a.mb, "cpu_limit": a.timeout, "checks": checks,
               "accepted": [m for m, v in checks.items() if v[0] == 1],
               "timeouts": sum(1 for v in checks.values() if v[0] == -1),
               "cpu": round(sum(v[1] for v in checks.values()), 3), "wall": round(time.time() - t0, 2), "time": K.now()}
        with of.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec) + "\n")
        if r["status"] == "TRIVIAL" and rec["accepted"]:
            log("ALARM: a mask was accepted on a TRIVIAL law:", r["law"], rec["accepted"][:3])
        if (i + 1) % 10 == 0:
            log(f"  {i + 1}/{len(todo)}  last: {r['status']} n={r['n']} accepted {len(rec['accepted'])} "
                f"timeouts {rec['timeouts']} cpu {rec['cpu']} s")
            if not power_ok():
                log("on battery: stopping (resumable)")
                return 2
    log("validsets shard done")
    return 0


def load_validsets():
    out = {}
    for p in sorted(OUT.glob("validsets_*.jsonl")):
        for r in jsonl(p):
            out[r["id"]] = r
    return out


# ------------------------------------------------------------------ law structure: shape, leaves, node features
def shape(t) -> str:
    return "_" if isinstance(t, int) else f"({shape(t[0])}{shape(t[1])})"


def leaves(t, acc=None) -> list:
    acc = [] if acc is None else acc
    if isinstance(t, int):
        acc.append(t)
    else:
        leaves(t[0], acc)
        leaves(t[1], acc)
    return acc


def ssa_lines(L) -> list:
    """Single-assignment description of the non-root products of the oriented law, post-order: 'h3=x*h2'."""
    x, t = L
    nodes = C.internal_nodes(t)
    name = {}
    out = []
    for i, u in enumerate(nodes):
        def nm(v):
            return show(v) if isinstance(v, int) else name[id(v)]
        name[id(u)] = f"h{i + 1}"
        out.append(f"h{i + 1}={nm(u[0])}*{nm(u[1])}")
    return out[:-1]                                     # the root is not maskable


NODE_FEATS = 40


def node_features(L) -> list:
    """A fixed-length feature vector per non-root node of the oriented law (for the LOGREG control)."""
    x, t = L
    nodes = C.internal_nodes(t)[:-1]
    parent, depth, side = {}, {id(t): 0}, {}

    def walk(u):
        if isinstance(u, int):
            return
        for j, c in enumerate(u):
            if not isinstance(c, int):
                parent[id(c)] = u
                depth[id(c)] = depth[id(u)] + 1
                side[id(c)] = j
            walk(c)
    walk(t)
    all_leaves = leaves(t)
    sub_count = {}
    for u in C.internal_nodes(t):
        sub_count[u] = sub_count.get(u, 0) + 1
    out = []
    for u in nodes:
        lv = leaves(u)
        p = parent[id(u)]
        sib = p[1 - side[id(u)]]
        f = [0.0] * NODE_FEATS
        f[0] = 1.0
        f[1 + min(len(lv), 8) - 2] = 1.0                      # 1..7: number of leaves 2..8+
        f[8 + min(depth[id(u)], 6) - 1] = 1.0                 # 8..13: depth 1..6+
        f[14] = float(side[id(u)] == 0)
        f[15] = float(p is t)
        for j in (0, 1):                                      # 16..25: each child: product / x / y / z / other var
            c = u[j]
            k = 0 if not isinstance(c, int) else 1 + min(c, 3)
            f[16 + 5 * j + k] = 1.0
        nx = lv.count(x)
        f[26 + min(nx, 3)] = 1.0                              # 26..29: number of x leaves 0..3+
        inside = set(lv)
        outside = list(all_leaves)
        for v in lv:
            outside.remove(v)
        f[30] = float(bool(inside & set(outside)))            # shares a variable with the rest of the term
        f[31] = float(inside >= set(all_leaves))              # contains every variable
        f[32] = float(isinstance(sib, int))
        f[33] = float(isinstance(sib, int) and sib == x)
        f[34] = float(x in leaves(sib))
        f[35] = float(sub_count.get(u, 0) > 1)                # the same product occurs twice
        f[36] = float(len(set(lv)) == 1)                      # a power of one variable
        f[37] = float(x in lv and len(lv) == 2)
        f[38] = len(lv) / max(1, len(all_leaves))
        f[39] = float(isinstance(u[0], int) and isinstance(u[1], int) and u[0] == u[1])
        out.append(f)
    return out


def orient_features(L) -> list:
    x, t = L
    lx, rx = leaves(t[0]).count(x), leaves(t[1]).count(x)
    return [1.0, float(isinstance(t[0], int)), float(isinstance(t[1], int)), float(lx > 0), float(rx > 0),
            float(t[0] == x), float(t[1] == x), min(lx, 3) / 3, min(rx, 3) / 3]


# ------------------------------------------------------------------ evaluation of an ordering
def first_valid(order, checks):
    """(rank of the first accepted mask or None, CPU-seconds until it is reached (or until the order is exhausted))."""
    cost = 0.0
    for j, m in enumerate(order):
        v, s = checks[m]
        cost += s
        if v == 1:
            return j + 1, cost
    return None, cost


def summarize_ranks(rs, cs, nM):
    """rs: ranks (None = no accepted mask in the order); cs: CPU-seconds; nM: mask counts (rank of a miss)."""
    import statistics
    n = len(rs)
    if n == 0:
        return {}
    eff = [r if r is not None else m for r, m in zip(rs, nM)]
    return {"laws": n, "hit1": round(sum(1 for r in rs if r and r <= 1) / n, 4),
            "hit4": round(sum(1 for r in rs if r and r <= 4) / n, 4),
            "hit16": round(sum(1 for r in rs if r and r <= 16) / n, 4),
            "mean_log2_rank": round(sum(math.log2(r) for r in eff) / n, 4),
            "mean_rank": round(sum(eff) / n, 3), "median_rank": statistics.median(eff),
            "cpu_mean": round(sum(cs) / n, 4), "cpu_median": round(statistics.median(cs), 4)}


def paired_bootstrap(a, b, B=4000, seed=0):
    """Mean of a - b with a 95% percentile interval (paired, laws resampled)."""
    rng = random.Random(seed)
    n = len(a)
    d = [x - y for x, y in zip(a, b)]
    mu = sum(d) / n
    bs = []
    for _ in range(B):
        s = 0.0
        for _ in range(n):
            s += d[rng.randrange(n)]
        bs.append(s / n)
    bs.sort()
    return round(mu, 4), round(bs[int(0.025 * B)], 4), round(bs[int(0.975 * B)], 4)


# ------------------------------------------------------------------ symbolic and retrieval orders
def default_index(law):
    return {m: i for i, m in enumerate(all_masks(law))}


def order_by_score(law, score: dict):
    """Masks by decreasing score; ties by the default order (deterministic)."""
    di = default_index(law)
    return sorted(di, key=lambda m: (-score.get(m, -1e18), di[m]))


class Retrieval:
    """Nearest training law of the same right-hand-side tree shape (leaf-sequence Hamming similarity); its certified
    masks first (default order), then the rest of the default order.  kNN variant: votes of the k nearest laws."""

    def __init__(self, train):
        self.by_shape = {}
        for r in train:
            L = parse_law(r["law"])
            self.by_shape.setdefault(shape(L[1]), []).append((leaves(L[1]), r["accepted"], r["id"]))

    def neighbours(self, law, k):
        lv = leaves(law[1])
        cand = self.by_shape.get(shape(law[1]), [])
        sc = [(sum(1 for a, b in zip(lv, l2) if a == b), -j, acc) for j, (l2, acc, _) in enumerate(cand)]
        sc.sort(reverse=True)
        return sc[:k]

    def order(self, law, k=1):
        nb = self.neighbours(law, k)
        score = {}
        for s, _, acc in nb:
            for m in acc:
                score[m] = score.get(m, 0.0) + 1.0 + s / 100.0
        return order_by_score(law, score)


class Freq:
    """Population prior: how often each mask is certified among training laws of the same tree shape."""

    def __init__(self, train):
        self.c = {}
        for r in train:
            L = parse_law(r["law"])
            d = self.c.setdefault(shape(L[1]), {})
            for m in r["accepted"]:
                d[m] = d.get(m, 0) + 1

    def order(self, law):
        return order_by_score(law, self.c.get(shape(law[1]), {}))


# ------------------------------------------------------------------ the LOGREG control (non-LLM, per-node logistic)
class LogReg:
    """q(o, bits | law) = softmax_o(w_o . g(o)) * prod_i Bernoulli(bits_i; sigmoid(w . f_i(o))).  Trained with the
    same three objectives as the LoRA (SET / SINGLE / UNIFORM), Adam, full batch, CPU."""

    def __init__(self, obj="set", epochs=400, lr=0.05, l2=1e-3, seed=0):
        self.obj, self.epochs, self.lr, self.l2, self.seed = obj, epochs, lr, l2, seed

    @staticmethod
    def law_tensors(law):
        import torch
        out = {}
        for o in "LD":
            L = orient(law, o)
            out[o] = (torch.tensor(node_features(L)), torch.tensor(orient_features(L)))
        return out

    def logq_all(self, law, T=None):
        """log q for every mask of the law (dict)."""
        import torch
        T = T or self.law_tensors(law)
        n = n_bits(law)
        bits = torch.tensor([[int(c) for c in b] for b in bit_strings(n)], dtype=torch.float32)
        with torch.no_grad():
            lo = torch.stack([T[o][1] @ self.wo for o in "LD"]).log_softmax(0)
            res = {}
            for k, o in enumerate("LD"):
                z = T[o][0] @ self.w
                lp = (bits * torch.nn.functional.logsigmoid(z) + (1 - bits) * torch.nn.functional.logsigmoid(-z)).sum(1)
                for b, v in zip(bit_strings(n), (lp + lo[k]).tolist()):
                    res[f"{o}:{b}"] = v
        return res

    def fit(self, rows, rep):
        """rows: [(law, valid masks)], rep: {index: representative mask} for SINGLE.  Vectorised: every node of
        every (law, orientation) is one row of F; a mask's log-probability is a sparse sum over its nodes."""
        import torch
        F_ = torch.nn.functional
        torch.manual_seed(self.seed)
        feats, gL, gD = [], [], []
        pi, ni, mrow, mlaw, mori = [], [], [], [], []           # sparse incidence (mask row, node column)
        for li, (law, V) in enumerate(rows):
            base = {}
            for o in "LD":
                L = orient(law, o)
                base[o] = len(feats)
                feats += node_features(L)
                (gL if o == "L" else gD).append(orient_features(L))
            for m in ([rep[li]] if self.obj == "single" else V):
                o, b = m.split(":")
                r = len(mlaw)
                mlaw.append(li)
                mori.append(0 if o == "L" else 1)
                for i, c in enumerate(b):
                    (pi if c == "1" else ni).append((r, base[o] + i))
        Fm = torch.tensor(feats)
        G = torch.stack([torch.tensor(gL), torch.tensor(gD)], 1)          # [laws, 2, g]
        nm, nn_ = len(mlaw), len(feats)

        def sp(pairs):
            idx = torch.tensor(pairs, dtype=torch.long).t() if pairs else torch.zeros(2, 0, dtype=torch.long)
            return torch.sparse_coo_tensor(idx, torch.ones(idx.shape[1]), (nm, nn_)).coalesce()
        Pm, Nm = sp(pi), sp(ni)
        mlaw_t, mori_t = torch.tensor(mlaw), torch.tensor(mori)
        maxv = max(mlaw.count(i) for i in set(mlaw))
        pad = torch.full((len(rows), maxv), nm, dtype=torch.long)
        cnt = [0] * len(rows)
        for r, li in enumerate(mlaw):
            pad[li, cnt[li]] = r
            cnt[li] += 1
        has = torch.tensor([c > 0 for c in cnt])
        cnt_t = torch.tensor(cnt, dtype=torch.float32)
        self.w = torch.zeros(NODE_FEATS, requires_grad=True)
        self.wo = torch.zeros(G.shape[2], requires_grad=True)
        opt = torch.optim.Adam([self.w, self.wo], lr=self.lr)
        for ep in range(self.epochs):
            opt.zero_grad()
            z = Fm @ self.w
            lp = torch.sparse.mm(Pm, F_.logsigmoid(z)[:, None]).squeeze(1) + \
                torch.sparse.mm(Nm, F_.logsigmoid(-z)[:, None]).squeeze(1)
            lo = (G @ self.wo).log_softmax(1)                               # [laws, 2]
            lq = lp + lo[mlaw_t, mori_t]
            lqp = torch.cat([lq, torch.tensor([-1e9])])[pad]                # [laws, maxv], padding = -1e9
            if self.obj == "set":
                per = torch.logsumexp(lqp, 1)
            else:
                per = (lqp * (lqp > -1e8)).sum(1) / cnt_t.clamp(min=1)
            loss = -(per[has]).mean() + self.l2 * (self.w.pow(2).sum() + self.wo.pow(2).sum())
            loss.backward()
            opt.step()
        self.final_loss = float(loss)
        return self


# ------------------------------------------------------------------ data split used by every learner
_AUSTIN = None


def austin_keys() -> set:
    """Class keys of the ALPS AUSTIN_PROVEN laws (runs8/alps_status.json: law texts and status labels only, rule A4).
    The swarm brief forbids them for development.  D2's audit (D2.md 5.4) found 23 of them in pool.json; E1's audit
    (runs8/swarm/E1/audit_austin.py) found 17 in the training set of every dev-trained adapter of sessions 2 and 3.
    From 2026-11-20 16:10 they are excluded from every training and evaluation set (dev_split(clean=True))."""
    global _AUSTIN
    if _AUSTIN is None:
        st = jload(LAB / "runs8/alps_status.json")
        _AUSTIN = {str(class_key(parse_law(r["law"]))) for r in st["rows"] if r["status"] == "AUSTIN_PROVEN"}
    return _AUSTIN


def dev_split(min_train=0, clean=True):
    """(train rows, eval-A rows) from the stored valid sets.  Train: pool laws NOT held out (TRIVIAL sanity laws
    excluded).  Eval A: held-out pool laws (all of them; those with an empty valid set are reported separately).
    clean=True (default from 16:10): ALPS AUSTIN_PROVEN classes removed from both."""
    vs = load_validsets()
    ak = austin_keys() if clean else set()
    tr = [r for r in vs.values() if not r["held_out"] and r["status"] != "TRIVIAL" and r["key"] not in ak]
    ev = [r for r in vs.values() if r["held_out"] and r["status"] != "TRIVIAL" and r["key"] not in ak]
    tr.sort(key=lambda r: r["id"])
    ev.sort(key=lambda r: r["id"])
    return tr, ev


def representative(r):
    """SINGLE target: the first certified mask in the default order (the convention of the system's sweep)."""
    law = parse_law(r["law"])
    for m in all_masks(law):
        if r["checks"][m][0] == 1:
            return m
    return None


def hdata_rows(held):
    rows = jload(OUT / "hdata.json")["rows"]
    return [r for r in rows if r["held_out"] == held]


def target_labels():
    """Extra labels on target laws from my own capped checks (runs8/swarm/E1/target_checks.jsonl)."""
    lab = {}
    for r in jsonl(OUT / "target_checks.jsonl"):
        lab.setdefault(r["key"], {})[r["mask"]] = r["verdict"]
    return lab


def eval_B_order(r, order, extra):
    """Partial-label evaluation on a held-out target row: known valid = its certified mask (+ extra accepted);
    known rejected = the default-order prefix (+ extra rejected).  Returns (R_hi, R_lo, unknown masks before R_hi)."""
    law = parse_law(r["law"])
    known = {}
    if "rejected_prefix" in r:
        for m in all_masks(law)[:r["rejected_prefix"]]:
            known[m] = 0
    for m, v in extra.get(r["key"], {}).items():
        known[m] = 1 if v == 1 else 0
    known[r["mask"]] = 1
    unk = []
    for j, m in enumerate(order):
        v = known.get(m)
        if v == 1:
            return j + 1, (j + 1 if not unk else order.index(unk[0]) + 1), unk
        if v is None:
            unk.append(m)
    raise AssertionError("certified mask missing from order")


def llm_scores(sub="scores"):
    """Stored score files: runs8/swarm/E1/<sub>/<tag>.json = {law id or target key: {mask: log q}}."""
    out = {}
    for p in sorted((OUT / sub).glob("*.json")):
        out[p.stem] = jload(p)["scores"]
    return out


def cmd_evaluate(a):
    """Every method on evaluation set A (held-out pool laws, exact) and B (held-out target rows, bounds)."""
    tr, ev = dev_split()
    trV = [r for r in tr if r["accepted"]]
    evV = [r for r in ev if r["accepted"]]
    log(f"train laws {len(tr)} (with a certified mask {len(trV)}); eval A laws {len(ev)} (with a certified mask {len(evV)})")
    hd_tr, hd_ev = hdata_rows(False), hdata_rows(True)
    methods = {}
    # symbolic orders
    methods["DEFAULT"] = lambda law, key: all_masks(law)
    methods["INTERLEAVED"] = lambda law, key: interleaved_order(law)
    fq = Freq(trV)
    methods["FREQ"] = lambda law, key: fq.order(law)
    rt = Retrieval(trV)
    methods["RETRIEVAL-1"] = lambda law, key: rt.order(law, 1)
    methods["RETRIEVAL-5"] = lambda law, key: rt.order(law, 5)
    hx = [{"law": r["law"], "accepted": [r["mask"]], "id": r["id"]} for r in hd_tr]
    rtx = Retrieval(trV + hx)
    methods["RETRIEVAL-1+X"] = lambda law, key: rtx.order(law, 1)
    fqx = Freq(trV + hx)
    methods["FREQ+X"] = lambda law, key: fqx.order(law)
    # LOGREG control: three objectives on the pool laws; SINGLE on the target rows (XONLY) and on both (+X)
    rows = [(parse_law(r["law"]), r["accepted"]) for r in trV]
    rep = {i: representative(r) for i, r in enumerate(trV)}
    xrows = [(parse_law(r["law"]), [r["mask"]]) for r in hd_tr]
    xrep = {i: r["mask"] for i, r in enumerate(hd_tr)}
    variants = [(f"LOGREG-{o.upper()}", o, rows, rep) for o in ("set", "single", "uniform")]
    variants += [("LOGREG-SINGLE-XONLY", "single", xrows, xrep),
                 ("LOGREG-SET+X", "set", rows + xrows, {**rep, **{len(rows) + i: m for i, m in xrep.items()}})]
    for name, obj, rr, rp in variants:
        if not rr:
            continue
        t0 = time.time()
        mdl = LogReg(obj, epochs=a.lr_epochs).fit(rr, rp)
        log(f"{name}: final loss {mdl.final_loss:.4f} ({time.time() - t0:.1f} s)")
        methods[name] = (lambda md: (lambda law, key: order_by_score(law, md.logq_all(law))))(mdl)
    # LLM score files; every method is evaluated on the laws that every score file covers
    sel = [t for t in (a.rest[0].split(",") if a.rest else [])]
    allsc = llm_scores()
    for tag, sc in allsc.items():
        if sel and tag not in sel:
            continue
        methods[f"LLM:{tag}"] = (lambda s: (lambda law, key: order_by_score(law, s[key]) if key in s else None))(sc)
        evV = [r for r in evV if r["id"] in sc]
        hd_ev = [r for r in hd_ev if r["key"] in sc]
    csel = [t for t in (a.rest[2].split(",") if len(a.rest) > 2 else [])]
    for tag, sc in llm_scores("scores_ctrl").items():                  # frozen learned controls
        if csel and tag not in csel:
            continue
        methods[f"CTRL:{tag}"] = (lambda s: (lambda law, key: order_by_score(law, s[key]) if key in s else None))(sc)
        evV = [r for r in evV if r["id"] in sc]
        hd_ev = [r for r in hd_ev if r["key"] in sc]
    log(f"common evaluation sets: A {len(evV)} laws, B {len(hd_ev)} rows")
    res = {"time": K.now(), "train_laws": len(tr), "train_with_mask": len(trV), "evalA_laws": len(ev),
           "evalA_with_mask": len(evV), "A": {}, "B": {}, "A_per_law": {}, "B_per_law": {}}
    extra = target_labels()
    for name, fn in methods.items():
        rs, cs, nm, ids = [], [], [], []
        for r in evV:
            law = parse_law(r["law"])
            o = fn(law, r["id"])
            if o is None:
                break
            R, c = first_valid(o, r["checks"])
            rs.append(R); cs.append(c); nm.append(len(o)); ids.append(r["id"])
        if len(rs) == len(evV):
            res["A"][name] = summarize_ranks(rs, cs, nm)
            res["A_per_law"][name] = {i: [R, round(c, 4)] for i, R, c in zip(ids, rs, cs)}
            if name.startswith("LLM:"):                       # mean held-out log q(V) (the SET objective itself)
                s = allsc[name[4:]]
                lqv = [math.log(max(1e-300, sum(math.exp(s[r["id"]][m]) for m in r["accepted"]))) for r in evV]
                res["A"][name]["mean_logqV"] = round(sum(lqv) / len(lqv), 4)
                res["A"][name]["mean_maxV_over_qV"] = round(sum(
                    max(math.exp(s[r["id"]][m]) for m in r["accepted"]) / max(1e-300, sum(math.exp(s[r["id"]][m]) for m in r["accepted"]))
                    for r in evV) / len(evV), 4)
        # eval B
        hi, lo, nunk4, per = [], [], 0, {}
        ok = True
        for r in hd_ev:
            law = parse_law(r["law"])
            o = fn(law, r["key"])
            if o is None:
                ok = False
                break
            Rh, Rl, unk = eval_B_order(r, o, extra)
            hi.append(Rh); lo.append(Rl)
            nunk4 += sum(1 for m in unk if o.index(m) < 4)
            per[r["key"]] = [Rh, Rl]
        if ok and hd_ev:
            n = len(hi)
            res["B"][name] = {"rows": n,
                              "hit1": [round(sum(1 for x in hi if x <= 1) / n, 4), round(sum(1 for x in lo if x <= 1) / n, 4)],
                              "hit4": [round(sum(1 for x in hi if x <= 4) / n, 4), round(sum(1 for x in lo if x <= 4) / n, 4)],
                              "hit16": [round(sum(1 for x in hi if x <= 16) / n, 4), round(sum(1 for x in lo if x <= 16) / n, 4)],
                              "mean_log2_rank": [round(sum(math.log2(x) for x in hi) / n, 4), round(sum(math.log2(x) for x in lo) / n, 4)],
                              "unknown_in_top4": nunk4}
            res["B_per_law"][name] = per
    # paired comparisons on A (log2 rank; a miss counts as the full mask space)
    def l2(name):
        return [math.log2(v[0] if v[0] else len(all_masks(parse_law(r["law"])))) for r, v in
                zip(evV, (res["A_per_law"][name][r["id"]] for r in evV))]
    if "DEFAULT" in res["A_per_law"]:
        res["A_vs_DEFAULT"] = {n: paired_bootstrap(l2(n), l2("DEFAULT")) for n in res["A_per_law"] if n != "DEFAULT"}
    if "DEFAULT" in res["B_per_law"]:
        dB = [math.log2(res["B_per_law"]["DEFAULT"][r["key"]][0]) for r in hd_ev]
        res["B_vs_DEFAULT_pessimistic"] = {
            n: paired_bootstrap([math.log2(res["B_per_law"][n][r["key"]][0]) for r in hd_ev], dB)
            for n in res["B_per_law"] if n != "DEFAULT"}
    outname = a.rest[1] if len(a.rest) > 1 else "eval.json"
    res["selection"] = sel
    jdump(res, OUT / outname)
    print(f"\nEVAL A (held-out pool laws with a certified mask: {len(evV)}; exact, from stored checks) -> {outname}")
    print(f"{'method':24s} {'hit1':>6s} {'hit4':>6s} {'hit16':>6s} {'log2R':>7s} {'meanR':>7s} {'medR':>5s} {'cpu_mean':>9s} {'cpu_med':>8s}  d(log2R) vs DEFAULT [95% CI]")
    for name, s in res["A"].items():
        d = res.get("A_vs_DEFAULT", {}).get(name, "")
        extra_s = f"  logq(V) {s['mean_logqV']} maxV/qV {s['mean_maxV_over_qV']}" if "mean_logqV" in s else ""
        print(f"{name:24s} {s['hit1']:6.3f} {s['hit4']:6.3f} {s['hit16']:6.3f} {s['mean_log2_rank']:7.3f} {s['mean_rank']:7.2f} "
              f"{s['median_rank']:5} {s['cpu_mean']:9.3f} {s['cpu_median']:8.3f}  {d}{extra_s}")
    print(f"\nEVAL B (held-out target rows: {len(hd_ev)}; [pessimistic, optimistic] bounds)")
    for name, s in res["B"].items():
        d = res.get("B_vs_DEFAULT_pessimistic", {}).get(name, "")
        print(f"{name:24s} hit1 {s['hit1']} hit4 {s['hit4']} hit16 {s['hit16']} log2R {s['mean_log2_rank']} "
              f"unknown@4 {s['unknown_in_top4']}  d(log2R_hi) vs DEFAULT {d}")
    return 0


# ------------------------------------------------------------------ the language-model proposer (Qwen3 + LoRA)
PROMPT = ("Mask clause for a magma law. Answer L (the law) or D (its dual), then mark every product h_i of that side "
          "1 (it becomes a premise S(a,b,h_i)) or 0 (it stays a free pair).\nL: {L}\nD: {D}\nAnswer:")
PROMPT_SHA = hashlib.sha256(PROMPT.encode()).hexdigest()


class Render:
    """Token sequences of the proposer text.  For mask m = o:bits the target is
         ' o' NL  then for each non-root node i (post-order):  'h_i=a*b' ' ' bit NL
    The decision tokens are ' L'/' D' and '0'/'1' (single tokens in the Qwen3 tokenizers; asserted)."""

    def __init__(self, tok):
        self.tok = tok
        enc = lambda s: tok.encode(s, add_special_tokens=False).ids
        lo, do, z, o, nl = enc(" L"), enc(" D"), enc(" 0"), enc(" 1"), enc("\n")
        assert len(lo) == len(do) == len(nl) == 1 and len(z) == len(o) == 2 and z[0] == o[0], (lo, do, z, o, nl)
        self.TO = {"L": lo[0], "D": do[0]}
        self.TB = {"0": z[1], "1": o[1]}
        self.SP, self.NL = z[0], nl[0]
        self.pairs = [[self.TO["L"], self.TO["D"]], [self.TB["0"], self.TB["1"]]]
        self.enc = enc
        self.cache = {}

    def law(self, law):
        k = show_law(law)
        if k not in self.cache:
            p = self.enc(PROMPT.format(L=show_law(law), D=show_law(dual(law))))
            lines = {o: [self.enc(s) for s in ssa_lines(orient(law, o))] for o in "LD"}
            self.cache[k] = (p, lines)
        return self.cache[k]

    def seq(self, law, m):
        """(token ids, decisions [(position of the decision token, pair, choice)])."""
        p, lines = self.law(law)
        o, bits = m.split(":")
        ids = list(p)
        dec = [(len(ids), 0, 0 if o == "L" else 1)]
        ids += [self.TO[o], self.NL]
        for i, b in enumerate(bits):
            ids += lines[o][i] + [self.SP]
            dec.append((len(ids), 1, int(b)))
            ids += [self.TB[b], self.NL]
        return ids, dec

    def text(self, law, m):
        ids, _ = self.seq(law, m)
        return self.tok.decode(ids)


class Proposer:
    """q(m | law) from a Qwen3 model (lab/src/qwen5.py runtime), optionally with a LoRA."""

    def __init__(self, name="Qwen3-0.6B", r=0, adapter=None, dropout=0.05):
        import torch
        from src import qwen5
        self.torch = torch
        self.name = name
        self.m = qwen5.Qwen3(name, torch.bfloat16)
        if adapter:
            self.m.load_lora(Path(adapter) / "lora.pt")
        if r:
            self.m.add_lora(r, 2 * r, dropout)
        self.R = Render(self.m.tok)
        self.cand = torch.tensor(self.R.pairs, device="cuda")              # [2, 2]

    def seq_logq(self, seqs, ckpt=False):
        """log q(m) for a list of (ids, decisions); a tensor [len(seqs)] (float32)."""
        torch = self.torch
        B, T = len(seqs), max(len(s[0]) for s in seqs)
        pad = self.m.pad
        rows, cols, pair, choice = [], [], [], []
        for i, (x, dec) in enumerate(seqs):
            for (p, k, c) in dec:
                rows.append(i); cols.append(p - 1); pair.append(k); choice.append(c)
        # one host-to-device copy per tensor (13:01: per-sequence copies left the GPU at about 30 %)
        ids = torch.tensor([x + [pad] * (T - len(x)) for x, _ in seqs], dtype=torch.long).to("cuda", non_blocking=True)
        lens = torch.tensor([len(x) for x, _ in seqs]).to("cuda")
        att = torch.arange(T, device="cuda")[None] < lens[:, None]
        pos = torch.arange(T, device="cuda")[None].expand(B, T)
        causal = torch.ones(T, T, dtype=torch.bool, device="cuda").tril()
        mask = (causal[None] & att[:, None, :]) | torch.eye(T, dtype=torch.bool, device="cuda")[None]
        h = self.m.hidden(ids, pos, mask[:, None], ckpt=ckpt)
        meta = torch.tensor([rows, cols, pair, choice], dtype=torch.long).to("cuda")
        rows_t = meta[0]
        hs = h[rows_t, meta[1]].float()                                     # [ndec, d]
        W = self.m.lm[self.cand.view(-1)].float().view(2, 2, -1)            # [pair, 2, d]
        logits = torch.einsum("nd,nkd->nk", hs, W[meta[2]])
        lp = logits.log_softmax(-1).gather(1, meta[3][:, None]).squeeze(1)
        return torch.zeros(B, device="cuda").index_add(0, rows_t, lp)

    def score_all_slow(self, law, chunk=256):
        """Reference implementation of score_all (one rendered sequence per mask)."""
        torch = self.torch
        ms = all_masks(law)
        out = {}
        with torch.no_grad():
            for s in range(0, len(ms), chunk):
                part = ms[s:s + chunk]
                lq = self.seq_logq([self.R.seq(law, m) for m in part]).tolist()
                out.update({m: round(v, 5) for m, v in zip(part, lq)})
        return out

    def score_all(self, law, chunk=256):
        """log q of every mask of the law (dict); sums to 1 over the mask space up to rounding.  14:02: all masks of
        one orientation share one template (only the bit tokens differ, at fixed positions), so the batch is built
        with tensor ops and needs no padding; the causal mask is broadcast over the batch."""
        torch = self.torch
        R = self.R
        p, lines = R.law(law)
        n = n_bits(law)
        bl = list(bit_strings(n))
        B = torch.tensor([[int(c) for c in b] for b in bl], dtype=torch.long, device="cuda")   # [N, n]
        W = self.m.lm[self.cand.view(-1)].float().view(2, 2, -1)
        out = {}
        with torch.no_grad():
            for o in "LD":
                tmpl = list(p) + [R.TO[o], R.NL]
                opos = len(p)
                bpos = []
                for i in range(n):
                    tmpl += lines[o][i] + [R.SP]
                    bpos.append(len(tmpl))
                    tmpl += [R.TB["0"], R.NL]
                T = len(tmpl)
                causal = torch.ones(T, T, dtype=torch.bool, device="cuda").tril()[None, None]
                base = torch.tensor(tmpl, dtype=torch.long, device="cuda")
                bp = torch.tensor(bpos, dtype=torch.long, device="cuda")
                lo = None
                for s in range(0, len(bl), chunk):
                    Bc = B[s:s + chunk]
                    N = Bc.shape[0]
                    ids = base[None].repeat(N, 1)
                    ids[:, bp] = torch.where(Bc == 1, R.TB["1"], R.TB["0"])
                    pos = torch.arange(T, device="cuda")[None].expand(N, T)
                    h = self.m.hidden(ids, pos, causal)
                    if lo is None:
                        lg = h[0, opos - 1].float() @ W[0].t()                     # orientation, same for every row
                        lo = float(lg.log_softmax(-1)[0 if o == "L" else 1])
                    hb = h[:, bp - 1].float()                                       # [N, n, d]
                    lp = (hb @ W[1].t()).log_softmax(-1)                            # [N, n, 2]
                    lq = lp.gather(2, Bc[:, :, None]).squeeze(2).sum(1) + lo
                    for b, v in zip(bl[s:s + chunk], lq.tolist()):
                        out[f"{o}:{b}"] = round(v, 5)
        return out


def score_all_cached(P, law, chunk=256):
    """score_all with the prompt computed once per law (16:30): the prompt is the same for every mask and for both
    orientations, so its keys and values (qwen5 caches) are computed once and copied over the batch of mask suffixes.
    The same quantity as Proposer.score_all; about 2.7 times fewer tokens."""
    torch = P.torch
    R, m = P.R, P.m
    p, lines = R.law(law)
    n = n_bits(law)
    bl = list(bit_strings(n))
    Bm = torch.tensor([[int(c) for c in b] for b in bl], dtype=torch.long, device="cuda")
    W = m.lm[P.cand.view(-1)].float().view(2, 2, -1)
    Lp = len(p)
    nkv, hd = m.cfg["num_key_value_heads"], m.cfg["head_dim"]
    out = {}
    with torch.no_grad():
        ids_p = torch.tensor([p], dtype=torch.long, device="cuda")
        pos_p = torch.arange(Lp, device="cuda")[None]
        causal_p = torch.ones(Lp, Lp, dtype=torch.bool, device="cuda").tril()[None, None]
        cp = [(torch.empty(1, nkv, Lp, hd, dtype=m.dt, device="cuda"),
               torch.empty(1, nkv, Lp, hd, dtype=m.dt, device="cuda")) for _ in m.layers]
        hp = m.hidden(ids_p, pos_p, causal_p, caches=cp, cache_pos=0)
        lo2 = (hp[0, Lp - 1].float() @ W[0].t()).log_softmax(-1)              # orientation: [L, D]
        for oi, o in enumerate("LD"):
            suf, bpos = [R.TO[o], R.NL], []
            for i in range(n):
                suf += lines[o][i] + [R.SP]
                bpos.append(len(suf))                                       # suffix index of bit i
                suf += [R.TB["0"], R.NL]
            Ts = len(suf)
            base = torch.tensor(suf, dtype=torch.long, device="cuda")
            bp = torch.tensor(bpos, dtype=torch.long, device="cuda")
            mask = torch.ones(Ts, Lp + Ts, dtype=torch.bool, device="cuda")
            mask[:, Lp:] = torch.ones(Ts, Ts, dtype=torch.bool, device="cuda").tril()
            mask = mask[None, None]
            lo = float(lo2[oi])
            for s in range(0, len(bl), chunk):
                Bc = Bm[s:s + chunk]
                N = Bc.shape[0]
                ids = base[None].repeat(N, 1)
                ids[:, bp] = torch.where(Bc == 1, R.TB["1"], R.TB["0"])
                pos = torch.arange(Lp, Lp + Ts, device="cuda")[None].expand(N, Ts)
                caches = []
                for (Kp, Vp) in cp:
                    Kc = torch.empty(N, nkv, Lp + Ts, hd, dtype=m.dt, device="cuda")
                    Vc = torch.empty_like(Kc)
                    Kc[:, :, :Lp] = Kp
                    Vc[:, :, :Lp] = Vp
                    caches.append((Kc, Vc))
                h = m.hidden(ids, pos, mask, caches=caches, cache_pos=Lp)
                hb = h[:, bp - 1].float()                                   # [N, n, d]
                lp = (hb @ W[1].t()).log_softmax(-1)
                lq = lp.gather(2, Bc[:, :, None]).squeeze(2).sum(1) + lo
                for b, v in zip(bl[s:s + chunk], lq.tolist()):
                    out[f"{o}:{b}"] = round(v, 5)
                del caches, h
    return out


def choose_scorer(P) -> str:
    """16:30: the prompt-cached scorer if it passes the self-test against the reference scorer, else the template
    scorer of 14:02 if that passes, else the reference scorer.  Sets P.score_all; returns the scorer's name."""
    cached = lambda law, chunk=256: score_all_cached(P, law, chunk)
    for name, fn in (("cached", cached), ("template", P.score_all)):
        if self_test(P, fn, name):
            P.score_all = fn
            log(f"scorer: {name}")
            return name
    P.score_all = P.score_all_slow
    log("self-test failed for both fast scorers: using the reference scorer")
    return "reference"


def self_test(P, fn=None, name="template"):
    """The fast scorer must agree with the reference scorer (and q must sum to 1 over the mask space)."""
    law = parse_law("x = (y*(z*(y*z)))*(((z*x)*x)*y)")      # a non-target phase-5 dev-pool law (dev_o7)
    t0 = time.time()
    fast = (fn or P.score_all)(law)
    t1 = time.time()
    slow = P.score_all_slow(law)
    log(f"self-test {name}: {t1 - t0:.2f} s (reference {time.time() - t1:.2f} s)")
    tot = sum(math.exp(v) for v in fast.values())
    # 14:08: bf16 is not batch-invariant (padded mixed-orientation batch vs one template batch); differences show in
    # the far tail.  The test compares the masks that matter (slow log q > -10) and the top-16 order.
    rel = [m for m in slow if slow[m] > -10]
    d_rel = max(abs(fast[m] - slow[m]) for m in rel)
    d_all = max(abs(fast[m] - slow[m]) for m in slow)
    top_s = sorted(slow, key=lambda m: -slow[m])[:16]
    top_f = sorted(fast, key=lambda m: -fast[m])[:16]
    agree = sum(1 for a, b in zip(top_s, top_f) if a == b)
    log(f"self-test: max |fast - slow| on {len(rel)} masks with log q > -10: {d_rel:.4f} (all masks {d_all:.4f}); "
        f"top-16 positions agreeing {agree}/16; sum q = {tot:.5f}")
    # 16:14: the test guards against implementation errors (a shifted position gives errors of several nats on every
    # mask).  bf16 rounding differs between batch shapes; near-ties of an untrained model reorder the top 16 without
    # any error, so the order agreement is reported, not required.
    return d_rel < 0.3 and abs(tot - 1) < 0.01


def acquire_gpu(max_wait_s=3600):
    """Create runs8/swarm/GPU.lock exclusively (role id inside); wait while another role holds it."""
    t0 = time.time()
    while True:
        try:
            fd = os.open(str(GPU_LOCK), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, f"{ROLE} pid {os.getpid()} since {K.now()}\n".encode())
            os.close(fd)
            return True
        except FileExistsError:
            if time.time() - t0 > max_wait_s:
                return False
            time.sleep(20)


def release_gpu():
    try:
        if GPU_LOCK.exists() and GPU_LOCK.read_text().startswith(ROLE + " "):
            GPU_LOCK.unlink()
    except OSError:
        pass


def train_items(obj, with_x, cap=48, seed=0, with_dev=True):
    """Training items (certified only): non-held-out pool laws with a certified mask (set = their valid set) and,
    with with_x, the system's own certified target programs (non-held-out hdata rows; set = the one known mask)."""
    rng = random.Random(seed)
    tr, _ = dev_split()
    items = []
    for r in tr:
        if not r["accepted"] or not with_dev:
            continue
        V = list(r["accepted"])
        if len(V) > cap:
            V = sorted(rng.sample(V, cap))
        items.append({"id": r["id"], "law": parse_law(r["law"]), "V": V, "r": representative(r), "src": "dev"})
    if with_x:
        ak = austin_keys()
        for r in hdata_rows(False):
            if r["key"] in ak:                    # never true (H = ALPS NO_FINITE_MODEL, O = ALPS OPEN); a guard
                continue
            items.append({"id": r["key"], "law": parse_law(r["law"]), "V": [r["mask"]], "r": r["mask"], "src": "X"})
    return items


def run_train(P, items, obj, epochs, batch, lr, seed, deadline, max_seqs=64, ckpt=True):
    """Train the LoRA of proposer P with objective obj in {set, single, uniform}."""
    torch = P.torch
    params = [p for p in P.m.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0)
    rng = random.Random(seed)
    torch.manual_seed(seed)
    steps = max(1, math.ceil(epochs * len(items) / batch))
    P.m.train()
    hist, t0, ntok = [], time.time(), 0
    order = []
    for step in range(steps):
        if time.time() > deadline:
            log(f"train: deadline reached at step {step}/{steps}")
            break
        lr_t = lr * min(1.0, (step + 1) / 10) * 0.5 * (1 + math.cos(math.pi * step / steps))
        for g in opt.param_groups:
            g["lr"] = lr_t
        if len(order) < batch:
            order = list(range(len(items)))
            rng.shuffle(order)
        idx, order = order[:batch], order[batch:]
        groups, cur, cn = [], [], 0
        for i in idx:
            k = 1 if obj == "single" else len(items[i]["V"])
            if cur and cn + k > max_seqs:
                groups.append(cur)
                cur, cn = [], 0
            cur.append(i)
            cn += k
        if cur:
            groups.append(cur)
        lv = 0.0
        for g in groups:
            seqs, owner = [], []
            for j, i in enumerate(g):
                it = items[i]
                for m in ([it["r"]] if obj == "single" else it["V"]):
                    seqs.append(P.R.seq(it["law"], m))
                    owner.append(j)
            ntok += sum(len(s[0]) for s in seqs)
            lq = P.seq_logq(seqs, ckpt=ckpt)
            own = torch.tensor(owner, device="cuda")
            loss = 0.0
            for j in range(len(g)):
                v = lq[own == j]
                loss = loss + (-torch.logsumexp(v, 0) if obj == "set" else -v.mean())
            loss = loss / len(idx)
            loss.backward()
            lv += float(loss.detach())
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(lv)
        if (step + 1) % 25 == 0 or step == steps - 1:
            log(f"  step {step + 1}/{steps} loss(last 25) {sum(hist[-25:]) / len(hist[-25:]):.4f} {time.time() - t0:.0f} s")
    P.m.eval()
    return {"steps_planned": steps, "steps_done": len(hist), "loss_first10": round(sum(hist[:10]) / max(1, len(hist[:10])), 4),
            "loss_last10": round(sum(hist[-10:]) / max(1, len(hist[-10:])), 4), "train_secs": round(time.time() - t0, 1),
            "train_tokens": ntok}


def save_adapter(P, out_dir, r):
    torch = P.torch
    out_dir.mkdir(parents=True, exist_ok=True)
    st = P.m.lora_state()
    st["__meta__"] = {"r": r, "alpha": 2 * r, "model": P.name}
    torch.save(st, out_dir / "lora.pt")
    return K.sha_file(out_dir / "lora.pt")


def score_sets(P, tag, prov, deadline, which=("A", "B")):
    """Score every mask of every evaluation law (A: held-out pool laws with a certified mask; B: held-out target rows)
    and store runs8/swarm/E1/scores/<tag>.json (provenance first, rule A5)."""
    prov["scorer"] = choose_scorer(P)
    _, ev = dev_split()
    todo = []
    if "A" in which:
        todo += [(r["id"], parse_law(r["law"])) for r in ev if r["accepted"]]
    if "B" in which:
        todo += [(r["key"], parse_law(r["law"])) for r in hdata_rows(True)]
    out = {"prov": prov, "scores": {}}
    of = OUT / "scores" / f"{tag}.json"
    if of.exists():                     # resumable: keep the laws already scored by the same adapter
        old = jload(of)
        if old["prov"].get("adapter_sha256") == prov.get("adapter_sha256"):
            out["scores"] = old["scores"]
            todo = [(k, law) for k, law in todo if k not in out["scores"]]
    log(f"score {tag}: {len(todo)} laws to score ({len(out['scores'])} kept)")
    t0 = time.time()
    for i, (k, law) in enumerate(todo):
        if time.time() > deadline:
            log(f"score: deadline reached after {i} laws")
            out["prov"]["incomplete"] = True
            break
        out["scores"][k] = P.score_all(law)
    out["prov"]["score_secs"] = round(time.time() - t0, 1)
    out["prov"]["scored"] = len(out["scores"])
    jdump(out, OUT / "scores" / f"{tag}.json")
    log(f"scored {len(out['scores'])} laws in {time.time() - t0:.0f} s -> scores/{tag}.json")


def lab_settled_keys() -> set:
    """Classes that already have a checker-accepted program on record in the lab: B4's ledger of 14:09
    (runs8/swarm/B4/ledger.jsonl, 1,055 classes with nontrivial-model evidence; class keys recomputed here)."""
    p = LAB / "runs8/swarm/B4/ledger.jsonl"
    return {str(class_key(parse_law(r["law"]))) for r in jsonl(p)} if p.exists() else set()


def open_targets(max_n=7, skip_lab=False):
    """Frozen-list hard-tier entries the symbolic sweep left without a mask program, with the masks the sweep checked
    (default-order prefix, all rejected).  Order: by n, then id.  skip_lab: also drop classes in B4's ledger."""
    ol = K.open_list()
    swept = {r["id"]: r for r in jsonl(LAB / "runs8/sweep/clause.jsonl")}
    settled = {r["key"] for r in jload(OUT / "hdata.json")["rows"]}
    if skip_lab:
        settled |= lab_settled_keys()
    out = []
    for e in ol["entries"]:
        if not e["id"].startswith("H"):
            continue
        s = swept.get(e["id"])
        if s is None or s.get("accepted"):
            continue
        law = parse_law(e["law"])
        k = str(class_key(law))
        if k in settled or not D.x_ok(law) or n_bits(law) > max_n:
            continue
        c = s.get("calls", 0)
        out.append({"id": e["id"], "law": e["law"], "key": k, "n": n_bits(law), "swept_calls": max(0, c),
                    "sweep_timeout": bool(s.get("timeout")), "held_out": held_out(e["law"])})
    seen, uniq = set(), []
    for r in sorted(out, key=lambda r: (r["n"], r["id"])):
        if r["key"] not in seen:
            seen.add(r["key"])
            uniq.append(r)
    return uniq


def score_targets(P, tag, prov, deadline, max_n=6, keep=32):
    """Proposals for the open hard-tier targets: the top `keep` masks by log q (exhaustive scoring) with the mass they
    hold.  Written to runs8/swarm/E1/proposals/<tag>.json BEFORE any check (rule A5); resumable across sessions.
    16:10 amendment (E1.md 5b): classes already settled in the lab (B4's ledger) are skipped."""
    of = OUT / "proposals" / f"{tag}.json"
    out = jload(of) if of.exists() else {"prov": prov, "props": {}}
    out["prov"]["scorer"] = choose_scorer(P)
    todo = [r for r in open_targets(max_n, skip_lab=True) if r["key"] not in out["props"]]
    log(f"targets {tag}: {len(todo)} laws to score ({len(out['props'])} kept)")
    t0 = time.time()
    for i, r in enumerate(todo):
        if time.time() > deadline:
            log(f"targets: deadline after {i} laws")
            break
        sc = P.score_all(parse_law(r["law"]))
        top = sorted(sc.items(), key=lambda kv: -kv[1])[:keep]
        out["props"][r["key"]] = {"id": r["id"], "law": r["law"], "top": top,
                                  "mass": round(sum(math.exp(v) for _, v in top), 5)}
        if (i + 1) % 200 == 0:
            jdump(out, of)
    out["prov"]["n_scored"] = len(out["props"])
    jdump(out, of)
    log(f"targets: {len(out['props'])} laws with proposals ({time.time() - t0:.0f} s) -> proposals/{tag}.json")


def select_arm(cands):
    """E1.md 5b: of the candidate score tags, the one with the lower PESSIMISTIC mean log2 R on eval B (held-out target
    rows; unknown masks ranked above the known one count as misses), on the rows every candidate covers.  Uses only
    held-out labelled data (stored score files, hdata, my stored target checks).  Written to selection.json."""
    extra = target_labels()
    scs = {t: jload(OUT / "scores" / f"{t}.json")["scores"] for t in cands}
    rows = [r for r in hdata_rows(True) if all(r["key"] in s for s in scs.values())]
    res = {"time": K.now(), "rule": "lower pessimistic mean log2 R on eval B", "rows": len(rows), "arms": {}}
    for t, s in scs.items():
        v = [math.log2(eval_B_order(r, order_by_score(parse_law(r["law"]), s[r["key"]]), extra)[0]) for r in rows]
        res["arms"][t] = round(sum(v) / len(v), 4)
        log(f"select: {t}: eval B rows {len(rows)}, pessimistic mean log2 R {res['arms'][t]}")
    res["selected"] = min(cands, key=lambda t: (res["arms"][t], cands.index(t)))
    jdump(res, OUT / "selection.json")
    log(f"discovery arm selected: {res['selected']}")
    return res["selected"]


def cmd_gpu(a):
    """One GPU session (<= 19 min under runs8/swarm/GPU.lock): optional BASE scoring, then for each objective:
    train a fresh LoRA, save it, score the evaluation sets.  Settings are fixed by the command line."""
    import torch
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--objs", default="set,single,uniform")
    ap.add_argument("--x", type=int, default=0, help="1: add the system's own certified target programs (A3)")
    ap.add_argument("--dev", type=int, default=1, help="0: no pool laws (target rows only, with --x 1)")
    ap.add_argument("--base", type=int, default=0, help="1: also score the untrained model")
    ap.add_argument("--r", type=int, default=16)
    ap.add_argument("--epochs", type=float, default=4)
    ap.add_argument("--batch", type=int, default=8)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--minutes", type=float, default=19)
    ap.add_argument("--which", default="A,B")
    ap.add_argument("--rescore", default="", help="score tags to recompute from their saved adapters (e.g. when eval A grew)")
    ap.add_argument("--ckpt", type=int, default=1, help="gradient checkpointing (0 for small models: fewer kernel launches)")
    ap.add_argument("--max-seqs", type=int, default=64)
    ap.add_argument("--train-frac", type=float, default=0.55, help="share of the remaining lock time for training")
    ap.add_argument("--targets", default="", help="score tags (comma) whose models propose masks for the open targets; "
                    "a first item 'SELECT:A|B' picks the arm with the lower pessimistic mean log2 R on eval B")
    ap.add_argument("--max-n", type=int, default=6)
    ap.add_argument("--keep", type=int, default=256, help="masks stored per target (256 = all for n <= 7)")
    ap.add_argument("--suffix", default="", help="tag suffix, e.g. -clean")
    b = ap.parse_args(a.rest)
    if not power_ok():
        log("on battery: not starting")
        return 2
    K.high_priority()          # our own process only: the thread feeding the GPU must not starve (p8.common note)
    log("waiting for the GPU lock")
    if not acquire_gpu():
        log("could not get the GPU lock")
        return 4
    t_lock = time.time()
    deadline = t_lock + 60 * b.minutes
    try:
        log("GPU lock held; preflight")
        from tools import gpu_preflight
        rc = gpu_preflight.main(["--seconds", "20"])
        torch.cuda.empty_cache()
        if rc != 0:
            log("GPU preflight failed: not starting GPU work")
            return 5
        which = tuple(b.which.split(","))
        session = {"started": K.now(), "args": vars(b), "runs": []}
        if b.base:
            P = Proposer(b.model, r=0)
            tag = f"BASE-{b.model}"
            score_sets(P, tag, {"tag": tag, "model": b.model, "adapter": None, "prompt_sha256": PROMPT_SHA,
                                "time": K.now()}, deadline, which)
            del P
            torch.cuda.empty_cache()
        objs = [o for o in b.objs.split(",") if o and o != "none"]
        for oi, obj in enumerate(objs):
            if time.time() > deadline - 120:
                break
            slice_end = time.time() + (deadline - time.time()) / (len(objs) - oi)
            items = train_items(obj, b.x, seed=b.seed, with_dev=bool(b.dev))
            tag = f"{obj.upper()}{'' if b.dev else '-XONLY'}{'+X' if b.x and b.dev else ''}-{b.model}-s{b.seed}{b.suffix}"
            log(f"{tag}: {len(items)} training items "
                f"({sum(1 for i in items if i['src'] == 'dev')} dev laws, {sum(1 for i in items if i['src'] == 'X')} target rows)")
            torch.manual_seed(b.seed)
            P = Proposer(b.model, r=b.r)
            # leave time for scoring: train until 55 % of the remaining budget at most
            tdl = time.time() + b.train_frac * (slice_end - time.time())
            info = run_train(P, items, obj, b.epochs, b.batch, b.lr, b.seed, tdl, max_seqs=b.max_seqs, ckpt=bool(b.ckpt))
            import gc
            gc.collect()
            torch.cuda.empty_cache()           # 16:10: session 3 scored 18 s/law after SET/UNIFORM training (memory)
            sha = save_adapter(P, OUT / "adapters" / tag, b.r)
            ds = hashlib.sha256(json.dumps([(i["id"], i["V"], i["r"]) for i in items]).encode()).hexdigest()
            prov = {"tag": tag, "model": b.model, "adapter": f"runs8/swarm/E1/adapters/{tag}/lora.pt", "adapter_sha256": sha,
                    "objective": obj, "with_target_rows": bool(b.x), "train_items": len(items), "train_data_sha256": ds,
                    "settings": {"r": b.r, "alpha": 2 * b.r, "epochs": b.epochs, "batch": b.batch, "lr": b.lr, "seed": b.seed},
                    "prompt_sha256": PROMPT_SHA, "train": info, "time": K.now(),
                    "peak_gb": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}
            log(json.dumps({k: v for k, v in prov.items() if k != "settings"}))
            score_sets(P, tag, prov, max(slice_end, time.time() + 60) if oi < len(objs) - 1 else deadline, which)
            session["runs"].append(prov)
            del P
            torch.cuda.empty_cache()
        for spec in [t for t in b.rescore.split(",") if t]:
            if time.time() > deadline - 60:
                break
            tag, _, wh = spec.partition(":")                  # 'TAG' or 'TAG:A' or 'TAG:AB'
            rwhich = tuple(wh) if wh else which
            old = jload(OUT / "scores" / f"{tag}.json")["prov"]
            if old.get("adapter"):
                P = Proposer(old["model"], r=0, adapter=str(LAB / Path(old["adapter"]).parent))
            else:
                P = Proposer(old["model"], r=0)
            old.pop("scored", None)
            old.pop("incomplete", None)
            old["rescored"] = K.now()
            score_sets(P, tag, old, deadline, rwhich)
            del P
            torch.cuda.empty_cache()
        ttags = [t for t in b.targets.split(",") if t]
        if ttags and ttags[0].startswith("SELECT:"):
            sel = select_arm(ttags[0][len("SELECT:"):].split("|"))
            session["selected"] = sel
            ttags = [sel] + ttags[1:]
        for ttag in ttags:
            if time.time() > deadline - 60:
                break
            old = jload(OUT / "scores" / f"{ttag}.json")["prov"]
            if old.get("adapter"):
                P = Proposer(old["model"], r=0, adapter=str(LAB / Path(old["adapter"]).parent))
            else:
                P = Proposer(old["model"], r=0)                       # the untrained model (control iii)
            tp = {k: old[k] for k in ("tag", "model", "adapter", "adapter_sha256", "objective", "prompt_sha256") if k in old}
            tp.update({"time": K.now(), "what": "ranked masks for open hard-tier targets (sweep left them open)",
                       "open_list_sha256": K.OPEN_LIST_SHA, "keep": b.keep})
            score_targets(P, ttag, tp, deadline, max_n=b.max_n, keep=b.keep)
            del P
            torch.cuda.empty_cache()
        session["finished"] = K.now()
        session["lock_minutes"] = round((time.time() - t_lock) / 60, 2)
        with (OUT / "gpu_sessions.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(session) + "\n")
    finally:
        release_gpu()
        log(f"GPU lock released after {(time.time() - t_lock) / 60:.1f} min")
    return 0


# ------------------------------------------------------------------ data for the box (Qwen3.5-27B, mask mode; runner by role D2)
BOX_FORMAT = """Mask-mode rows (role E1 -> role D2).  One JSON object per line.
  id        law id (pool id, or target class key)
  law       the law text (canonical, as parsed by terms5.parse_law)
  prompt    the prompt text, ending with 'Answer:'
  lines     {"L": [...], "D": [...]}: the forced node lines of each orientation, post-order, root excluded
  set       certified-valid masks ('<o>:<bits>'), training rows only (for target rows of the system: the one known mask)
  rep       the SINGLE representative (first certified mask in the default order)
  src       'dev' (non-target pool law) or 'X' (the system's own certified target program; rule A3)
  rejected  (target rows) masks known checker-rejected (default-order prefix the sweep checked); never propose these
Text of mask m = o:b1..bn:   prompt + ' ' + o + '\\n' + sum_i ( lines[o][i] + ' ' + b_i + '\\n' )
Scored tokens: the orientation token (' L' vs ' D') and each bit token ('0' vs '1'); each is renormalised over its two
alternatives, every other token is forced.  log q(m) = log p(o) + sum_i log p(b_i | prefix).  sum over all masks = 1.
SET loss of a row:  -logsumexp_{m in set} log q(m)   (mean over the rows of a batch).
Proposal: masks in decreasing log q (exhaustive for 2^(n+1) <= 256 masks, else beam search over the decisions,
width >= 16, with a KV cache); check in that order, skipping 'rejected'."""


def box_row(law, rid, **kw):
    p = PROMPT.format(L=show_law(law), D=show_law(dual(law)))
    row = {"id": rid, "law": show_law(law), "prompt": p, "lines": {o: ssa_lines(orient(law, o)) for o in "LD"}}
    row.update(kw)
    return row


def box_text(row, m):
    o, bits = m.split(":")
    return row["prompt"] + " " + o + "\n" + "".join(f"{s} {b}\n" for s, b in zip(row["lines"][o], bits))


def cmd_boxdata(a):
    """runs8/swarm/E1/box/: mask_train.jsonl (dev + X, certified only), mask_eval.jsonl (held-out, with labels),
    mask_targets.jsonl (frozen-list hard-tier entries the sweep left open, with their known-rejected masks), and
    settings.json (the 27B run's fixed settings)."""
    bx = OUT / "box"
    bx.mkdir(parents=True, exist_ok=True)
    tr, ev = dev_split()
    n_tr = n_ev = n_tg = 0
    with (bx / "mask_train.jsonl").open("w", encoding="utf-8") as fh:
        for it in train_items("set", True):
            fh.write(json.dumps(box_row(it["law"], it["id"], set=it["V"], rep=it["r"], src=it["src"])) + "\n")
            n_tr += 1
    with (bx / "mask_eval.jsonl").open("w", encoding="utf-8") as fh:
        for r in ev:
            if r["accepted"]:
                fh.write(json.dumps(box_row(parse_law(r["law"]), r["id"], set=r["accepted"], src="dev",
                                            checks={m: v for m, v in r["checks"].items()})) + "\n")
                n_ev += 1
        for r in hdata_rows(True):
            law = parse_law(r["law"])
            rej = all_masks(law)[:r["rejected_prefix"]] if "rejected_prefix" in r else []
            fh.write(json.dumps(box_row(law, r["key"], set=[r["mask"]], src="X", rejected=rej)) + "\n")
            n_ev += 1
    # 16:12: one row per duality class, classes settled in the lab (hdata, B4's ledger) left out (= open_targets)
    with (bx / "mask_targets.jsonl").open("w", encoding="utf-8") as fh:
        for t in open_targets(99, skip_lab=True):
            law = parse_law(t["law"])
            c = t["swept_calls"]
            rej = all_masks(law)[:c] if c and c > 0 else []
            fh.write(json.dumps(box_row(law, t["id"], key=t["key"], n=t["n"], held_out=t["held_out"],
                                        rejected=rej)) + "\n")
            n_tg += 1
    settings = {"written": K.now(), "role": ROLE, "model": "Qwen3.5-27B", "mode": "mask", "objective": "set",
                "lora": {"r": 32, "alpha": 64, "dropout": 0.05, "targets": "q,k,v,o,gate,up,down"},
                "optim": {"lr": 1e-4, "warmup_steps": 5, "schedule": "cosine", "batch_rows": 8, "max_seqs_per_micro": 32,
                          "grad_clip": 1.0, "train_time_box_s": 600},
                "propose": {"mode": "beam over decisions (orientation, then bits), KV cache", "width": 16, "top_k_check": 4},
                "check": {"checker": "protected.phase6.clause6.check_law", "max_branches": 20000, "depth": 2,
                          "cpu_limit_s": 4, "wall_limit_s": 30},
                "eval": "hit@1/4/16 and rank of the first certified mask on mask_eval.jsonl (labels inside); "
                        "src 'X' rows: unknown masks above the known one count as misses (pessimistic)",
                "prompt_sha256": PROMPT_SHA, "format": BOX_FORMAT,
                "files": {f: K.sha_file(bx / f) for f in ("mask_train.jsonl", "mask_eval.jsonl", "mask_targets.jsonl")}}
    jdump(settings, bx / "settings.json")
    log(f"box data: train {n_tr}, eval {n_ev}, targets {n_tg} rows -> {bx}")
    return 0


def cmd_ctrlscores(a):
    """Freeze the learned non-LLM controls trained on the same kind of data as the +X LoRA arms (pool laws with
    certified sets + the system's own certified target rows) and store their log q for evaluation sets A and B in
    runs8/swarm/E1/scores_ctrl/<name>.json (so their unknown top proposals on B can be checked like the LoRA's)."""
    tr, ev = dev_split()
    trV = [r for r in tr if r["accepted"]]
    hd_tr, hd_ev = hdata_rows(False), hdata_rows(True)
    rows = [(parse_law(r["law"]), r["accepted"]) for r in trV]
    rep = {i: representative(r) for i, r in enumerate(trV)}
    xrows = [(parse_law(r["law"]), [r["mask"]]) for r in hd_tr]
    xrep = {i: r["mask"] for i, r in enumerate(hd_tr)}
    # 16:10: dev_split is clean (no ALPS AUSTIN_PROVEN class); the control with dev laws gets the suffix -clean.
    # LOGREG-SINGLE-XONLY has no dev laws, so the file of 14:37 is already clean and is kept.
    specs = [("LOGREG-SET+X-clean", "set", rows + xrows, {**rep, **{len(rows) + i: m for i, m in xrep.items()}})]
    for name, obj, rr, rp in specs:
        t0 = time.time()
        mdl = LogReg(obj, epochs=a.lr_epochs).fit(rr, rp)
        sc = {}
        for r in ev:
            if r["accepted"]:
                sc[r["id"]] = {m: round(v, 5) for m, v in mdl.logq_all(parse_law(r["law"])).items()}
        for r in hd_ev:
            sc[r["key"]] = {m: round(v, 5) for m, v in mdl.logq_all(parse_law(r["law"])).items()}
        prov = {"tag": name, "objective": obj, "train_rows": len(rr), "dev_laws": len(rows) if "XONLY" not in name else 0,
                "target_rows": len(xrows), "epochs": a.lr_epochs, "weights": {"w": mdl.w.detach().tolist(), "wo": mdl.wo.detach().tolist()},
                "final_loss": round(mdl.final_loss, 4), "time": K.now()}
        jdump({"prov": prov, "scores": sc}, OUT / "scores_ctrl" / f"{name}.json")
        log(f"{name}: {len(rr)} training rows, {len(sc)} laws scored ({time.time() - t0:.0f} s) -> scores_ctrl/{name}.json")
    return 0


# ------------------------------------------------------------------ capped checks on targets (25 CPU-minute ledger)
TARGET_CAP_S = 25 * 60


def target_ledger():
    p = OUT / "target_cpu.json"
    return jload(p) if p.exists() else {"cap_cpu_s": TARGET_CAP_S, "used_cpu_s": 0.0, "runs": []}


def cmd_checkB(a):
    """Resolve unknown masks among the top-k proposals of score file TAG on the held-out target rows (eval B):
    exact checker, 4 CPU-s per mask, charged to the 25 CPU-minute target ledger; resumable; provenance = the stored
    score file (model, adapter sha256, prompt hash) written before any check."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--dir", default="scores", help="scores (LLM arms) or scores_ctrl (frozen controls)")
    ap.add_argument("--k", type=int, default=4)
    ap.add_argument("--max-cpu", type=float, default=300, help="CPU seconds this run may charge")
    b = ap.parse_args(a.rest)
    if not power_ok():
        log("on battery: not starting")
        return 2
    sc = jload(OUT / b.dir / f"{b.tag}.json")
    led = target_ledger()
    extra = target_labels()
    spent = 0.0
    n = 0
    for r in hdata_rows(True):
        if r["key"] not in sc["scores"]:
            continue
        law = parse_law(r["law"])
        order = order_by_score(law, sc["scores"][r["key"]])
        _, _, unk = eval_B_order(r, order, extra)
        if led["used_cpu_s"] + spent >= led["cap_cpu_s"] or spent >= b.max_cpu:
            log("CPU cap of this run reached (resumable)")
            break
        for m in [u for u in unk if order.index(u) < b.k]:
            if led["used_cpu_s"] + spent >= led["cap_cpu_s"] or spent >= b.max_cpu:
                break
            v, s, why = check_mask(law, m, 20000, a.timeout)
            spent += s
            n += 1
            rec = {"key": r["key"], "id": r["id"], "law": r["law"], "mask": m, "verdict": v, "secs": s, "why": why,
                   "by": f"{b.dir}:{b.tag}", "rank": order.index(m) + 1, "phase": "evalB", "time": K.now()}
            with (OUT / "target_checks.jsonl").open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec) + "\n")
            extra.setdefault(r["key"], {})[m] = v
            if v == 1:
                log(f"  accepted: {r['id']} {m} (rank {rec['rank']})")
    led["used_cpu_s"] = round(led["used_cpu_s"] + spent, 3)
    led["runs"].append({"cmd": "checkB", "tag": b.tag, "k": b.k, "checks": n, "cpu_s": round(spent, 3), "time": K.now()})
    jdump(led, OUT / "target_cpu.json")
    log(f"checkB: {n} checks, {spent:.1f} CPU-s charged; ledger {led['used_cpu_s']:.1f} / {led['cap_cpu_s']} s")
    return 0


def checked_targets():
    out = {}
    for r in jsonl(OUT / "target_checks.jsonl"):
        out.setdefault(r["key"], {})[r["mask"]] = r["verdict"]
    return out


def cmd_checkT(a):
    """Discovery channel: check the LoRA's top-k masks on open hard-tier targets (proposals/<tag>.json, written before
    any check), most confident first, skipping masks the sweep already rejected; exact checker, CPU limit --timeout;
    charged to the 25 CPU-minute target ledger; resumable."""
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--max-cpu", type=float, default=300)
    ap.add_argument("--max-laws", type=int, default=100000)
    b = ap.parse_args(a.rest)
    if not power_ok():
        log("on battery: not starting")
        return 2
    pr = jload(OUT / "proposals" / f"{b.tag}.json")
    tg = {r["key"]: r for r in open_targets(9)}
    done = checked_targets()
    led = target_ledger()
    rows = [(k, v) for k, v in pr["props"].items() if k in tg]
    rows.sort(key=lambda kv: -kv[1]["top"][0][1])                    # most confident first
    spent, n, hits, nl = 0.0, 0, [], 0
    for key, p in rows:
        if nl >= b.max_laws:
            break
        law = parse_law(p["law"])
        rej = set(all_masks(law)[:tg[key]["swept_calls"]])
        cand = [m for m, _ in p["top"] if m not in rej][:b.k]
        todo = [m for m in cand if m not in done.get(key, {})]
        if not todo:
            continue
        nl += 1
        for m in todo:
            if led["used_cpu_s"] + spent >= led["cap_cpu_s"] or spent >= b.max_cpu:
                break
            v, s, why = check_mask(law, m, 20000, a.timeout)
            spent += s
            n += 1
            rank = [x for x, _ in p["top"]].index(m) + 1
            rec = {"key": key, "id": p["id"], "law": p["law"], "mask": m, "verdict": v, "secs": s, "why": why,
                   "by": f"LLM:{b.tag}", "rank": rank, "phase": "discovery", "time": K.now()}
            if v == 1:
                o, bits = m.split(":")
                L = orient(law, o)
                rec["program"] = D.show_program(mask_program(L, bits), D.nvars(L))
                rec["orientation"] = o
                c0 = time.thread_time()
                rec["concrete"] = list(C.semantic_test(L, mask_program(L, bits), trials=200)[:2])
                spent += time.thread_time() - c0                     # the evidence run is charged too
                hits.append(rec)
                log(f"  ACCEPTED {p['id']} {m} rank {rank}: {rec['program']}  concrete {rec['concrete']}")
            with (OUT / "target_checks.jsonl").open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(rec) + "\n")
            done.setdefault(key, {})[m] = v
        if led["used_cpu_s"] + spent >= led["cap_cpu_s"] or spent >= b.max_cpu:
            log("CPU limit of this run reached (resumable)")
            break
    led["used_cpu_s"] = round(led["used_cpu_s"] + spent, 3)
    led["runs"].append({"cmd": "checkT", "tag": b.tag, "k": b.k, "laws": nl, "checks": n, "accepted": len(hits),
                        "cpu_s": round(spent, 3), "time": K.now()})
    jdump(led, OUT / "target_cpu.json")
    log(f"checkT: {nl} laws, {n} checks, {len(hits)} accepted, {spent:.1f} CPU-s; ledger {led['used_cpu_s']:.1f} / {led['cap_cpu_s']} s")
    return 0


# ------------------------------------------------------------------ discovery run with its controls (E1.md 5b, amended 16:10)
def ledger_from_checks() -> float:
    """CPU seconds of every stored target check (secs, plus sem_secs of a semantic test), from target_checks.jsonl.
    At 16:04 this equalled the ledger file (119.388 vs 119.389 s)."""
    return round(sum(r.get("secs", 0.0) + r.get("sem_secs", 0.0) for r in jsonl(OUT / "target_checks.jsonl")), 3)


def cmd_discover(a):
    """Discovery on open hard-tier targets (E1.md 5b; amended 16:10, before any target proposal existed).
    Targets most confident first.  For each: the selected LoRA's top-ranked mask that the sweep did not reject is
    checked (exact checker, branch limit 20,000, --timeout CPU-s).  For an accepted mask: a 200-trial semantic test,
    then the four controls at the LoRA's number of checks (1), DEFAULT at 10 times: (i) DEFAULT continued from the
    sweep's prefix, (ii) RETRIEVAL-1+X, (iii) the untrained Qwen3-0.6B, (iv) the frozen LOGREG-SET+X-clean.  Every
    control skips the masks the sweep rejected.  Credit 'LoRA-made' only if all four find nothing; else 'shared'.
    A mask is checked once (verdicts shared across arms).  Charged to the 25 CPU-minute target ledger; resumable."""
    import torch
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--base", default="BASE-Qwen3-0.6B")
    ap.add_argument("--logreg", default="LOGREG-SET+X-clean")
    ap.add_argument("--max-lora-cpu", type=float, default=600)
    ap.add_argument("--ledger-stop", type=float, default=1450)
    ap.add_argument("--default-factor", type=int, default=10)
    b = ap.parse_args(a.rest)
    if not power_ok():
        log("on battery: not starting")
        return 2
    pr = jload(OUT / "proposals" / f"{b.tag}.json")
    pbf = OUT / "proposals" / f"{b.base}.json"
    pb = jload(pbf) if pbf.exists() else {"props": {}}             # missing BASE proposals -> credit undetermined
    tg = {r["key"]: r for r in open_targets(9)}
    tr, _ = dev_split()
    trV = [r for r in tr if r["accepted"]]
    hx = [{"law": r["law"], "accepted": [r["mask"]], "id": r["id"]} for r in hdata_rows(False)]
    rtx = Retrieval(trV + hx)
    lgp = jload(OUT / "scores_ctrl" / f"{b.logreg}.json")["prov"]
    lg = LogReg()
    lg.w, lg.wo = torch.tensor(lgp["weights"]["w"]), torch.tensor(lgp["weights"]["wo"])
    cache = checked_targets()
    hits_f = OUT / "discovery_hits.jsonl"
    # a hit whose credit is 'undetermined' (e.g. BASE proposals not yet scored) is re-processed on a later run: the
    # cached verdicts cost nothing, only the missing control is checked; the last record per key is the valid one
    last = {}
    for r in jsonl(hits_f):
        last[r["key"]] = r
    hit_done = {k for k, r in last.items() if r["credit"] != "undetermined"}
    led0 = target_ledger()["used_cpu_s"]
    st = {"lora_cpu": sum(r["secs"] for r in jsonl(OUT / "target_checks.jsonl") if r.get("phase") == "discovery"),
          "spent": 0.0, "checks": 0}
    st["ledger"] = max(led0, ledger_from_checks())
    log(f"discover {b.tag}: {len(pr['props'])} targets with proposals; ledger {st['ledger']:.1f} s; "
        f"LoRA discovery CPU so far {st['lora_cpu']:.1f} s")

    def verdict(key, p, law, m, phase, rank=None):
        if m in cache.get(key, {}):
            return cache[key][m]
        v, s, why = check_mask(law, m, 20000, a.timeout)
        rec = {"key": key, "id": p["id"], "law": p["law"], "mask": m, "verdict": v, "secs": s, "why": why,
               "by": f"LLM:{b.tag}" if phase == "discovery" else phase, "rank": rank, "phase": phase, "time": K.now()}
        if v == 1:
            o, bits = m.split(":")
            L = orient(law, o)
            rec["program"] = D.show_program(mask_program(L, bits), D.nvars(L))
            c0 = time.thread_time()
            try:
                rec["concrete"] = [str(x) for x in C.semantic_test(L, mask_program(L, bits), trials=200)[:2]]
            except Exception as e:                                    # noqa: BLE001
                rec["concrete"] = ["error", str(e)[:80]]
            rec["sem_secs"] = round(time.thread_time() - c0, 4)
        with (OUT / "target_checks.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec) + "\n")
        cache.setdefault(key, {})[m] = v
        cost = s + rec.get("sem_secs", 0.0)
        st["ledger"] += cost
        st["spent"] += cost
        st["checks"] += 1
        if phase == "discovery":
            st["lora_cpu"] += s
        return v

    rows = []
    for key, p in pr["props"].items():
        if key not in tg:
            continue
        law = parse_law(p["law"])
        rej = set(all_masks(law)[:tg[key]["swept_calls"]])
        cand = [(m, lq) for m, lq in p["top"] if m not in rej]
        if cand:
            rows.append((cand[0][1], key, p, law, rej, cand))
    rows.sort(key=lambda t: (-t[0], t[1]))                            # most confident first
    log(f"discover: {len(rows)} targets in the queue")
    n_t = n_acc = 0
    stop = ""
    for conf, key, p, law, rej, cand in rows:
        if st["lora_cpu"] >= b.max_lora_cpu:
            stop = "LoRA CPU budget reached"
            break
        if st["ledger"] >= b.ledger_stop:
            stop = "ledger stop reached"
            break
        if n_t % 50 == 49 and not power_ok():
            stop = "on battery"
            break
        m = cand[0][0]
        n_t += 1
        if verdict(key, p, law, m, "discovery", rank=1) != 1 or key in hit_done:
            continue
        n_acc += 1
        log(f"  ACCEPTED {p['id']} {m} (log q {conf:.3f})")
        sw = tg[key]["swept_calls"]
        lists = {"DEFAULT": [x for x in all_masks(law)[sw:] if x not in rej][:b.default_factor],
                 "RETRIEVAL-1+X": [x for x in rtx.order(law, 1) if x not in rej][:1],
                 "BASE": [x for x, _ in pb["props"].get(key, {"top": []})["top"] if x not in rej][:1],
                 "LOGREG-SET+X-clean": [x for x in order_by_score(law, lg.logq_all(law)) if x not in rej][:1]}
        ctrl, complete = {}, True
        for name, ms in lists.items():
            got, tried = False, []
            for x in ms:
                if st["ledger"] >= b.ledger_stop + 40:                # a hit's controls may use a small reserve
                    complete = False
                    break
                v = verdict(key, p, law, x, f"control:{name}")
                tried.append([x, v])
                if v == 1:
                    got = True
                    break
            ctrl[name] = {"budget": len(ms), "tried": tried, "found": got}
        credit = ("undetermined" if not complete or not lists["BASE"] else
                  "shared" if any(c["found"] for c in ctrl.values()) else "LoRA-made")
        o, bits = m.split(":")
        L = orient(law, o)
        hit = {"key": key, "id": p["id"], "law": p["law"], "mask": m, "logq": conf, "rank": 1,
               "rank_all": [x for x, _ in p["top"]].index(m) + 1,
               "program": D.show_program(mask_program(L, bits), D.nvars(L)), "orientation": o,
               "swept_calls": sw, "held_out": tg[key]["held_out"], "controls": ctrl, "credit": credit,
               "proposer": b.tag, "time": K.now()}
        with hits_f.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(hit) + "\n")
        hit_done.add(key)
        log(f"     credit {credit}: " + ", ".join(f"{k} {'found' if c['found'] else 'none'}" for k, c in ctrl.items()))
    led = target_ledger()
    led["used_cpu_s"] = round(max(led0 + st["spent"], ledger_from_checks()), 3)
    led["runs"].append({"cmd": "discover", "tag": b.tag, "targets_tried": n_t, "accepted": n_acc, "checks": st["checks"],
                        "cpu_s": round(st["spent"], 3), "lora_cpu_total_s": round(st["lora_cpu"], 3),
                        "stop": stop or "queue exhausted", "time": K.now()})
    jdump(led, OUT / "target_cpu.json")
    log(f"discover: {n_t} targets tried, {n_acc} accepted, {st['checks']} checks, {st['spent']:.1f} CPU-s; "
        f"LoRA CPU total {st['lora_cpu']:.1f} s; ledger {led['used_cpu_s']:.1f} / {led['cap_cpu_s']} s; "
        f"{stop or 'queue exhausted'}")
    return 0


def cmd_matched(a):
    """Matched top-1 comparison on open targets (E1.md 5c, step B, pre-registered 16:16): a seeded random sample of
    the targets the discovery run tried; for each, the first mask (skipping the sweep's rejected masks) of DEFAULT
    (continued from the sweep's prefix), RETRIEVAL-1+X, BASE and LOGREG-SET+X-clean is checked (one check each,
    verdicts shared with every earlier check).  The LoRA's verdict is its discovery verdict.  Ledger-charged."""
    import torch
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--base", default="BASE-Qwen3-0.6B")
    ap.add_argument("--logreg", default="LOGREG-SET+X-clean")
    ap.add_argument("--n", type=int, default=120)
    ap.add_argument("--seed", type=int, default=20261120)
    ap.add_argument("--ledger-stop", type=float, default=1490)
    b = ap.parse_args(a.rest)
    if not power_ok():
        log("on battery: not starting")
        return 2
    pb = jload(OUT / "proposals" / f"{b.base}.json")
    tg = {r["key"]: r for r in open_targets(9)}
    tr, _ = dev_split()
    trV = [r for r in tr if r["accepted"]]
    hx = [{"law": r["law"], "accepted": [r["mask"]], "id": r["id"]} for r in hdata_rows(False)]
    rtx = Retrieval(trV + hx)
    lgp = jload(OUT / "scores_ctrl" / f"{b.logreg}.json")["prov"]
    lg = LogReg()
    lg.w, lg.wo = torch.tensor(lgp["weights"]["w"]), torch.tensor(lgp["weights"]["wo"])
    disc = {}
    for r in jsonl(OUT / "target_checks.jsonl"):
        if r.get("phase") == "discovery" and r["key"] not in disc:
            disc[r["key"]] = r
    keys = sorted(k for k in disc if k in tg and k in pb["props"])
    sample = random.Random(b.seed).sample(keys, min(b.n, len(keys)))
    cache = checked_targets()
    led0 = target_ledger()["used_cpu_s"]
    st = {"ledger": max(led0, ledger_from_checks()), "spent": 0.0, "checks": 0}
    log(f"matched: {len(sample)} of {len(keys)} tried targets; ledger {st['ledger']:.1f} s")
    table = []
    for key in sample:
        if st["ledger"] >= b.ledger_stop:
            log("ledger stop reached")
            break
        t, d = tg[key], disc[key]
        law = parse_law(t["law"])
        rej = set(all_masks(law)[:t["swept_calls"]])
        firsts = {"DEFAULT": [x for x in all_masks(law)[t["swept_calls"]:] if x not in rej][:1],
                  "RETRIEVAL-1+X": [x for x in rtx.order(law, 1) if x not in rej][:1],
                  "BASE": [x for x, _ in pb["props"][key]["top"] if x not in rej][:1],
                  "LOGREG-SET+X-clean": [x for x in order_by_score(law, lg.logq_all(law)) if x not in rej][:1]}
        row = {"key": key, "id": t["id"], "LoRA": [d["mask"], d["verdict"]]}
        for name, ms in firsts.items():
            if not ms:
                row[name] = [None, None]
                continue
            m = ms[0]
            if m in cache.get(key, {}):
                v = cache[key][m]
            else:
                v, s, why = check_mask(law, m, 20000, a.timeout)
                rec = {"key": key, "id": t["id"], "law": t["law"], "mask": m, "verdict": v, "secs": s, "why": why,
                       "by": f"matched:{name}", "rank": 1, "phase": f"matched:{name}", "time": K.now()}
                with (OUT / "target_checks.jsonl").open("a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec) + "\n")
                cache.setdefault(key, {})[m] = v
                st["ledger"] += s
                st["spent"] += s
                st["checks"] += 1
            row[name] = [m, v]
        table.append(row)
    with (OUT / "matched_targets.jsonl").open("a", encoding="utf-8") as fh:
        for row in table:
            fh.write(json.dumps(row) + "\n")
    led = target_ledger()
    led["used_cpu_s"] = round(max(led0 + st["spent"], ledger_from_checks()), 3)
    led["runs"].append({"cmd": "matched", "tag": b.tag, "targets": len(table), "checks": st["checks"],
                        "cpu_s": round(st["spent"], 3), "time": K.now()})
    jdump(led, OUT / "target_cpu.json")
    for name in ("LoRA", "DEFAULT", "RETRIEVAL-1+X", "BASE", "LOGREG-SET+X-clean"):
        hits = sum(1 for r in table if r[name][1] == 1)
        log(f"matched top-1 on {len(table)} targets: {name:20s} accepted {hits}")
    return 0


# ================================================================== command line
def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--shards", type=int, default=1)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--mb", type=int, default=20000)
    ap.add_argument("--timeout", type=float, default=4.0, help="CPU seconds per mask check")
    ap.add_argument("--stop-at", type=float, default=0, help="wall seconds after which a run stops (resumable)")
    ap.add_argument("--part", default="", help="validsets: eval (held-out laws) or train")
    ap.add_argument("--lowprio", type=int, default=0)
    ap.add_argument("--lr-epochs", type=int, default=300, help="evaluate: LOGREG Adam epochs")
    ap.add_argument("--statuses", default="HARD,MODEL,ROWS,AUSTIN10")
    a, rest = ap.parse_known_args(argv)
    fn = globals().get("cmd_" + a.cmd)
    if fn is None:
        ap.error(f"unknown command {a.cmd}")
    a.rest = rest
    return fn(a)


if __name__ == "__main__":
    sys.exit(main() or 0)
