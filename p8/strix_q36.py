"""Box run 11 (2026-11-20, role D2): one-pass mask proposals from the 27B LoRA, a streaming exact-check pipeline that
keeps every CPU worker busy, the symbolic arm on the same and on further laws, per-component attribution, and A5
provenance.  Successor of p8.strix_q35 --task clause (run 10), which reached 16 laws in a 5-minute run because 80-token
program generation was the bottleneck while 28 CPU workers idled.

MATHEMATICS (what is proposed, what is accepted)
  A law x = t; the inner nodes of t in post-order, the root dropped: v_0 .. v_{n-1}.  A MASK is a bit string b in {0,1}^n
  with an orientation o (L = the law as written, D = its dual); protected.phase6.clause6.mask_clause turns (o, b) into
  ONE clause (Trace-Tree's single-clause construction, arXiv 2609.05690), and clause6.check_law (sound, incomplete,
  branch limit 20,000) accepts or not.  An accepted program is a nontrivial infinite magma satisfying the oriented law
  (for D, its opposite magma satisfies the law): CHECKER-ACCEPTED, not Verified (no Lean here).

  Proposer (the LoRA).  The prompt is the postfix form of t written twice ("echo"): <start> P(t) <sep> P(t), one token
  per symbol.  In postfix the k-th '*' IS the k-th inner node in post-order, so bit i belongs to the i-th '*' of the
  second copy, a position that has seen the whole law through the first copy.  The adapter puts there the probability
  q_i that v_i is active, as a two-way softmax over the tokens '0' and '1'.  The proposal law is the product
  Q(b) = prod_i q_i^{b_i} (1 - q_i)^{1 - b_i}; its exact ranking of all 2 * 2^n masks costs ONE forward pass and no
  decoding step.  Training (A3: certified artifacts only) maximises Q(V), the mass on the certified-valid set V of a
  non-target law (E1's SET objective: its gradient is posterior-weighted imitation, so the model may settle on one
  'core' valid mask per law); --objective marg instead fits the marginals of V (the M-projection of the uniform law on
  V).  Checking in decreasing Q is the enumeration of T12.3: rank of the first valid mask <= 1 + (1 - Q(V)) / max_V Q.
  Why not autoregressive generation: on this box one decoding step reads all 51 GB of weights (about 0.4 s at batch 32
  in run 10), so the n + 2 sequential steps of a generated mask cost more than the one-pass prefill of the whole batch.

  Symbolic arm (the control; Trace-Tree's order, as p8.variants.greedy): orientation L before D, masks by size, then
  itertools.combinations order.  sym_rank(o, b) is the position in that order.

ARMS AND PRIORITIES (one pool of CPU workers; an idle worker always gets the best chunk of masks of one law)
  P0  lora  : the LoRA's top-W masks of every slice law (matched budget W)
  P1  sym   : the symbolic first-W masks of every slice law (the matched control: same laws, same budget)
  P2  audit : for a law the LoRA settled, the symbolic order up to 10x the LoRA's budget (A7 condition 3); and one long
              re-check of every P0/P1 mask that hit the short time limit
  P3  lora  : deeper LoRA ranks of unsettled slice laws            } fair CPU share between P3 and P4
  P4  symx  : the symbolic arm, depth first, on symbolic-only laws }
  While the model loads (about 2 min) only P1 and P4 exist, so the CPU is never idle.  Checks are dispatched in chunks
  (most checks take about a millisecond; one in a hundred takes over 10 s: runs8/swarm/D2/costprobe_dev.jsonl), each
  mask under its own time limit.

PROVENANCE (A5): before any check is asked for, the run directory holds manifest.json (code and data sha256, settings,
seed, prompt spec and its sha256, then the adapter sha256 once loaded) and proposals.jsonl (per law: per-orientation
prompt sha256, the q vectors, the ranked masks), fsynced.  Every check is a line of checks.jsonl, every first acceptance
of a law a line of wins.jsonl, every valid mask a line of valid_masks.jsonl (fsynced).

  python -m p8.strix_q36 train  --model M --rows PKG/rows_mask.json --name r11_train1 [--init-adapter A] --train-secs 120
  python -m p8.strix_q36 run    --model M --adapter A --slice 0 --name r11_s0
  python -m p8.strix_q36 report --name r11_s0
  python -m p8.strix_q36 selftest            (CPU, no model: alignment, orders, ranking, the checker on a known mask)
  --stub: a tiny randomly initialised Qwen3.5 (the real architecture class) with the local Qwen3 tokenizer on the CPU
  (laptop dry run; nothing is downloaded).
Human-written machinery (A1 credit): this module, the postfix-echo prompt, the factorised ranking and the scheduler
(role D2); the checker protected/phase6/clause6.py (phase 6); the mask construction is Trace-Tree's.
"""
from __future__ import annotations

import os

# box stack (torch 2.14 + ROCm): 11.5.1 is the GPU's own model (gfx1151); hipBLASLt off (runs 6-10).  setdefault only.
os.environ.setdefault("HSA_OVERRIDE_GFX_VERSION", "11.5.1")
os.environ.setdefault("FLASH_ATTENTION_TRITON_AMD_ENABLE", "FALSE")
os.environ.setdefault("TORCH_BLAS_PREFER_HIPBLASLT", "0")

import argparse
import hashlib
import heapq
import itertools
import json
import math
import platform
import queue
import random
import signal
import sys
import threading
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, dual, show_law, class_key
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D

LAB = Path(__file__).resolve().parents[1]
VARS = "xyzwuv"
MB = 20000
PROMPT_VERSION = "q36-postfix-echo-v1"
LOCAL_TOKENIZER = r"C:\Users\dimen\mdtools\models\Qwen3-0.6B"      # stub only (laptop); never used on the box
P_LORA, P_SYM, P_AUDIT, P_DEEP, P_SYMX = 0, 1, 2, 3, 4
CLASS_NAMES = {0: "lora@W", 1: "sym@W", 2: "audit/recheck", 3: "lora-deep", 4: "symx"}
DEFINITIVE = ("valid", "invalid", "branches")


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def sha_file(p) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha_obj(x) -> str:
    return hashlib.sha256(json.dumps(x, sort_keys=True).encode()).hexdigest()


def heldout(law_text: str) -> bool:
    """the swarm's HELD-OUT RULE: first hex digit of sha256(str(class_key)) in 0-3"""
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


# ------------------------------------------------------------------------------------------------ laws and masks
def oriented(law_text: str, o: str):
    L = parse_law(law_text)
    return L if o == "L" else dual(L)


def nbits(LL) -> int:
    return len(C.internal_nodes(LL[1])) - 1


def postfix(t) -> list:
    out = []

    def go(u):
        if isinstance(u, int):
            if u >= len(VARS):
                raise ValueError("more than six variables")
            out.append(VARS[u])
        else:
            go(u[0])
            go(u[1])
            out.append("*")
    go(t)
    return out


_SYM: dict = {}


def sym_order(n: int):
    """Trace-Tree order of the masks of one orientation: by size, then itertools.combinations order"""
    if n not in _SYM:
        seq = []
        for k in range(n + 1):
            for comb in itertools.combinations(range(n), k):
                b = ["0"] * n
                for i in comb:
                    b[i] = "1"
                seq.append("".join(b))
        _SYM[n] = (seq, {b: i for i, b in enumerate(seq)})
    return _SYM[n]


def sym_rank(o: str, bits: str) -> int:
    n = len(bits)
    return (0 if o == "L" else 1 << n) + sym_order(n)[1][bits]


def sym_at(rank: int, n: int):
    o = "L" if rank < (1 << n) else "D"
    return o, sym_order(n)[0][rank % (1 << n)]


def mask_text(o: str, bits: str) -> str:
    """the swarm's MASK FORMAT"""
    return f"{o}:{bits}"


def rank_masks(q: dict, n: int) -> list:
    """all 2 * 2^n masks by decreasing Q(b) = prod q_i^b_i (1-q_i)^(1-b_i) of their orientation's prompt (each
    orientation's Q sums to 1); ties by symbolic rank.  q: {'L': [q_0..q_{n-1}], 'D': [...]} -> [(o, bits, log Q)]"""
    items = []
    for o, qs in q.items():
        l1 = [math.log(min(max(p, 1e-9), 1 - 1e-9)) for p in qs]
        l0 = [math.log(min(max(1 - p, 1e-9), 1 - 1e-9)) for p in qs]
        for m in range(1 << n):
            bits = "".join("1" if m >> i & 1 else "0" for i in range(n))
            lp = sum(l1[i] if m >> i & 1 else l0[i] for i in range(n))
            items.append((-lp, sym_rank(o, bits), o, bits))
    items.sort()
    return [(o, bits, round(-nlp, 5)) for nlp, _, o, bits in items]


def program_of(law_text: str, o: str, bits: str) -> str:
    LL = oriented(law_text, o)
    c = C.mask_clause(LL, {i for i, b in enumerate(bits) if b == "1"})
    return D.show_program([c], D.nvars(LL))


class CheckTimeout(Exception):
    pass


def _on_alarm(signum, frame):
    raise CheckTimeout()


class TimeLimit:
    """A limit in CPU seconds of this (single-threaded) process, so that a starved or SMT-shared worker is not cut
    early: ITIMER_PROF (SIGPROF) on POSIX, with an ITIMER_REAL backstop at wall_factor x the limit; on Windows a
    watchdog thread polls time.process_time() and interrupts the main thread.  (2026-11-20: a wall-clock limit on the
    laptop let BELOW_NORMAL workers, starved by 60 other processes, take 2.4 s for checks of 0.2 ms.)"""

    def __init__(self, secs: float, wall_factor: float = 4.0):
        self.secs = secs
        self.wall = secs * wall_factor
        self.stop = None

    def __enter__(self):
        if self.secs and self.secs > 0:
            if hasattr(signal, "setitimer"):
                signal.signal(signal.SIGPROF, _on_alarm)
                signal.signal(signal.SIGALRM, _on_alarm)
                signal.setitimer(signal.ITIMER_PROF, self.secs)
                signal.setitimer(signal.ITIMER_REAL, self.wall)
            else:
                import _thread
                self.stop = threading.Event()
                c0, w0, lim, wall, stop = time.process_time(), time.time(), self.secs, self.wall, self.stop

                def watch():
                    while not stop.wait(0.02):
                        if time.process_time() - c0 > lim or time.time() - w0 > wall:
                            _thread.interrupt_main()
                            return
                threading.Thread(target=watch, daemon=True).start()
        return self

    def __exit__(self, *exc):
        if self.secs and self.secs > 0:
            if hasattr(signal, "setitimer"):
                signal.setitimer(signal.ITIMER_PROF, 0)
                signal.setitimer(signal.ITIMER_REAL, 0)
            elif self.stop is not None:
                self.stop.set()
        return False


def check_mask(law_text: str, o: str, bits: str, mb: int = MB, secs: float = 0.0, semantic: int = 200) -> dict:
    """one exact check: the mask clause of (o, bits) against the oriented law.  verdict: valid | invalid | branches (a
    limit of the checker: branch limit or recursion) | timeout | error.  Only 'valid' is an acceptance (sound checker)."""
    t0 = time.time()
    rec = {"o": o, "bits": bits}
    try:
        LL = oriented(law_text, o)
        n = nbits(LL)
        if len(bits) != n or set(bits) - {"0", "1"}:
            rec.update(verdict="error", why=f"mask must have {n} bits", secs=0.0)
            return rec
        c = C.mask_clause(LL, {i for i, b in enumerate(bits) if b == "1"})
        with TimeLimit(secs):
            ok, info = C.check_law(LL, [c], max_branches=mb)
    except (CheckTimeout, KeyboardInterrupt):
        rec.update(verdict="timeout", secs=round(time.time() - t0, 3))
        return rec
    except RecursionError:
        rec.update(verdict="branches", why="recursion", secs=round(time.time() - t0, 3))
        return rec
    info = str(info)
    rec["secs"] = round(time.time() - t0, 3)
    if not ok:
        rec["verdict"] = "branches" if ("too many branches" in info or "recursion" in info) else "invalid"
        rec["why"] = info[:60]
        return rec
    rec["verdict"] = "valid"
    rec["program"] = D.show_program([c], D.nvars(LL))
    if semantic:
        try:
            with TimeLimit(20.0):
                sem = C.semantic_test(LL, [c], trials=semantic)
            rec["concrete"] = [sem[0], sem[1]]
        except (CheckTimeout, KeyboardInterrupt, RecursionError):
            rec["concrete"] = None
    return rec


def check_chunk(law: str, items: list, limit: float, mb: int = MB, stop_on_valid: bool = True, out=None) -> list:
    """items: [(rank, o, bits)] of one law, checked in order, each mask under its own time limit; stops after a valid
    one (the ranks after it are neither checked nor reported).  `out`: a list the results are appended to as they come,
    so a caller keeps the finished part if a late time-limit interrupt cuts the chunk (see _worker)"""
    out = [] if out is None else out
    for rank, o, bits in items:
        t0 = time.time()
        try:
            res = check_mask(law, o, bits, mb=mb, secs=limit)
        except KeyboardInterrupt:                     # a late watchdog interrupt (Windows dry run only)
            res = {"o": o, "bits": bits, "verdict": "timeout", "secs": round(time.time() - t0, 3)}
        except Exception as e:
            res = {"o": o, "bits": bits, "verdict": "error", "why": repr(e)[:200], "secs": round(time.time() - t0, 3)}
        res["rank"] = rank
        out.append(res)
        if stop_on_valid and res["verdict"] == "valid":
            break
    return out


# ------------------------------------------------------------------------------------------------ CPU workers
def _worker(conn, wid: int, nice: int):
    """a checker process: receives chunk tasks, answers their results; exits on None or a closed pipe"""
    if hasattr(os, "nice"):
        try:
            os.nice(nice)
        except OSError:
            pass
        try:                                          # die with the parent (Linux)
            import ctypes
            ctypes.CDLL("libc.so.6").prctl(1, signal.SIGTERM)
        except Exception:
            pass
    elif nice > 0:
        try:
            from p8 import common as K
            K.low_priority()
        except Exception:
            pass
    while True:
        try:
            task = conn.recv()
        except (EOFError, OSError, KeyboardInterrupt):
            break
        if task is None:
            break
        t0 = time.time()
        results = []
        try:
            check_chunk(task["law"], task["items"], task["limit"], task.get("mb", MB), out=results)
        except (KeyboardInterrupt, CheckTimeout):        # a late interrupt: keep the finished part; the pipeline books
            pass                                          # the masks it did not get back as timeouts (Pipeline._loop)
        res = {"tid": task["tid"], "wid": wid, "results": results, "wall": round(time.time() - t0, 3)}
        try:
            conn.send(res)
        except KeyboardInterrupt:
            conn.send(res)
        except (BrokenPipeError, OSError):
            break


class JsonlSink:
    """append-only jsonl with flush (+ fsync where it matters for provenance)"""

    def __init__(self, path: Path, fsync: bool = False):
        self.fh = open(path, "a", encoding="utf-8")
        self.fsync = fsync
        self.lock = threading.Lock()

    def write(self, rec: dict):
        self.write_many([rec])

    def write_many(self, recs: list):
        with self.lock:
            for rec in recs:
                self.fh.write(json.dumps(rec) + "\n")
            self.fh.flush()
            if self.fsync:
                os.fsync(self.fh.fileno())

    def close(self):
        with self.lock:
            if not self.fh.closed:
                self.fh.close()


class Pipeline(threading.Thread):
    """The streaming exact-check pipeline.  Owns the worker processes and all law state; the main thread talks to it
    only through add_lora()/finish() (a thread-safe inbox).  One stream per (law, arm) issues its masks lazily in rank
    order, as chunks of one priority class; at most `par` chunks of a stream are outstanding; chunks wait in one heap
    per class.  A mask checked by one arm is never checked again for another arm of the same law (verdict cache)."""
    CHUNK = {P_AUDIT: 16, P_DEEP: 8, P_SYMX: 16}

    def __init__(self, out: Path, laws: list, a, t_start: float):
        super().__init__(daemon=True)
        self.out, self.laws, self.a, self.t_start = out, laws, a, t_start
        self.stop_at = t_start + a.stop_secs
        self.inbox = queue.Queue()
        self.heaps = {c: [] for c in range(5)}
        self.cpu = {c: 0.0 for c in range(5)}
        self.seq = itertools.count()
        self.tid = itertools.count()
        self.streams = {}            # (idx, arm) -> stream
        self.cache = {}              # (idx, o, bits) -> definitive verdict
        self.running = {}            # tid -> (task, wid, t_sent)
        self.settled = {}            # idx -> first acceptance record
        self.lora = {}               # idx -> ranked list [(o, bits, logQ)]
        self.symx_laws = [x["idx"] for x in laws if x["role"] == "symx"]
        self.symx_next = 0
        self.n_checks = self.n_cached = 0
        self.verdicts = {}
        self.done_flag = False
        self.busy_secs = 0.0
        self.workers = []
        self.conn_wid = {}
        self.idle = []
        self.error = None
        self.sink_checks = JsonlSink(out / "checks.jsonl")
        self.sink_wins = JsonlSink(out / "wins.jsonl", fsync=True)
        self.sink_valid = JsonlSink(out / "valid_masks.jsonl", fsync=True)
        import multiprocessing as mp
        self.ctx = mp.get_context("spawn")

    # -------------------------------------------------- workers
    def start_workers(self):
        for wid in range(self.a.workers):
            self._spawn(wid)

    def _spawn(self, wid):
        parent, child = self.ctx.Pipe(duplex=True)
        p = self.ctx.Process(target=_worker, args=(child, wid, self.a.nice), daemon=True)
        p.start()
        child.close()
        w = {"wid": wid, "proc": p, "conn": parent}
        if wid < len(self.workers):
            self.workers[wid] = w
        else:
            self.workers.append(w)
        self.conn_wid[id(parent)] = wid
        self.idle.append(wid)

    # -------------------------------------------------- streams
    def _new_stream(self, idx, arm, max_rank, cls_fn, key_fn, par, start=0):
        s = {"idx": idx, "arm": arm, "next": start, "start": start, "max": max_rank, "out": 0, "par": par, "cls": cls_fn,
             "key": key_fn, "checks": 0, "timeouts": 0, "unfinished": 0, "rechecks": 0, "valid": []}
        self.streams[(idx, arm)] = s
        self._refill(s)
        return s

    def _candidate(self, s, r):
        n = self.laws[s["idx"]]["n"]
        if s["arm"] == "lora":
            lst = self.lora[s["idx"]]
            return (lst[r][0], lst[r][1]) if r < len(lst) else None
        return sym_at(r, n) if r < (2 << n) else None

    def _chunk(self, cls):
        return self.CHUNK.get(cls, self.a.W)

    def _refill(self, s):
        while s["out"] < s["par"] and s["next"] < s["max"] and not s["valid"]:
            if s["arm"] == "lora" and s["next"] >= self.a.W and s["idx"] in self.settled:
                return                                          # deep LoRA work only on laws nothing settled yet
            cls = s["cls"](s["next"])
            end = min(s["max"], s["next"] + self._chunk(cls))
            items = []
            r = s["next"]
            while r < end and s["cls"](r) == cls:              # a chunk never straddles a class boundary
                cand = self._candidate(s, r)
                if cand is None:
                    s["max"] = r
                    break
                o, bits = cand
                v = self.cache.get((s["idx"], o, bits))
                r += 1
                if v is not None:                                # checked already for another arm of this law
                    self._book(s, r - 1, o, bits, {"verdict": v, "secs": 0.0}, cls, cached=True)
                    if v == "valid":
                        break
                    continue
                items.append((r - 1, o, bits))
            s["next"] = r
            if s["valid"]:
                return
            if items:
                self._push(s, cls, items, self.a.limit_short)

    def _push(self, s, cls, items, limit, recheck=False):
        task = {"tid": next(self.tid), "idx": s["idx"], "arm": s["arm"], "cls": cls, "items": items,
                "law": self.laws[s["idx"]]["law"], "limit": limit, "recheck": recheck}
        key = (1, items[0][0], s["idx"]) if recheck else s["key"](items[0][0])
        heapq.heappush(self.heaps[cls], (key, next(self.seq), task))
        if recheck:
            s["rechecks"] += 1
        else:
            s["out"] += 1

    # -------------------------------------------------- public (main thread)
    def add_lora(self, idx, ranked):
        self.inbox.put(("lora", idx, ranked))

    def finish(self):
        self.inbox.put(("finish",))

    # -------------------------------------------------- scheduler loop
    def run(self):
        try:
            self._loop()
        except Exception as e:                               # never take the GPU side down with us
            import traceback
            self.error = traceback.format_exc()
            log("PIPELINE ERROR", repr(e)[:300])
        finally:
            self._shutdown()

    def _setup_initial(self):
        W = self.a.W
        for x in self.laws:
            if x["role"] == "lora":                            # the matched control: the next W symbolic masks
                i, k = x["idx"], x.get("sym_checked", 0)
                self._new_stream(i, "sym", min(k + W, 2 << x["n"]), lambda r, k=k, W=W: P_SYM if r < k + W else P_AUDIT,
                                 lambda r, i=i: (r, i), par=1, start=k)

    def _activate_symx(self):
        pending = len(self.heaps[P_SYMX])
        while pending < 2 * self.a.workers and self.symx_next < len(self.symx_laws):
            i = self.symx_laws[self.symx_next]
            self.symx_next += 1
            x = self.laws[i]
            k = x.get("sym_checked", 0)
            s = self._new_stream(i, "symx", min(2 << x["n"], max(k, self.a.symx_max)), lambda r: P_SYMX,
                                 lambda r, i=i: (i, r), par=self.a.symx_par, start=k)
            pending += s["out"]

    def _drain_inbox(self):
        while True:
            try:
                msg = self.inbox.get_nowait()
            except queue.Empty:
                return
            if msg[0] == "lora":
                _, idx, ranked = msg
                self.lora[idx] = ranked
                W = self.a.W
                self._new_stream(idx, "lora", min(len(ranked), self.a.deep_max),
                                 lambda r, W=W: P_LORA if r < W else P_DEEP, lambda r, i=idx: (r, i), par=1)
            elif msg[0] == "finish":
                self.done_flag = True

    def _pick(self):
        for c in (P_LORA, P_SYM, P_AUDIT):
            if c == P_AUDIT and self.heaps[c]:                 # long re-checks may hold at most recheck_workers workers
                busy = sum(1 for t, _, _ in self.running.values() if t["cls"] == P_AUDIT)
                if busy >= self.a.recheck_workers:
                    continue
            if self.heaps[c]:
                return c
        cand = [c for c in (P_DEEP, P_SYMX) if self.heaps[c]]
        if not cand:
            return None
        w = {P_DEEP: self.a.share_deep, P_SYMX: self.a.share_symx}
        return min(cand, key=lambda c: self.cpu[c] / max(w[c], 1e-9))

    def _release(self, s, task):
        if not task["recheck"]:
            s["out"] -= 1
        self._refill(s)

    def _dispatch(self):
        while self.idle and time.time() < self.stop_at:
            c = self._pick()
            if c is None:
                return
            _, _, task = heapq.heappop(self.heaps[c])
            s = self.streams[(task["idx"], task["arm"])]
            first = task["items"][0][0]
            if (s["valid"] and first > min(s["valid"])) or \
                    (task["arm"] == "lora" and first >= self.a.W and task["idx"] in self.settled):
                self._release(s, task)                          # obsolete: the arm or the law is done
                continue
            items = []
            for rank, o, bits in task["items"]:                 # verdicts that arrived meanwhile come from the cache
                v = self.cache.get((task["idx"], o, bits))
                if v is not None:
                    self._book(s, rank, o, bits, {"verdict": v, "secs": 0.0}, c, cached=True, recheck=task["recheck"])
                    if v == "valid":
                        break
                    continue
                items.append((rank, o, bits))
            if not items:
                self._release(s, task)
                continue
            task["items"] = items
            wid = self.idle.pop()
            try:
                self.workers[wid]["conn"].send({k: task[k] for k in ("tid", "law", "items", "limit")})
            except (BrokenPipeError, OSError):
                self._respawn(wid)
                heapq.heappush(self.heaps[c], ((-1,), next(self.seq), task))
                continue
            self.running[task["tid"]] = (task, wid, time.time())

    def _respawn(self, wid):
        try:
            self.workers[wid]["proc"].kill()
        except Exception:
            pass
        self.conn_wid.pop(id(self.workers[wid]["conn"]), None)
        if wid in self.idle:
            self.idle.remove(wid)
        self._spawn(wid)

    def _loop(self):
        from multiprocessing.connection import wait
        self._setup_initial()
        self._activate_symx()
        last_log = time.time()
        while time.time() < self.stop_at:
            self._drain_inbox()
            self._activate_symx()
            self._dispatch()
            if self.done_flag and not self.running and not any(self.heaps.values()):
                break
            conns = [self.workers[t[1]]["conn"] for t in self.running.values()]
            if not conns:
                time.sleep(0.01)
                continue
            for conn in wait(conns, timeout=0.05):
                wid = self.conn_wid[id(conn)]
                tid = next(t for t, v in self.running.items() if v[1] == wid)
                task, _, t_sent = self.running.pop(tid)
                try:
                    res = conn.recv()
                except (EOFError, OSError):                   # the worker died: its masks are errors, respawn it
                    self._respawn(wid)
                    s = self.streams[(task["idx"], task["arm"])]
                    for rank, o, bits in task["items"]:
                        self._book(s, rank, o, bits, {"verdict": "error", "why": "worker died", "secs": 0.0}, task["cls"],
                                   cached=False, recheck=task["recheck"])
                    self._release(s, task)
                    continue
                self.idle.append(wid)
                self.busy_secs += res["wall"]
                self.cpu[task["cls"]] += res["wall"]
                s = self.streams[(task["idx"], task["arm"])]
                for r in res["results"]:
                    self._book(s, r["rank"], r["o"], r["bits"], r, task["cls"], cached=False, recheck=task["recheck"])
                if not any(r.get("verdict") == "valid" for r in res["results"]):
                    got = {r["rank"] for r in res["results"]}     # masks a late interrupt cut off: timeouts, never silently
                    for rank, o, bits in task["items"]:          # dropped (P0/P1 timeouts get their long re-check)
                        if rank not in got:
                            self._book(s, rank, o, bits, {"verdict": "timeout", "why": "chunk cut by a late interrupt",
                                                          "secs": 0.0}, task["cls"], cached=False, recheck=task["recheck"])
                self._release(s, task)
            if time.time() - last_log > self.a.log_every:
                last_log = time.time()
                log(self.status())

    def status(self) -> str:
        q = {CLASS_NAMES[c]: len(h) for c, h in self.heaps.items() if h}
        el = time.time() - self.t_start
        util = self.busy_secs / max(1e-9, self.a.workers * el)
        return (f"[cpu {el:.0f}s] checks {self.n_checks} (+{self.n_cached} cached) {self.verdicts} settled {len(self.settled)} "
                f"queued {q} running {len(self.running)} util {util:.0%}")

    def _book(self, s, rank, o, bits, res, cls, cached, recheck=False):
        """record one verdict (fresh or from the cache) for stream s at `rank`"""
        idx = s["idx"]
        x = self.laws[idx]
        v = res.get("verdict", "error")
        if v == "timeout":
            s["timeouts"] += 1
        else:
            s["checks"] += 1
        if cached:
            self.n_cached += 1
        else:
            self.n_checks += 1
            self.verdicts[v] = self.verdicts.get(v, 0) + 1
            if v in DEFINITIVE:
                self.cache[(idx, o, bits)] = v
        rec = {"t": round(time.time() - self.t_start, 2), "id": x["id"], "arm": s["arm"], "rank": rank, "cls": cls,
               "o": o, "bits": bits, "verdict": v, "secs": res.get("secs"), "cached": bool(cached), "recheck": bool(recheck),
               "sym_rank": sym_rank(o, bits)}
        if "why" in res:
            rec["why"] = res["why"]
        self.sink_checks.write(rec)
        if v == "valid":
            s["valid"].append(rank)
            if not cached:
                self.sink_valid.write({"id": x["id"], "law": x["law"], "set": x["set"], "mask": mask_text(o, bits),
                                       "o": o, "bits": bits, "program": res.get("program"), "concrete": res.get("concrete"),
                                       "secs": res.get("secs"), "arm": s["arm"], "rank": rank})
            self._on_valid(s, rank, o, bits, res)
        elif v == "timeout" and cls in (P_LORA, P_SYM) and not recheck and not cached:
            self._push(s, P_AUDIT, [(rank, o, bits)], self.a.limit_long, recheck=True)   # completes the matched pair

    def _on_valid(self, s, rank, o, bits, res):
        idx = s["idx"]
        x = self.laws[idx]
        if idx not in self.settled:
            rec = {"t": round(time.time() - self.t_start, 2), "id": x["id"], "set": x["set"], "group": x.get("group"),
                   "law": x["law"], "arm": s["arm"], "rank": rank, "o": o, "bits": bits, "mask": mask_text(o, bits),
                   "sym_rank": sym_rank(o, bits), "orientation": "law" if o == "L" else "dual",
                   "program": res.get("program") or program_of(x["law"], o, bits), "concrete": res.get("concrete"),
                   "check_secs": res.get("secs"),
                   "status": "checker-accepted (clause6.check_law, branch limit 20000); not kernel-checked"}
            if idx in self.lora:
                rec["lora_rank"] = next((r for r, (o2, b2, _) in enumerate(self.lora[idx]) if o2 == o and b2 == bits), None)
            self.settled[idx] = rec
            self.sink_wins.write(rec)
            log(f"ACCEPTED {x['id']} ({x['set']}) by {s['arm']} rank {rank}: {mask_text(o, bits)} (symbolic rank {rec['sym_rank']})")
        if s["arm"] == "lora" and x["role"] == "lora":          # A7 condition 3: symbolic order at 10x the LoRA's budget
            k = x.get("sym_checked", 0)
            lim = min(k + 10 * (rank + 1), 2 << x["n"])
            sym = self.streams.get((idx, "sym"))
            if sym_rank(o, bits) >= lim and sym is not None and not sym["valid"] and sym["max"] < lim:
                sym["max"] = lim                                # its class function already maps ranks >= k + W to P2
                sym["key"] = lambda r, i=idx: (0, r, i)
                self._refill(sym)

    def _shutdown(self):
        for tid, (task, wid, t_sent) in list(self.running.items()):
            s = self.streams[(task["idx"], task["arm"])]
            s["unfinished"] += len(task["items"])
            for rank, o, bits in task["items"]:
                self.sink_checks.write({"t": round(time.time() - self.t_start, 2), "id": self.laws[task["idx"]]["id"],
                                        "arm": task["arm"], "rank": rank, "cls": task["cls"], "o": o, "bits": bits,
                                        "verdict": "unfinished", "secs": round(time.time() - t_sent, 2), "cached": False,
                                        "recheck": task["recheck"], "sym_rank": sym_rank(o, bits)})
        for w in self.workers:
            try:
                w["conn"].send(None)
            except Exception:
                pass
        time.sleep(0.3)
        for w in self.workers:
            try:
                if w["proc"].is_alive():
                    w["proc"].terminate()
            except Exception:
                pass
        for w in self.workers:
            try:
                w["proc"].join(timeout=2)
            except Exception:
                pass
        self.sink_checks.close()
        self.sink_wins.close()
        self.sink_valid.close()

    def stream_table(self) -> list:
        return [{"id": self.laws[idx]["id"], "arm": arm, "checks": s["checks"], "timeouts": s["timeouts"],
                 "unfinished": s["unfinished"], "rechecks": s["rechecks"], "valid_ranks": sorted(s["valid"]),
                 "issued": s["next"], "max": s["max"],
                 "complete": bool(s["valid"]) or (s["next"] >= s["max"] and s["out"] == 0 and s["unfinished"] == 0)}
                for (idx, arm), s in self.streams.items()]


# ------------------------------------------------------------------------------------------------ provenance
PKG_FILES = ["p8/strix_q36.py", "p8/common.py", "protected/phase5/terms5.py", "protected/phase5/rewrite5.py",
             "protected/phase5/record5.py", "protected/phase6/clause6.py", "protected/phase6/clausedsl6.py",
             "compat/regex.py"]


def code_hashes() -> dict:
    return {f: (sha_file(LAB / f) if (LAB / f).exists() else None) for f in PKG_FILES}


def write_json(path: Path, obj):
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(obj, fh, indent=1)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


# ------------------------------------------------------------------------------------------------ the model side
class Prompter:
    """token ids are built symbol by symbol (never by tokenizing a joined string), so the position of every node is
    exact whatever merges the tokenizer has"""

    def __init__(self, tok):
        def one(cands):
            for s in cands:
                ids = tok.encode(s, add_special_tokens=False)
                if len(ids) == 1:
                    return ids[0], s
            raise RuntimeError(f"no single-token form among {cands}")
        self.sym, self.sym_text = {}, {}
        for s in VARS + "*":
            self.sym[s], self.sym_text[s] = one([" " + s, s])
        self.start = tok.encode("Law:", add_special_tokens=False)
        self.sep, _ = one([" =", "=", " |", "|"])
        self.bit = [one(["0"])[0], one(["1"])[0]]
        if len(set(self.sym.values()) | set(self.bit) | {self.sep}) != len(self.sym) + 3:
            raise RuntimeError("prompt symbols are not distinct tokens")
        self.spec = {"version": PROMPT_VERSION, "start": self.start, "sym": self.sym, "sym_text": self.sym_text,
                     "sep": self.sep, "bit": self.bit,
                     "layout": "start + P(t) + sep + P(t), P = postfix, one token per symbol; bit i = 2-way softmax over "
                               "(bit[0], bit[1]) of the logits at the i-th '*' of the second copy (root excluded)"}
        self.spec_sha = sha_obj(self.spec)

    def encode(self, LL):
        pf = postfix(LL[1])
        body = [self.sym[s] for s in pf]
        ids = list(self.start) + body + [self.sep] + body
        off = len(self.start) + len(body) + 1
        pos = [off + j for j, s in enumerate(pf) if s == "*"][:-1]
        if len(pos) != nbits(LL):
            raise RuntimeError("postfix alignment broken")
        return ids, pos


def _patch_sdpa():
    import functools
    import torch.nn.functional as F
    from torch.nn.attention import sdpa_kernel, SDPBackend
    if getattr(F.scaled_dot_product_attention, "_q36_math", False):
        return
    _orig = F.scaled_dot_product_attention

    @functools.wraps(_orig)
    def _math_sdpa(*args, **kw):            # the other kernels fail with hipErrorInvalidValue on the box GPU (run 5)
        with sdpa_kernel(SDPBackend.MATH):
            return _orig(*args, **kw)
    _math_sdpa._q36_math = True
    F.scaled_dot_product_attention = _math_sdpa


def stub_model(r: int, seed: int):
    """a tiny randomly initialised Qwen3.5 (linear-attention and full-attention layers, the real class) with the local
    Qwen3 tokenizer, float32 on the CPU, LoRA through peft: the dry run exercises the same forward path and code"""
    import torch
    from transformers import AutoTokenizer
    tok = AutoTokenizer.from_pretrained(LOCAL_TOKENIZER)
    torch.manual_seed(seed)
    try:
        from transformers import Qwen3_5ForCausalLM, Qwen3_5TextConfig
        cfg = Qwen3_5TextConfig(vocab_size=len(tok), hidden_size=64, intermediate_size=128, num_hidden_layers=4,
                                num_attention_heads=4, num_key_value_heads=2, head_dim=16, linear_key_head_dim=16,
                                linear_value_head_dim=16, linear_num_key_heads=2, linear_num_value_heads=4,
                                max_position_embeddings=512)
        model = Qwen3_5ForCausalLM(cfg)
        kind = "Qwen3_5ForCausalLM (tiny, random init)"
    except Exception as e:                                  # older transformers: a tiny Qwen3 instead
        from transformers import Qwen3ForCausalLM, Qwen3Config
        cfg = Qwen3Config(vocab_size=len(tok), hidden_size=64, intermediate_size=128, num_hidden_layers=2,
                          num_attention_heads=4, num_key_value_heads=2, head_dim=16)
        model = Qwen3ForCausalLM(cfg)
        kind = f"Qwen3ForCausalLM (tiny, random init; Qwen3.5 unavailable: {e!r:.80})"
    from peft import LoraConfig, get_peft_model
    model = get_peft_model(model, LoraConfig(r=r, lora_alpha=2 * r, lora_dropout=0.0, bias="none",
                                             target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]))
    return model, tok, kind


def load_model(a):
    """box: Unsloth FastLanguageModel, bf16, LoRA on the seven projections (the stack of runs 6-10); --stub: CPU"""
    import torch
    info = {}
    t0 = time.time()
    r = a.r
    init = a.adapter or a.init_adapter
    if init and (Path(init) / "adapter_config.json").exists():
        r = int(json.loads((Path(init) / "adapter_config.json").read_text()).get("r", r))
    if a.stub:
        model, tok, kind = stub_model(r, a.seed)
        info["model_class"] = kind
    else:
        torch.set_num_threads(8)
        _patch_sdpa()
        from unsloth import FastLanguageModel
        model, tok = FastLanguageModel.from_pretrained(model_name=a.model, max_seq_length=a.max_seq, dtype=torch.bfloat16,
                                                       load_in_4bit=False)
        tok = getattr(tok, "tokenizer", tok)              # Qwen3.5 comes with a multimodal processor
        info["weights_gib"] = round(torch.cuda.memory_allocated() / 2 ** 30, 2)
        info["model_class"] = type(model).__name__
        model = FastLanguageModel.get_peft_model(
            model, r=r, lora_alpha=2 * r, lora_dropout=0.0, bias="none", use_gradient_checkpointing=False,
            random_state=a.seed, target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"])
    info["load_secs"] = round(time.time() - t0, 1)
    info["lora_r"] = r
    if init:
        from safetensors.torch import load_file
        from peft import set_peft_model_state_dict
        f = Path(init) / "adapter_model.safetensors"
        info["adapter_file"] = str(f)
        info["adapter_sha256"] = sha_file(f)
        res = set_peft_model_state_dict(model, load_file(str(f)))
        info["adapter_unexpected_keys"] = len(getattr(res, "unexpected_keys", []) or [])
        # guard (added after the restart): a silently failed load leaves every lora_B at zero, i.e. the base model,
        # and the LoRA arm would then be a copy of the base-model control
        bmax = max((float(p.detach().abs().max()) for n, p in model.named_parameters() if "lora_B" in n), default=0.0)
        info["adapter_max_abs_lora_B"] = bmax
        if info["adapter_unexpected_keys"] or bmax == 0.0:
            raise RuntimeError(f"adapter {f} did not load: {info['adapter_unexpected_keys']} unexpected keys, "
                               f"max |lora_B| {bmax}")
    return model, tok, info


def _device(model):
    return next(model.parameters()).device


_BITS = {}


def bit_index(prompter, dev):
    import torch
    key = (id(prompter), str(dev))
    if key not in _BITS:
        _BITS[key] = torch.tensor(prompter.bit, dtype=torch.long, device=dev)
    return _BITS[key]


def _is_oom(e) -> bool:
    return type(e).__name__ == "OutOfMemoryError" or "out of memory" in str(e).lower()


_FWD = {"use_cache": True}


def _logits(model, ids):
    """one plain forward pass (the call of run 10's training loop), without building a generation cache when the
    model's forward accepts use_cache"""
    import torch
    att = torch.ones_like(ids)
    if _FWD["use_cache"]:
        try:
            return model(input_ids=ids, attention_mask=att, use_cache=False).logits
        except TypeError:
            _FWD["use_cache"] = False
    return model(input_ids=ids, attention_mask=att).logits


def score_prompts(model, prompter, encs, a, stats: dict):
    """encs: [(ids, pos)] -> [q list]; equal-length groups (no padding, no position bookkeeping), batches by a token
    budget, halving it on out-of-memory (the clean-up runs outside the except block: run 10)"""
    import torch
    dev = _device(model)
    out = [None] * len(encs)
    groups = {}
    for i, (ids, pos) in enumerate(encs):
        groups.setdefault(len(ids), []).append(i)
    for T, idxs in sorted(groups.items()):
        j = 0
        while j < len(idxs):
            part = idxs[j:j + max(1, a.infer_tokens // T)]
            ids = torch.tensor([encs[i][0] for i in part], dtype=torch.long, device=dev)
            pos = torch.tensor([encs[i][1] for i in part], dtype=torch.long, device=dev)
            oom = False
            t0 = time.time()
            try:
                with torch.no_grad():
                    lg = _logits(model, ids)
                    two = lg[torch.arange(len(part), device=dev)[:, None], pos][..., bit_index(prompter, dev)].float()
                    q = torch.softmax(two, dim=-1)[..., 1].cpu().tolist()
                    del lg, two
            except Exception as e:
                if not _is_oom(e):
                    raise
                oom = True
            if oom:
                import gc
                gc.collect()
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
                if a.infer_tokens <= T:
                    raise RuntimeError("out of GPU memory at one prompt per batch")
                a.infer_tokens = max(T, a.infer_tokens // 2)
                log(f"out of GPU memory while scoring: token budget now {a.infer_tokens}")
                continue
            if dev.type == "cuda":
                torch.cuda.synchronize()
            dt = time.time() - t0
            stats["batches"] = stats.get("batches", 0) + 1
            stats["prompts"] = stats.get("prompts", 0) + len(part)
            stats["tokens"] = stats.get("tokens", 0) + len(part) * T
            stats["secs"] = round(stats.get("secs", 0.0) + dt, 3)
            stats.setdefault("first_batch_secs", round(dt, 2))
            for k, i in enumerate(part):
                out[i] = q[k]
            j += len(part)
    return out


def lr_at(step: int, steps: int, lr: float, warm: int) -> float:
    """linear warm-up times a cosine to zero (as p8.lora8b.lr_at)"""
    return lr * min(1.0, (step + 1) / warm) * (0.5 * (1 + math.cos(math.pi * step / steps)))


# ------------------------------------------------------------------------------------------------ train
def cmd_train(a):
    import torch
    out = LAB / "runs8" / "strix" / a.name
    out.mkdir(parents=True, exist_ok=True)
    rows_path = Path(a.rows) if Path(a.rows).is_absolute() else LAB / a.rows
    rows = json.loads(rows_path.read_text())
    rows = rows["rows"] if isinstance(rows, dict) else rows
    bad = [r for r in rows if heldout(r["law"])]
    if bad:
        raise SystemExit(f"{len(bad)} training rows are held-out laws: refusing to train")
    res = {"name": a.name, "cmd": "train", "args": vars(a), "started": now(), "rows_file": str(rows_path),
           "rows_sha256": sha_file(rows_path), "code": code_hashes(), "host": platform.node()}
    write_json(out / "manifest.json", res)
    model, tok, info = load_model(a)
    res.update(info)
    log(f"loaded in {info['load_secs']} s: {info.get('weights_gib', '-')} GiB; {info['model_class']}; LoRA r {info['lora_r']}"
        + (f"; continues from {info['adapter_file']}" if info.get("adapter_file") else ""))
    prompter = Prompter(tok)
    res["prompt_spec"] = prompter.spec
    res["prompt_spec_sha256"] = prompter.spec_sha
    groups = {}
    for r in rows:
        ids, pos = prompter.encode(parse_law(r["law"]))
        if len(pos) != len(r["marg"]):
            raise SystemExit(f"row {r['law']}: {len(pos)} nodes, {len(r['marg'])} targets")
        valid = [[int(c) for c in b] for b in (r.get("valid") or [])][:a.max_valid]
        if a.objective == "set" and not valid:
            raise SystemExit(f"row {r['law']} has no valid list: use --objective marg")
        groups.setdefault(len(ids), []).append((ids, pos, r["marg"], float(r.get("w", 1.0)), valid))
    sizes = sorted((T, len(g)) for T, g in groups.items())
    log(f"rows {len(rows)} in {len(groups)} length groups {sizes}")
    dev = _device(model)
    params = [p for p in model.parameters() if p.requires_grad]
    res["lora_params_m"] = round(sum(p.numel() for p in params) / 1e6, 2)
    model.train()
    opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
    rng = random.Random(a.seed)
    bidx = bit_index(prompter, dev)
    if dev.type == "cuda":
        torch.cuda.reset_peak_memory_stats()
    hist, step_times, n_rows, n_tok = [], [], 0, 0
    keys, weights = [T for T, _ in sizes], [n for _, n in sizes]
    t_train = time.time()
    for step in range(a.steps):
        ts = time.time()
        T = rng.choices(keys, weights)[0]
        batch = rng.sample(groups[T], min(a.batch, len(groups[T])))
        nodes = sum(len(e[1]) for e in batch)
        for pg in opt.param_groups:
            pg["lr"] = lr_at(step, a.steps, a.lr, a.warmup)
        opt.zero_grad(set_to_none=True)
        tot, s0 = 0.0, 0
        while s0 < len(batch):
            part = batch[s0:s0 + max(1, a.micro_tokens // T)]
            ids = torch.tensor([e[0] for e in part], dtype=torch.long, device=dev)
            pos = torch.tensor([e[1] for e in part], dtype=torch.long, device=dev)
            tgt = torch.tensor([e[2] for e in part], dtype=torch.float32, device=dev)
            wts = torch.tensor([e[3] for e in part], dtype=torch.float32, device=dev)
            oom = False
            try:
                lg = _logits(model, ids)
                lp = torch.log_softmax(lg[torch.arange(len(part), device=dev)[:, None], pos][..., bidx].float(), dim=-1)
                if a.objective == "set":                    # -log Q(V): mass on the certified-valid set (E1's SET)
                    vmax = max(len(e[4]) for e in part)
                    M = torch.zeros((len(part), vmax, lp.shape[1]), dtype=torch.long, device=dev)
                    msk = torch.zeros((len(part), vmax), dtype=torch.bool, device=dev)
                    for j, e in enumerate(part):
                        M[j, :len(e[4])] = torch.tensor(e[4], dtype=torch.long, device=dev)
                        msk[j, :len(e[4])] = True
                    lq = lp.unsqueeze(1).expand(-1, vmax, -1, -1).gather(-1, M.unsqueeze(-1)).squeeze(-1).sum(-1)
                    lq = lq.masked_fill(~msk, float("-inf"))
                    loss = -(torch.logsumexp(lq, dim=-1) * wts).sum() / nodes
                else:                                       # cross-entropy against the valid-set marginals
                    loss = -((tgt * lp[..., 1] + (1 - tgt) * lp[..., 0]).sum(-1) * wts).sum() / nodes
                loss.backward()
                lv = float(loss.detach())
                del lg, lp, loss
            except Exception as e:
                if not _is_oom(e):
                    raise
                oom = True
            if oom:                                         # clean up OUTSIDE the except block (run 10 lesson)
                import gc
                gc.collect()
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
                if a.micro_tokens <= T:
                    raise RuntimeError("out of GPU memory at one row per micro-batch")
                a.micro_tokens = max(T, a.micro_tokens // 2)
                log(f"out of GPU memory: micro-batch budget now {a.micro_tokens} positions")
                continue
            tot += lv
            n_tok += len(part) * T
            s0 += len(part)
        if not math.isfinite(tot):
            log(f"non-finite loss at step {step + 1}: stopping")
            res["nonfinite_at"] = step + 1
            break
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        n_rows += len(batch)
        hist.append(tot)
        step_times.append(time.time() - ts)
        if step < 3 or (step + 1) % 10 == 0:
            pk = torch.cuda.max_memory_allocated() / 2 ** 30 if dev.type == "cuda" else 0.0
            log(f"step {step + 1}/{a.steps} loss {tot:.4f} nats/node  {step_times[-1]:.2f} s/step  T {T}  peak {pk:.1f} GiB")
        if a.train_secs and time.time() - t_train > a.train_secs:
            log(f"time box of {a.train_secs} s reached after {step + 1} steps")
            break
    if dev.type == "cuda":
        torch.cuda.synchronize()
    dt = time.time() - t_train
    steady = step_times[2:] or step_times
    res["train"] = {"steps_done": len(hist), "secs": round(dt, 1), "first_step_secs": round(step_times[0], 2) if step_times else None,
                    "steady_secs_per_step": round(sum(steady) / max(1, len(steady)), 3), "rows_seen": n_rows,
                    "rows_per_sec": round(n_rows / max(dt, 1e-9), 2), "tokens_per_sec": round(n_tok / max(dt, 1e-9)),
                    "loss_first3": round(sum(hist[:3]) / max(1, len(hist[:3])), 4) if hist else None,
                    "loss_last3": round(sum(hist[-3:]) / max(1, len(hist[-3:])), 4) if hist else None,
                    "loss_curve": [round(x, 4) for x in hist],
                    "peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2) if dev.type == "cuda" else None}
    model.save_pretrained(str(out / "lora"))
    f = out / "lora" / "adapter_model.safetensors"
    res["adapter_sha256"] = sha_file(f) if f.exists() else None
    res["finished"] = now()
    write_json(out / "summary.json", res)
    print("SUMMARY " + json.dumps({"name": a.name, "train": {k: v for k, v in res["train"].items() if k != "loss_curve"},
                                   "adapter": str(out / "lora"), "adapter_sha256": res["adapter_sha256"]}), flush=True)
    return 0


# ------------------------------------------------------------------------------------------------ run
def select_laws(tg: dict, a) -> list:
    """slice s.  With the targets file's two fixed orders: the LoRA arm (and the matched symbolic control) gets
    lora_order[s*n_lora, (s+1)*n_lora), the symbolic-only arm symx_order[s*n_symx, (s+1)*n_symx) (minus laws of the
    LoRA block).  Without them (development files): block [s*B, (s+1)*B) of 'laws', B = n_lora + n_symx, the first
    n_lora laws for the LoRA."""
    laws = tg["laws"]
    by = {x["id"]: x for x in laws}
    sel = []
    if a.same_laws_as:                                 # a control run on exactly the laws of an earlier run
        m = json.loads((LAB / "runs8" / "strix" / a.same_laws_as / "manifest.json").read_text())
        sel = [dict(by[i], role="symx" if a.no_lora else "lora") for i in m["lora_laws"]]
        if not a.base:                                 # the base-model control needs only the LoRA laws
            sel += [dict(by[i], role="symx") for i in m["symx_laws"]]
    elif tg.get("lora_order") and tg.get("symx_order"):
        skip_l, skip_s = done_before(a) if a.resume else (set(), set())
        lo = [i for i in tg["lora_order"] if i not in skip_l][:a.n_lora] if a.resume else \
            tg["lora_order"][a.slice * a.n_lora:(a.slice + 1) * a.n_lora]
        so = [i for i in tg["symx_order"] if i not in skip_s and i not in set(lo)][:a.n_symx] if a.resume else \
            [i for i in tg["symx_order"][a.slice * a.n_symx:(a.slice + 1) * a.n_symx] if i not in set(lo)]
        sel = [dict(by[i], role="symx" if a.no_lora else "lora") for i in lo] + [dict(by[i], role="symx") for i in so]
    else:
        block = a.n_lora + a.n_symx
        for k, x in enumerate(laws[a.slice * block:(a.slice + 1) * block]):
            sel.append(dict(x, role="symx" if (a.no_lora or k >= a.n_lora) else "lora"))
    for i, x in enumerate(sel):
        x["idx"] = i
        x["n"] = nbits(oriented(x["law"], "L"))
    return sel


def done_before(a) -> tuple:
    """laws finished by earlier main runs (runs8/strix/r11_s<digits>): settled laws leave both orders; a LoRA law
    whose matched comparison completed leaves the LoRA order; a symbolic-only law whose enumeration finished (or found
    a valid mask) leaves the symbolic order.  So consecutive 5-minute runs continue where the last one stopped."""
    import re
    skip_l, skip_s = set(), set()
    for d in sorted((LAB / "runs8" / "strix").glob(a.resume_prefix + "*")):
        if d.name == a.name or not re.fullmatch(re.escape(a.resume_prefix) + r"\d+", d.name):
            continue
        if (d / "wins.jsonl").exists():
            for l in (d / "wins.jsonl").read_text().splitlines():
                if l.strip():
                    w = json.loads(l)
                    skip_l.add(w["id"])
                    skip_s.add(w["id"])
        p = d / "summary.json"
        if not p.exists():
            continue
        s = json.loads(p.read_text())
        for r in s.get("law_rows", []):
            if r.get("matched") not in ("lora_not_ranked", "incomplete@W"):
                skip_l.add(r["id"])
        for st in s.get("streams", []):
            if st["arm"] == "symx" and (st["valid_ranks"] or st.get("complete")):
                skip_s.add(st["id"])
    return skip_l, skip_s


def eval_known(model, prompter, ev: list, a, out: Path, stats: dict) -> dict:
    """held-out development laws with complete certified-valid sets: rank of the first valid mask in the LoRA's order and
    in the symbolic order (no CPU check needed: the answers are on file)"""
    encs, meta = [], []
    for e in ev:
        for o in ("L", "D"):
            encs.append(prompter.encode(oriented(e["law"], o)))
            meta.append((e["law"], o))
    qs = score_prompts(model, prompter, encs, a, stats)
    by = {}
    for (law, o), q in zip(meta, qs):
        by.setdefault(law, {})[o] = q
    rows = []
    with open(out / "eval_proposals.jsonl", "w", encoding="utf-8") as fh:
        for e in ev:
            ranked = rank_masks(by[e["law"]], e["n"])
            valid = {(o, b) for o in ("L", "D") for b in e["valid"].get(o, [])}
            lr = next((r for r, (o, b, _) in enumerate(ranked) if (o, b) in valid), None)
            sr = min((sym_rank(o, b) for o, b in valid), default=None)
            rows.append({"law": e["law"], "n": e["n"], "n_valid": len(valid), "lora_first": lr, "sym_first": sr})
            fh.write(json.dumps({"law": e["law"], "q": by[e["law"]], "top": ranked[:16], "lora_first": lr, "sym_first": sr}) + "\n")
    m = {"laws": len(rows)}
    for k in (1, 2, 4, 8, 16, 32):
        m[f"lora_hit@{k}"] = sum(1 for r in rows if r["lora_first"] is not None and r["lora_first"] < k)
        m[f"sym_hit@{k}"] = sum(1 for r in rows if r["sym_first"] is not None and r["sym_first"] < k)
    lf = [r["lora_first"] for r in rows if r["lora_first"] is not None]
    sf = [r["sym_first"] for r in rows if r["sym_first"] is not None]
    m["lora_mean_log2_rank"] = round(sum(math.log2(1 + x) for x in lf) / max(1, len(lf)), 3)
    m["sym_mean_log2_rank"] = round(sum(math.log2(1 + x) for x in sf) / max(1, len(sf)), 3)
    both = [r for r in rows if r["lora_first"] is not None and r["sym_first"] is not None]
    m["lora_earlier"] = sum(1 for r in both if r["lora_first"] < r["sym_first"])
    m["sym_earlier"] = sum(1 for r in both if r["sym_first"] < r["lora_first"])
    return m


class _Null:
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


def cmd_run(a):
    t_start = time.time()
    out = LAB / "runs8" / "strix" / a.name
    out.mkdir(parents=True, exist_ok=True)
    for f in ("checks.jsonl", "wins.jsonl", "valid_masks.jsonl", "proposals.jsonl", "summary.json"):
        if (out / f).exists():
            if not a.overwrite:
                raise SystemExit(f"{out / f} exists: use another --name (or --overwrite)")
            (out / f).unlink()
    tg_path = Path(a.targets) if Path(a.targets).is_absolute() else LAB / a.targets
    tg = json.loads(tg_path.read_text())
    laws = select_laws(tg, a)
    ev, ev_path = [], None
    if a.eval and a.n_eval > 0:
        ev_path = Path(a.eval) if Path(a.eval).is_absolute() else LAB / a.eval
        if ev_path.exists():
            ev = json.loads(ev_path.read_text())["laws"][:a.n_eval]
        else:
            log(f"no eval file {ev_path}: the known-answer eval is skipped")
            ev_path = None
    man = {"name": a.name, "cmd": "run", "args": vars(a), "started": now(), "host": platform.node(),
           "python": sys.version.split()[0], "code": code_hashes(), "targets_file": str(tg_path),
           "targets_sha256": sha_file(tg_path), "eval_file": str(ev_path) if ev_path else None,
           "eval_sha256": sha_file(ev_path) if ev_path else None, "slice": a.slice,
           "lora_laws": [x["id"] for x in laws if x["role"] == "lora"], "symx_laws": [x["id"] for x in laws if x["role"] == "symx"],
           "decoding": {"mode": "one-pass factorised ranking (no sampling, no decoding steps)", "W": a.W,
                        "deep_max": a.deep_max, "temperature": 1.0, "seed": a.seed, "arm": "base" if a.base else "lora"},
           "checker": {"module": "protected/phase6/clause6.py check_law", "max_branches": MB, "limit_short": a.limit_short,
                       "limit_long": a.limit_long, "workers": a.workers},
           "status_note": "acceptances are checker-accepted, not kernel-checked"}
    write_json(out / "manifest.json", man)
    log(f"run {a.name}: slice {a.slice}: {len(man['lora_laws'])} LoRA-slice laws, {len(man['symx_laws'])} symbolic-only laws; "
        f"{a.workers} workers; stop after {a.stop_secs} s")
    pipe = Pipeline(out, laws, a, t_start)
    pipe.start_workers()                               # before torch / CUDA: the workers are spawned clean
    pipe.start()
    gpu = {"stats": {}}
    proposals = JsonlSink(out / "proposals.jsonl", fsync=True)
    try:
        if a.no_lora:
            log("--no-lora: symbolic arm only (no model is loaded)")
        else:
            import torch
            model, tok, info = load_model(a)
            model.eval()
            prompter = Prompter(tok)
            man.update(info)
            man["prompt_spec"] = prompter.spec
            man["prompt_spec_sha256"] = prompter.spec_sha
            man["model_loaded_at_secs"] = round(time.time() - t_start, 1)
            write_json(out / "manifest.json", man)             # the adapter sha256 is on disk before any proposal
            log(f"model ready at {man['model_loaded_at_secs']} s ({info['load_secs']} s load; adapter "
                f"{(info.get('adapter_sha256') or 'NONE')[:16]}); {pipe.status()}")
            if not info.get("adapter_sha256") and not a.stub and not a.base:
                raise SystemExit("no adapter: refusing to propose with an untrained LoRA (--base runs the base-model control)")
            with (model.disable_adapter() if a.base else _Null()):
                if ev and a.eval_first:
                    t0 = time.time()
                    gpu["eval"] = eval_known(model, prompter, ev, a, out, gpu["stats"])
                    gpu["eval"]["secs"] = round(time.time() - t0, 1)
                    log(f"held-out known-answer eval: {gpu['eval']}")
                todo = [x for x in laws if x["role"] == "lora"]
                done, t_gpu = 0, time.time()
                for c0 in range(0, len(todo), a.gpu_laws):
                    if time.time() - t_start > a.stop_secs - a.gpu_margin:
                        log(f"GPU time box reached after {done} laws")
                        break
                    part = todo[c0:c0 + a.gpu_laws]
                    encs, meta = [], []
                    for x in part:
                        for o in ("L", "D"):
                            ids, pos = prompter.encode(oriented(x["law"], o))
                            encs.append((ids, pos))
                            meta.append((x["idx"], o, sha_obj(ids)[:16]))
                    qs = score_prompts(model, prompter, encs, a, gpu["stats"])
                    by = {}
                    for (i, o, h), q in zip(meta, qs):
                        by.setdefault(i, {})[o] = (q, h)
                    t_rel = round(time.time() - t_start, 2)
                    recs, ranked_of = [], {}
                    for x in part:
                        qd = {o: v[0] for o, v in by[x["idx"]].items()}
                        k = x.get("sym_checked", 0)               # masks the system already checked: skipped by every arm
                        full = rank_masks(qd, x["n"])
                        ranked_of[x["idx"]] = [m for m in full if sym_rank(m[0], m[1]) >= k][:a.deep_max]
                        recs.append({"t": t_rel, "id": x["id"], "law": x["law"], "n": x["n"], "arm": "base" if a.base else "lora",
                                     "prompt_sha": {o: v[1] for o, v in by[x["idx"]].items()},
                                     "q": {o: [round(p, 5) for p in v] for o, v in qd.items()}, "sym_checked": k,
                                     "known_failed_in_top16": sum(1 for m in full[:16] if sym_rank(m[0], m[1]) < k),
                                     "top": [[o, b, lp] for o, b, lp in ranked_of[x["idx"]]]})
                    proposals.write_many(recs)             # raw proposals fsynced to disk, THEN checks are asked for
                    for x in part:
                        pipe.add_lora(x["idx"], ranked_of[x["idx"]])
                    done += len(part)
                    if (c0 // a.gpu_laws) % 4 == 0:
                        log(f"[gpu] ranked {done}/{len(todo)} laws in {time.time() - t_gpu:.0f} s; {pipe.status()}")
                gpu["laws_ranked"] = done
                gpu["rank_secs"] = round(time.time() - t_gpu, 1)
                if ev and not a.eval_first:
                    t0 = time.time()
                    gpu["eval"] = eval_known(model, prompter, ev, a, out, gpu["stats"])
                    gpu["eval"]["secs"] = round(time.time() - t0, 1)
                    log(f"held-out known-answer eval: {gpu['eval']}")
            if torch.cuda.is_available():
                gpu["peak_alloc_gib"] = round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)
            log(f"GPU done: {gpu.get('laws_ranked')} laws ranked in {gpu.get('rank_secs')} s; {gpu['stats']}")
    except BaseException as e:
        import traceback
        gpu["error"] = traceback.format_exc()[-1500:]
        log("GPU SIDE ERROR (the CPU pipeline keeps running):", repr(e)[:300])
    finally:
        proposals.close()
    pipe.finish()
    last = time.time()
    while pipe.is_alive() and time.time() < pipe.stop_at + 10:
        pipe.join(timeout=2)
        if pipe.is_alive() and time.time() - last > a.log_every:
            last = time.time()
            log(pipe.status())
    pipe.join(timeout=15)
    write_json(out / "summary.json", summarize(out, laws, pipe, gpu, man, t_start))
    print_report(out)
    return 0


def summarize(out: Path, laws: list, pipe: Pipeline, gpu: dict, man: dict, t_start: float) -> dict:
    """every count here is recomputed from the files on disk (checks.jsonl, wins.jsonl), not from memory"""
    checks = [json.loads(l) for l in (out / "checks.jsonl").read_text().splitlines() if l.strip()]
    wins = [json.loads(l) for l in (out / "wins.jsonl").read_text().splitlines() if l.strip()]
    W = man["args"]["W"]
    role = {x["id"]: x["role"] for x in laws}
    per = {}
    for c in checks:
        per.setdefault((c["id"], c["arm"]), []).append(c)
    att = {"both@W": 0, "lora_only@W": 0, "sym_only@W": 0, "neither@W": 0, "incomplete@W": 0, "lora_not_ranked": 0}
    law_rows = []
    ranked_len = {}
    if (out / "proposals.jsonl").exists():
        for l in (out / "proposals.jsonl").read_text().splitlines():
            if l.strip():
                p = json.loads(l)
                ranked_len[p["id"]] = len(p["top"])
    for x in laws:
        if x["role"] != "lora":
            continue
        k = x.get("sym_checked", 0)
        row = {"id": x["id"], "set": x["set"], "sym_checked": k}
        for arm in ("lora", "sym"):
            cs = per.get((x["id"], arm), [])
            done = {}
            for c in cs:
                if c["verdict"] not in ("timeout", "unfinished"):
                    done[c["rank"]] = c["verdict"]
            lo_r = 0 if arm == "lora" else k                  # the matched window: W masks the system had not checked
            hi_r = min(W, ranked_len.get(x["id"], W)) if arm == "lora" else min(k + W, 2 << x["n"])
            first, complete = None, True
            for r in range(lo_r, hi_r):
                if r not in done:
                    complete = False
                    break
                if done[r] == "valid":
                    first = r
                    break
            row[arm] = {"first_valid@W": first, "complete@W": complete or first is not None,
                        "any_valid_rank": min((c["rank"] for c in cs if c["verdict"] == "valid"), default=None)}
        if x["id"] not in ranked_len:
            cat = "lora_not_ranked"
        else:
            lv, sv = row["lora"]["first_valid@W"] is not None, row["sym"]["first_valid@W"] is not None
            if lv and sv:
                cat = "both@W"
            elif lv:
                cat = "lora_only@W" if row["sym"]["complete@W"] else "incomplete@W"
            elif sv:
                cat = "sym_only@W" if row["lora"]["complete@W"] else "incomplete@W"
            else:
                cat = "neither@W" if row["lora"]["complete@W"] and row["sym"]["complete@W"] else "incomplete@W"
        row["matched"] = cat
        att[cat] += 1
        law_rows.append(row)
    # credit per settled law, not by which arm finished first in wall-clock time (the symbolic control runs while the
    # model loads, so it is usually first)
    valid_by = {}
    for c in checks:
        if c["verdict"] == "valid":
            valid_by.setdefault(c["id"], set()).add(c["arm"])
    audit = audit_table(per, valid_by, {x["id"]: x for x in laws}, W)
    aud = {x["id"]: x["result"] for x in audit}
    credit = {"lora_and_symbolic": 0, "lora_only_at_10x_symbolic": 0, "lora_first_but_symbolic_within_10x": 0,
              "lora_first_audit_incomplete": 0, "symbolic_only_on_lora_slice": 0, "symx (symbolic-only laws)": 0}
    for w in wins:
        arms = valid_by.get(w["id"], set())
        if role.get(w["id"]) == "symx":
            credit["symx (symbolic-only laws)"] += 1
        elif "lora" in arms and "sym" in arms:
            credit["lora_and_symbolic"] += 1
        elif "lora" in arms:
            r_ = aud.get(w["id"], "")
            credit["lora_only_at_10x_symbolic" if r_.startswith("LoRA-only") else
                   "lora_first_but_symbolic_within_10x" if r_.startswith("shared") else "lora_first_audit_incomplete"] += 1
        else:
            credit["symbolic_only_on_lora_slice"] += 1
    verdicts = {}
    for c in checks:
        if not c.get("cached"):
            verdicts[c["verdict"]] = verdicts.get(c["verdict"], 0) + 1
    el = time.time() - t_start
    symx_reached = sorted({c["id"] for c in checks if c["arm"] == "symx"})
    return {"name": man["name"], "finished": now(), "elapsed_secs": round(el, 1),
            "laws": {"lora": sum(1 for x in laws if x["role"] == "lora"), "symx": sum(1 for x in laws if x["role"] == "symx"),
                     "symx_reached": len(symx_reached)},
            "checks": {"fresh": sum(1 for c in checks if not c.get("cached") and c["verdict"] != "unfinished"),
                       "cached": sum(1 for c in checks if c.get("cached")), "verdicts": verdicts,
                       "worker_busy_secs": round(pipe.busy_secs, 1),
                       "worker_util": round(pipe.busy_secs / max(1e-9, man["args"]["workers"] * el), 3),
                       "cpu_secs_by_class": {CLASS_NAMES[c]: round(v, 1) for c, v in pipe.cpu.items()}},
            "accepted": {"laws": len(wins), "credit": credit,
                         "by_set": {k: sum(1 for w in wins if w["set"] == k) for k in sorted({w["set"] for w in wins})},
                         "hard_tier_austin_candidates": sum(1 for w in wins if w["set"] == "H")},
            "matched_at_W": att, "W": W, "gpu": gpu, "pipeline_error": pipe.error,
            # the fields role E2's ledger reads (p8/attrib10.py: infer.secs / infer.laws, load_secs): proposal cost per law
            "infer": {"secs": gpu.get("rank_secs"), "laws": gpu.get("laws_ranked"),
                      "forward_secs_incl_eval": gpu.get("stats", {}).get("secs")},
            "load_secs": man.get("load_secs"),
            "audit": audit, "law_rows": law_rows, "streams": pipe.stream_table()}


def audit_table(per: dict, valid_by: dict, lawd: dict, W: int) -> list:
    """A7 condition 3 for every LoRA-found valid mask on a slice law: does the symbolic order, continued from the ranks
    the system had already checked (k), find a valid mask within 10x the LoRA's budget (ranks k .. k + 10(r+1) - 1)?"""
    lora_valid = {}
    for (lid, arm), cs in per.items():
        if arm == "lora":
            vr = [c for c in cs if c["verdict"] == "valid"]
            if vr:
                lora_valid[lid] = min(vr, key=lambda c: c["rank"])
    res = []
    for lid, c in sorted(lora_valid.items()):
        x = lawd.get(lid)
        if x is None or x["role"] != "lora":
            continue
        k = x.get("sym_checked", 0)
        lim = min(k + 10 * (c["rank"] + 1), 2 << x["n"])
        if c["sym_rank"] < lim:
            res.append({"id": lid, "lora_rank": c["rank"], "sym_rank": c["sym_rank"], "sym_checked": k,
                        "result": f"shared: the symbolic order reaches this very mask within 10x (rank {c['sym_rank']} < {lim})"})
            continue
        done = {}
        for s in per.get((lid, "sym"), []):
            if s["verdict"] not in ("timeout", "unfinished"):
                done[s["rank"]] = s["verdict"]
        sv = [r for r, v in done.items() if v == "valid" and k <= r < lim]
        if sv:
            r_ = f"shared: symbolic valid at rank {min(sv)} < {lim}"
        elif all(r in done for r in range(k, lim)):
            r_ = f"LoRA-only at 10x symbolic budget (symbolic ranks {k}..{lim - 1} checked, none valid)"
        else:
            r_ = f"audit incomplete ({sum(1 for r in range(k, lim) if r in done)} of {lim - k} symbolic masks checked)"
        res.append({"id": lid, "lora_rank": c["rank"], "sym_rank": c["sym_rank"], "sym_checked": k, "result": r_})
    return res


# ------------------------------------------------------------------------------------------------ report
def print_report(out: Path):
    s = json.loads((out / "summary.json").read_text())
    man = json.loads((out / "manifest.json").read_text())
    wins = [json.loads(l) for l in (out / "wins.jsonl").read_text().splitlines() if l.strip()]
    g = s.get("gpu", {})
    st = g.get("stats", {})
    arm = man.get("decoding", {}).get("arm", "lora")
    print(f"RESULT {s['name']}: elapsed {s['elapsed_secs']} s; proposer {'BASE MODEL (adapter disabled)' if arm == 'base' else arm}"
          f"{' NONE (symbolic only)' if man['args'].get('no_lora') else ''}; model ready at {man.get('model_loaded_at_secs')} s; "
          f"adapter {(man.get('adapter_sha256') or 'none')[:16]}; prompt spec {(man.get('prompt_spec_sha256') or '-')[:16]}")
    print(f"  GPU: {g.get('laws_ranked')} laws ranked in {g.get('rank_secs')} s; prompts {st.get('prompts')}, tokens {st.get('tokens')}, "
          f"forward {st.get('secs')} s (first batch {st.get('first_batch_secs')} s); peak {g.get('peak_alloc_gib')} GiB"
          + (f"; ERROR {g['error'][-300:]!r}" if g.get("error") else ""))
    if g.get("eval"):
        e = g["eval"]
        print(f"  held-out known answers ({e['laws']} dev laws): LoRA hit@1/4/8/16 {e['lora_hit@1']}/{e['lora_hit@4']}/"
              f"{e['lora_hit@8']}/{e['lora_hit@16']}, symbolic {e['sym_hit@1']}/{e['sym_hit@4']}/{e['sym_hit@8']}/{e['sym_hit@16']}; "
              f"mean log2(1+rank) LoRA {e['lora_mean_log2_rank']} symbolic {e['sym_mean_log2_rank']}; "
              f"LoRA earlier on {e['lora_earlier']}, symbolic earlier on {e['sym_earlier']}")
    c = s["checks"]
    print(f"  CPU: {c['fresh']} checks (+{c['cached']} from the cache), verdicts {c['verdicts']}, worker utilisation "
          f"{c['worker_util']:.0%}; CPU s by class {c['cpu_secs_by_class']}")
    print(f"  laws: {s['laws']['lora']} LoRA-slice + {s['laws']['symx']} symbolic-only ({s['laws']['symx_reached']} reached); "
          f"ACCEPTED {s['accepted']['laws']}; credit {s['accepted']['credit']}; by set {s['accepted']['by_set']} "
          f"(hard tier: {s['accepted']['hard_tier_austin_candidates']})")
    print(f"  matched budget W={s['W']} on the LoRA slice: {s['matched_at_W']}")
    for a_ in s.get("audit", []):
        print(f"  audit {a_['id']}: LoRA rank {a_['lora_rank']}, symbolic rank {a_['sym_rank']}: {a_['result']}")
    for w in wins:
        print(f"   MODEL {w['id']} | {w['set']} | first by {w['arm']} rank {w['rank']} | {w['mask']} | sym_rank {w['sym_rank']} | "
              f"lora_rank {w.get('lora_rank')} | {w['program'][:100]} | concrete {w.get('concrete')}")
    if s.get("pipeline_error"):
        print("  PIPELINE ERROR:", s["pipeline_error"][-300:])
    print("  status: checker-accepted (clause6, branch limit 20000), not kernel-checked, novelty not checked; an H "
          "acceptance is an Austin candidate (ALPS admissibility), an O acceptance only shows the law is not trivial")


def cmd_report(a):
    print_report(LAB / "runs8" / "strix" / a.name)
    return 0


# ------------------------------------------------------------------------------------------------ self test
def _busy(secs: float):
    t = time.time()
    while time.time() - t < secs:
        pass


def cmd_selftest(a):
    """CPU only, no model weights: alignment of postfix stars with clause6's post-order, symbolic order, ranking, the
    checker and the chunk runner on known valid masks of held-out development laws (the package's eval file), and, if
    --model names a local model folder, its tokenizer: every prompt symbol must be one token"""
    ev_path = Path(a.eval) if Path(a.eval).is_absolute() else LAB / a.eval
    ev = json.loads(ev_path.read_text())["laws"]
    ok = 0
    for e in ev[:60]:
        for o in ("L", "D"):
            LL = oriented(e["law"], o)
            nodes = C.internal_nodes(LL[1])
            assert postfix(LL[1]).count("*") == len(nodes) and nbits(LL) == e["n"]
            assert show_law(LL).count(")") == len(nodes) - 1
            ok += 1
    for n in range(1, 8):
        seq, inv = sym_order(n)
        assert len(seq) == 1 << n and len(set(seq)) == 1 << n
        for r in range(2 << n):
            o, b = sym_at(r, n)
            assert sym_rank(o, b) == r
    rk = rank_masks({"L": [0.9, 0.1, 0.5], "D": [0.5, 0.5, 0.5]}, 3)
    assert len(rk) == 16 and rk[0][:2] == ("L", "100") and abs(sum(math.exp(lp) for o, b, lp in rk) - 2.0) < 1e-3
    e = next(e for e in ev if e["valid"].get("L"))
    bits = e["valid"]["L"][0]
    res = check_mask(e["law"], "L", bits, secs=30)
    seq = [b for b in sym_order(e["n"])[0] if b not in e["valid"]["L"]][:2]
    ch = check_chunk(e["law"], [(0, "L", seq[0]), (1, "L", bits), (2, "L", seq[1])], 10)
    print(f"selftest: alignment ok on {ok} oriented laws; symbolic order ok; ranking ok; known valid mask "
          f"{mask_text('L', bits)} of {e['law']} -> {res['verdict']} in {res.get('secs')} s; chunk "
          f"{[(x['rank'], x['verdict']) for x in ch]}; time limit via {'SIGALRM' if hasattr(signal, 'setitimer') else 'watchdog'}")
    assert res["verdict"] == "valid" and ch[-1]["verdict"] == "valid" and len(ch) == 2 and ch[0]["verdict"] != "valid"
    for k in range(3):                                  # the time-limit mechanism itself, on a 2 s busy loop, 3 times
        t0 = time.time()
        try:
            with TimeLimit(0.2):
                _busy(2.0)                              # in a callee frame, as check_law is in real use (2026-11-20:
            tl = "NOT interrupted"                      # CPython 3.13 on Windows let an interrupt raised at the loop's
        except (CheckTimeout, KeyboardInterrupt):       # own backward jump escape this frame's handlers; probe in
            tl = "interrupted"                          # runs8/swarm/D2/scripts/tl_probe.py)
        print(f"selftest: a 0.2 s limit on a 2 s busy loop -> {tl} after {time.time() - t0:.3f} s", flush=True)
        assert tl == "interrupted"
    # calibration: the same fixed checks on every machine, so the box's per-check speed is measured against the
    # laptop's (the package's eval file fixes the laws)
    bench = [(x["law"], "L", b) for x in ev[:4] for b in sym_order(x["n"])[0][:32]]
    c0, w0, verd = time.process_time(), time.time(), {}
    for law, o, b in bench:
        r = check_mask(law, o, b, secs=5, semantic=0)
        verd[r["verdict"]] = verd.get(r["verdict"], 0) + 1
    print(f"selftest: benchmark of {len(bench)} fixed checks (the first 32 symbolic L masks of the first 4 eval laws): "
          f"CPU {time.process_time() - c0:.2f} s, wall {time.time() - w0:.2f} s, verdicts {verd}", flush=True)
    if a.model and Path(a.model).exists():
        try:
            from transformers import AutoTokenizer
            tok = AutoTokenizer.from_pretrained(a.model)
            tok = getattr(tok, "tokenizer", tok)
            p = Prompter(tok)
            ids, pos = p.encode(oriented(e["law"], "L"))
            print(f"selftest: tokenizer of {a.model}: vocab {len(tok)}; prompt spec sha256 {p.spec_sha[:16]}; symbols "
                  f"{p.sym_text}; sep {p.sep}; bits {p.bit}; example prompt {len(ids)} tokens, node positions {pos}")
        except Exception as ex:
            print(f"selftest: TOKENIZER CHECK FAILED for {a.model}: {ex!r:.300} (the run itself loads the tokenizer through "
                  f"Unsloth; paste this line)")
            return 1
    return 0


# ------------------------------------------------------------------------------------------------ main
def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["train", "run", "report", "selftest"])
    ap.add_argument("--model", default=str(Path.home() / "strix_lora/models/Qwen3.5-27B"))
    ap.add_argument("--stub", action="store_true", help="tiny random Qwen3.5 on the CPU (laptop dry run)")
    ap.add_argument("--name", default="r11_test")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--max-seq", dest="max_seq", type=int, default=256)
    # train
    ap.add_argument("--rows", default="runs8/swarm/D2/pkg/rows_mask.json")
    ap.add_argument("--init-adapter", dest="init_adapter", default="", help="continue TRAINING this adapter")
    ap.add_argument("--steps", type=int, default=200)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--micro-tokens", dest="micro_tokens", type=int, default=320,
                    help="micro-batch budget in positions (rows x prompt length); run 10 peaked at 58.8 GiB with 320")
    ap.add_argument("--lr", type=float, default=3e-4)
    ap.add_argument("--warmup", type=int, default=3)
    ap.add_argument("--train-secs", dest="train_secs", type=float, default=0.0)
    ap.add_argument("--objective", default="set", choices=["set", "marg"],
                    help="set: -log Q(V) over the certified-valid set V (default); marg: cross-entropy against V's marginals")
    ap.add_argument("--max-valid", dest="max_valid", type=int, default=64, help="valid masks kept per training row")
    # run
    ap.add_argument("--adapter", default="", help="the trained mask adapter (folder with adapter_model.safetensors)")
    ap.add_argument("--base", action="store_true", help="control: the base model with the adapter disabled")
    ap.add_argument("--no-lora", dest="no_lora", action="store_true", help="symbolic arm only, no model")
    ap.add_argument("--targets", default="runs8/swarm/D2/pkg/targets11.json")
    ap.add_argument("--eval", default="runs8/swarm/D2/pkg/eval11.json")
    ap.add_argument("--n-eval", dest="n_eval", type=int, default=64)
    ap.add_argument("--eval-first", dest="eval_first", action="store_true")
    ap.add_argument("--slice", type=int, default=0, help="the run's number; with --no-resume also the block index")
    ap.add_argument("--no-resume", dest="resume", action="store_false",
                    help="take block --slice of the orders instead of the next laws no earlier r11_s<k> run finished")
    ap.add_argument("--same-laws-as", dest="same_laws_as", default="", help="control runs: the laws of this earlier run")
    ap.add_argument("--resume-prefix", dest="resume_prefix", default="r11_s",
                    help="earlier main runs are runs8/strix/<prefix><digits>")
    ap.add_argument("--n-lora", dest="n_lora", type=int, default=320)
    ap.add_argument("--n-symx", dest="n_symx", type=int, default=900)
    ap.add_argument("--W", type=int, default=8, help="matched budget: masks per law for the LoRA arm and the symbolic control")
    ap.add_argument("--deep-max", dest="deep_max", type=int, default=64, help="deepest LoRA rank checked")
    ap.add_argument("--symx-max", dest="symx_max", type=int, default=256, help="deepest symbolic rank on symbolic-only laws")
    ap.add_argument("--symx-par", dest="symx_par", type=int, default=2, help="chunks in flight per symbolic-only law")
    ap.add_argument("--share-deep", dest="share_deep", type=float, default=1.0)
    ap.add_argument("--share-symx", dest="share_symx", type=float, default=1.0)
    ap.add_argument("--gpu-laws", dest="gpu_laws", type=int, default=32, help="laws per GPU round (2 prompts each)")
    ap.add_argument("--infer-tokens", dest="infer_tokens", type=int, default=2048, help="tokens per forward pass")
    ap.add_argument("--gpu-margin", dest="gpu_margin", type=float, default=25.0,
                    help="stop ranking slice laws this many seconds before --stop-secs (room for the eval and the checks)")
    ap.add_argument("--workers", type=int, default=28)
    ap.add_argument("--nice", type=int, default=10)
    ap.add_argument("--limit-short", dest="limit_short", type=float, default=5.0)
    ap.add_argument("--limit-long", dest="limit_long", type=float, default=30.0)
    ap.add_argument("--recheck-workers", dest="recheck_workers", type=int, default=4,
                    help="at most this many workers on long re-checks and audits at a time")
    ap.add_argument("--stop-secs", dest="stop_secs", type=float, default=270.0)
    ap.add_argument("--log-every", dest="log_every", type=float, default=20.0)
    ap.add_argument("--overwrite", action="store_true")
    a = ap.parse_args(argv)
    return {"train": cmd_train, "run": cmd_run, "report": cmd_report, "selftest": cmd_selftest}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
