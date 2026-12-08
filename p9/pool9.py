"""p9.pool9: a process pool for short bursts that cannot be held up by one stuck task.

run(task, items, workers, wall, per_task, on_result): every item runs in a worker process; a worker that has spent
more than per_task seconds on one item is killed and the item is reported as {'killed': True}; when the wall limit
is reached every worker is killed and the function returns.  Results are passed to on_result in the parent, one at
a time, so the caller can append them to a file.
(2026-11-30: a pool.imap loop only looks at the clock when a result arrives, so five laws whose own alarm did not
fire held a 280 s burst until the outer timeout stopped it.)
"""
from __future__ import annotations

import multiprocessing as mp
import os
import queue
import time


def busy_with(pattern):
    """True if a process is running whose executable, or one of whose first arguments, is NAMED like one of the
    comma-separated names in `pattern` (the machine is shared: a live participant trial of another project must not
    be slowed down by a pool of workers).  A shell whose command text merely mentions a name does not count."""
    if not pattern:
        return False
    names = [z.strip() for z in pattern.split(",") if z.strip()]
    me = os.getpid()
    for d in os.listdir("/proc"):
        if not d.isdigit() or int(d) == me:
            continue
        try:
            with open(f"/proc/{d}/comm", "rb") as fh:
                comm = fh.read(64).strip().decode(errors="replace")
            with open(f"/proc/{d}/cmdline", "rb") as fh:
                argv = [z.decode(errors="replace") for z in fh.read(4096).split(b"\0")[:8]]
        except OSError:
            continue
        for nm in names:
            if comm == nm[:15] or any(os.path.basename(z) == nm for z in argv):
                return True
    return False
    me = os.getpid()
    for d in os.listdir("/proc"):
        if not d.isdigit() or int(d) == me:
            continue
        try:
            with open(f"/proc/{d}/cmdline", "rb") as fh:
                if pattern.encode() in fh.read(4096):
                    return True
        except OSError:
            continue
    return False


def mem_available_gb():
    for line in open("/proc/meminfo"):
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) / 2 ** 20
    return 0.0


def _worker(task, inq, outq, mem_gb=None):
    if mem_gb:                                           # a runaway task gets MemoryError, not the kernel's OOM killer
        import resource
        lim = int(mem_gb * 2 ** 30)
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    while True:
        job = inq.get()
        if job is None:
            return
        idx, item = job
        try:
            res = task(item)
        except BaseException as e:                       # noqa: BLE001  (reported, never silently dropped)
            res = {"crashed": repr(e)[:200]}
        outq.put((idx, res))


def run(task, items, workers=16, wall=280.0, per_task=60.0, on_result=None, mem_gb=4.0, reserve_gb=12.0):
    """Returns (number finished, number killed, stopped_by_wall).
    POOL9_YIELD_TO (environment): a string; if another process's command line contains it, the pool does not start,
    and a running pool stops within about five seconds (2026-12-01 10:02: a live BeamNG trial of another project
    started next to 18 of my workers).  POOL9_NICE: niceness for the pool and its workers.
    mem_gb: address-space limit per worker (2026-12-01, after the out-of-memory stop of 2026-11-30 18:49).
    reserve_gb: the run refuses to start unless workers * mem_gb + reserve_gb fits in the available memory; the
    number of workers is lowered to fit instead of failing."""
    yield_to = os.environ.get("POOL9_YIELD_TO", "")
    if busy_with(yield_to):
        print(f"pool9: '{yield_to}' is running on this machine; not starting (rerun later, the output is resumable)", flush=True)
        return 0, 0, True
    try:
        os.nice(int(os.environ.get("POOL9_NICE", "0")))    # the workers inherit the priority
    except (OSError, ValueError):
        pass
    avail = mem_available_gb()
    if mem_gb:
        fit = int((avail - reserve_gb) // mem_gb)
        if fit < 1:
            raise MemoryError(f"only {avail:.1f} GB available; refusing to start")
        if fit < workers:
            print(f"pool9: {avail:.1f} GB available, {mem_gb} GB per worker: {fit} workers instead of {workers}", flush=True)
            workers = fit
    ctx = mp.get_context("fork")
    outq = ctx.Queue()
    t0 = time.time()
    nxt = 0
    procs = {}                                           # slot -> [process, inq, current idx or None, start time]

    def spawn(slot):
        inq = ctx.Queue()
        p = ctx.Process(target=_worker, args=(task, inq, outq, mem_gb), daemon=True)
        p.start()
        procs[slot] = [p, inq, None, None]

    def feed(slot):
        nonlocal nxt
        if nxt < len(items):
            procs[slot][1].put((nxt, items[nxt]))
            procs[slot][2] = nxt
            procs[slot][3] = time.time()
            nxt += 1
        else:
            procs[slot][2] = None

    for s in range(min(workers, len(items))):
        spawn(s)
        feed(s)
    done = killed = 0
    stopped = False
    last_look = time.time()
    while any(v[2] is not None for v in procs.values()):
        if time.time() - t0 > wall:
            stopped = True
            break
        if yield_to and time.time() - last_look > 5:
            last_look = time.time()
            if busy_with(yield_to):
                print(f"pool9: '{yield_to}' started on this machine; stopping at once (the output is resumable)", flush=True)
                stopped = True
                break
        try:
            idx, res = outq.get(timeout=0.5)
        except queue.Empty:
            idx = None
        if idx is not None:
            slot = next((s for s, v in procs.items() if v[2] == idx), None)
            if slot is not None:                         # else: a task whose worker was already replaced
                done += 1
                if on_result:
                    on_result(items[idx], res)
                feed(slot)
        t = time.time()
        for s, v in list(procs.items()):
            if v[2] is not None and t - v[3] > per_task:
                v[0].kill()
                v[0].join(2)
                killed += 1
                if on_result:
                    on_result(items[v[2]], {"killed": True})
                spawn(s)
                feed(s)
    for v in procs.values():
        try:
            if stopped or v[2] is not None:
                v[0].kill()
            else:
                v[1].put(None)
        except Exception:                                # noqa: BLE001
            pass
    for v in procs.values():
        v[0].join(2)
        if v[0].is_alive():
            v[0].kill()
    return done, killed, stopped
