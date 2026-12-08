"""sweep_adaptive.py: cost-model-driven semiregular model search (agent-derived run driver, 2026-12-02).

  python3 runs9/semireg/sweep_adaptive.py TIMEOUT
The number of concurrent instances is re-read every loop from runs9/semireg/WORKERS (one integer; default 4).

Why (root cause of the static sweeps' waste): instance cost grows by x4..x60 per step of the group order m inside a
family (theory, k); a static plan either stops too early or spends whole time limits on instances that cannot finish,
and the no-retry rule needs the time limit each record used.  Here:
  * cyclic family (theory, k): orders m = 2, 3, ... in sequence.  The next m is queued only when the extrapolation
    t(m-1) * max(3, t(m-1)/t(m-2)) is <= TIMEOUT (instances below 10 s are cheap and may run ahead, up to 4 at once).
    A TIMEOUT recorded at a limit >= TIMEOUT closes the family; a TIMEOUT at a smaller limit U is re-run only if
    the extrapolation lies in [U/2, TIMEOUT] (the cost model agrees that more time can decide it).
  * non-cyclic group G of order m with k orbits: queued only after the cyclic instance (theory, k, m) was decided in
    <= TIMEOUT/2 (same grounding size, so the cyclic time is the cost estimate).
  * every instance runs in its own forked process with RLIMIT_AS = 4 GB and a hard kill at TIMEOUT + 300 s (the
    solver's own limit is conflict-budget chunks inside p9.semireg).
Records: cyclic -> <name>.jsonl, other groups -> <name>_groups.jsonl (field "group"), "timeout_used" always set.
FOUND.jsonl / ALERT.jsonl as in sweep_all.py; E20911ss with k = 1 and an ABELIAN group is the hand-excluded control
(runs9/night/E20911deep/REPORT.md section 6), so a SAT there is an ALERT.
"""
import json
import multiprocessing as mp
import os
import resource
import sys
import time

LAB = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab"
sys.path.insert(0, LAB)
os.chdir(LAB)
from p9 import groups as G  # noqa: E402
import importlib.util  # noqa: E402

_s = importlib.util.spec_from_file_location("sweep_all", "runs9/semireg/sweep_all.py")
SA = importlib.util.module_from_spec(_s)
_s.loader.exec_module(SA)

D = "runs9/semireg"
TMP = f"{D}/tmp_adaptive"
MEM = 4 * 1024 ** 3
KMAX = 6
MMAX = {1: 100, 2: 40, 3: 24, 4: 16, 5: 12, 6: 10}
NONCYC = ([f"D{n}" for n in range(3, 25)] + [f"Dic{n}" for n in range(2, 13)] + [f"C2xC{j}" for j in range(2, 25, 2)]
          + ["C3xC3", "C3xC6", "C3xC9", "C3xC12", "C3xC3xC3", "C4xC4", "C4xC8", "C2xC2xC2", "C2xC2xC2xC2",
             "C2xC2xC4", "C2xC2xC6", "C2xC2xC8", "C5xC5", "C6xC6", "Q8xC2", "Q8xC3", "A4", "A4xC2", "A4xC3", "S4",
             "SL23", "F20", "F21", "Frob7_6", "Frob11_5", "Frob13_3", "Frob13_4", "Frob13_6", "D3xC3", "D3xD3",
             "D4xC3", "D5xC3", "Dic3xC2", "Dic3xC3", "A5"])
DONE = ("UNSAT", "SAT")


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def read_workers():
    try:
        return max(0, int(open(f"{D}/WORKERS").read().split()[0]))
    except Exception:
        return 4


def load_state():
    st = {}
    for name, *_ in SA.THEORIES:
        for fn in (f"{D}/{name}.jsonl", f"{D}/{name}_groups.jsonl"):
            if not os.path.exists(fn):
                continue
            for line in open(fn):
                r = json.loads(line)
                g = r.get("group") or f"C{r['m']}"
                key = (name, g, r["k"])
                old = st.get(key)
                if old and old["status"] in DONE:
                    continue
                st[key] = {"status": r.get("status"), "t": r.get("solve_s"),
                           "used": r.get("timeout_used") or 600, "m": r["m"]}
    return st


def ctime(st, name, k, m):
    r = st.get((name, f"C{m}", k))
    return max(0.5, r["t"] or 0.0) if r and r["status"] in DONE else None


def predict(st, name, k, m):
    t1 = ctime(st, name, k, m - 1) if m > 2 else 0.5
    if t1 is None:
        return None
    t2 = ctime(st, name, k, m - 2) if m > 3 else None
    ratio = 3.0 if t2 is None else max(3.0, t1 / t2)
    return t1 * ratio


def eligible(st, running, TO):
    out = []
    for name, th, law, consts, nf in SA.THEORIES:
        base = {"name": name, "theory": th, "law": law, "consts": consts, "nf": nf, "extra": [], "timeout": TO}
        for k in range(1, KMAX + 1):
            # cyclic family
            nrun = sum(1 for (a, g, kk) in running if a == name and kk == k and g.startswith("C") and "x" not in g)
            last_t = 0.5
            for m in range(2, MMAX[k] + 1):
                key = (name, f"C{m}", k)
                r = st.get(key)
                if r and r["status"] in DONE:
                    last_t = max(0.5, r["t"] or 0.0)
                    continue
                if key in running:
                    if last_t > 10:
                        break
                    continue
                if r and r["status"] not in DONE and r["used"] >= TO:
                    break                                     # decided not decidable at this limit: family closed
                if r and r["status"] == "ERROR":
                    break
                pred = predict(st, name, k, m)
                if pred is None:                              # predecessor still running
                    if last_t <= 10 and nrun < 4:
                        out.append(((nf + k * m, k, 0), dict(base, k=k, m=m, group=None, label=f"C{m}")))
                    break
                if r and r["status"] in ("TIMEOUT", "KILLED"):
                    ok = r["used"] / 2 <= pred <= TO
                else:
                    ok = pred <= TO
                if ok:
                    out.append(((nf + k * m, k, 0), dict(base, k=k, m=m, group=None, label=f"C{m}", pred=round(pred))))
                break
            # non-cyclic groups unlocked by the cyclic cost at the same order
            for g in NONCYC:
                m = G.order(g)
                key = (name, g, k)
                if key in running or m > MMAX[k]:
                    continue
                r = st.get(key)
                if r and (r["status"] in DONE or r["used"] >= TO or r["status"] == "ERROR"):
                    continue
                t = ctime(st, name, k, m)
                if t is not None and t <= TO / 2:
                    out.append(((nf + k * m, k, 1), dict(base, k=k, m=m, group=g, label=g)))
    out.sort(key=lambda x: x[0])
    return [s for _, s in out]


def child(spec, path):
    resource.setrlimit(resource.RLIMIT_AS, (MEM, MEM))
    r = SA.job(spec)
    r["group"] = spec["label"]
    with open(path + ".part", "w") as f:
        json.dump(r, f)
    os.replace(path + ".part", path)


def finish(st, spec, r, TO):
    name = spec["name"]
    r["name"] = name
    r["group"] = spec["label"]
    r["timeout_used"] = TO
    r.setdefault("k", spec["k"])
    r.setdefault("m", spec["m"])
    table = r.pop("table", None)
    r.pop("magma", None)
    fn = f"{D}/{name}.jsonl" if spec["group"] is None else f"{D}/{name}_groups.jsonl"
    with open(fn, "a") as f:
        f.write(json.dumps(r) + "\n")
    st[(name, spec["label"], spec["k"])] = {"status": r.get("status"), "t": r.get("solve_s"), "used": TO,
                                            "m": spec["m"]}
    log(json.dumps({x: r.get(x) for x in ("name", "group", "k", "m", "n", "status", "solve_s", "law_ok")}),
        f"pred={spec.get('pred')}")
    if r.get("status") == "SAT":
        r["table"] = table
        abel = spec["group"] is None or G.is_abelian(spec["group"])
        bad_control = name == "E20911ss" and spec["k"] == 1 and abel
        tgt = "ALERT" if (r.get("law_ok") is False or bad_control) else "FOUND"
        with open(f"{D}/{tgt}.jsonl", "a") as f:
            f.write(json.dumps(r) + "\n")


def main():
    TO = int(sys.argv[1])
    os.makedirs(TMP, exist_ok=True)
    st = load_state()
    ctx = mp.get_context("fork")
    running = {}
    log(f"start: {len(st)} known instances, TIMEOUT {TO}")
    idle = 0
    while True:
        now = time.time()
        for key, (p, path, ts, spec) in list(running.items()):
            if not p.is_alive():
                p.join()
                if os.path.exists(path):
                    r = json.load(open(path))
                    os.remove(path)
                else:
                    r = {"status": "ERROR", "error": f"child exit code {p.exitcode} without a result (RLIMIT_AS?)"}
                finish(st, spec, r, TO)
                del running[key]
            elif now - ts > TO + 300:
                p.kill()
                p.join()
                finish(st, spec, {"status": "KILLED", "error": "hard wall-clock limit"}, TO)
                del running[key]
        W = read_workers()
        cands = eligible(st, running, TO) if len(running) < W else []
        for spec in cands[: max(0, W - len(running))]:
            key = (spec["name"], spec["label"], spec["k"])
            path = f"{TMP}/{spec['name']}_{spec['label']}_{spec['k']}.json"
            p = ctx.Process(target=child, args=(spec, path), daemon=False)
            p.start()
            running[key] = (p, path, time.time(), spec)
        if not running and not eligible(st, running, TO):
            idle += 1
            if idle > 3:
                log("nothing eligible and nothing running: done")
                break
        else:
            idle = 0
        time.sleep(2)


if __name__ == "__main__":
    main()
