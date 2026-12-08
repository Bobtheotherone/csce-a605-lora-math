"""runs9/subvar/p9run.py (2026-12-03 ~01:20): Prover9 (pyprover9's bundled binary, disclosed) as an ORDERED completion
engine for the theories {T, E'} that p9.satmod's plain completion stopped on (UNORIENTABLE or LIMIT).
Input: assumptions T, E'; goal x = y (negated: c1 != c2).  clear(auto_limits), max_weight 10^6, sos_limit -1, so no
clause is ever deleted for weight or sos size.  Exit 0 = proof (T + E' is trivial); exit 2 = SOS EMPTY: the search
saturated without the empty clause, i.e. {T, E', c1 != c2} is satisfiable = a NONTRIVIAL model of T exists (a
CANDIDATE until the saturated set is checked independently); exit 4 = time limit.
  python runs9/subvar/p9run.py SWEEP.jsonl OUT.jsonl SECS WORKERS [targets...]"""
import json, os, resource, subprocess, sys, tempfile, time
P9 = "/home/<user>/Documents/LoRA_project/LoRA/venv/lib/python3.14/site-packages/pyprover9/executables/prover9-linux-elf-64"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
LAWS = {"E9663": "x = y*((z*y)*(x*(x*y)))", "E36487": "x = (((y*x)*x)*(y*z))*y",
        "E23357": "x = ((y*x)*y)*(x*(y*z))", "E23653": "x = ((y*z)*x)*(z*(x*z))",
        "CTRL+E17260": "x = (y*x)*(z*(x*(z*z)))", "CTRL-trivial": "x = (y*x)*z"}
CODES = {0: "PROVED", 2: "SOS_EMPTY", 3: "MAX_MEGS", 4: "TIMEOUT", 1: "FATAL"}


def p9text(eqs, secs):
    s = [f"assign(max_seconds, {secs}).", "clear(auto_limits).", "assign(max_weight, 1000000).", "assign(sos_limit, -1).",
         "assign(max_megs, 1500).", "formulas(assumptions)."]
    s += [e.replace("*", " * ") + "." for e in eqs]
    s += ["end_of_list.", "formulas(goals).", "x = y.", "end_of_list."]
    return "\n".join(s) + "\n"


def run(item):
    target, eprime, secs, keep = item
    eqs = [LAWS[target]] + ([eprime] if eprime else [])
    d = tempfile.mkdtemp(dir="/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad")
    fin, fout = os.path.join(d, "in"), os.path.join(d, "out")
    open(fin, "w").write(p9text(eqs, secs))
    t0 = time.time()

    def lim():
        os.nice(19)
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024 ** 3, 2 * 1024 ** 3))
    with open(fout, "w") as fo:
        rc = subprocess.call([P9, "-f", fin], stdout=fo, stderr=subprocess.STDOUT, preexec_fn=lim, timeout=secs + 60)
    out = open(fout).read()
    st = CODES.get(rc, f"rc{rc}")
    stats = {}
    for key in ("Given", "Generated", "Kept", "Sos_limit_deleted", "Forward_subsumed", "Back_subsumed"):
        i = out.rfind(key + "=")
        if i >= 0:
            stats[key] = int(out[i + len(key) + 1:].split(".")[0].split(",")[0].split()[0])
    rec = {"target": target, "eprime": eprime, "status": st, "secs": round(time.time() - t0, 1), **stats}
    if st == "SOS_EMPTY" or keep:
        rec["dir"] = d
    else:
        os.remove(fin); os.remove(fout); os.rmdir(d)
    return rec


if __name__ == "__main__":
    src, out, secs, W = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    targets = sys.argv[5:] or [t for t in LAWS if not t.startswith("CTRL")]
    items = []
    if src == "CONTROLS":
        items = [("CTRL+E17260", "", secs, True), ("CTRL-trivial", "", secs, True)]
    else:
        done = set()
        if os.path.exists(out):
            done = {(r["target"], r["eprime"]) for r in map(json.loads, open(out))}
        for r in map(json.loads, open(src)):
            if r["target"] in targets and r["status"] in ("UNORIENTABLE", "LIMIT") and (r["target"], r["eprime"]) not in done:
                items.append((r["target"], r["eprime"], secs, False))
    print(f"{len(items)} Prover9 runs, {secs} s each, {W} workers", flush=True)
    from multiprocessing.pool import ThreadPool
    cnt = {}
    with ThreadPool(W) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(run, items):
            f.write(json.dumps(r) + "\n"); f.flush()
            cnt[(r["target"], r["status"])] = cnt.get((r["target"], r["status"]), 0) + 1
            if r["status"] == "SOS_EMPTY":
                print("SOS_EMPTY", r, flush=True)
    for k in sorted(cnt):
        print(k, cnt[k])
