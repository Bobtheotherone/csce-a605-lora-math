#!/usr/bin/env python3
"""Runs INSIDE WSL (python3, standard library only).  Saturation driver for Vampire: like p8/wsl_vampire.py, but it
streams the prover's output and returns the clauses Vampire ACTIVATED ('--show_active on'), which the plain batch
driver throws away for unsolved problems.
  python3 wsl_vampire_sat.py <vampire> <jobs.json> <out.jsonl> <workers>
jobs.json: [{"id", "tptp", "args": [...], "timeout": 2, "keep": 3000, "raw": 0}, ...]
           (the driver appends '--show_active on' itself)
out.jsonl: one line per job:
  {"id", "status", "secs", "n_active": number of activated clauses seen,
   "units": [[number, formula text, rule, [parent numbers], uses]] for the first `keep` activated clauses that are
            positive unit equations without Skolem symbols (uses = how often the clause number occurs as a parent of
            ANY later activated clause, Skolem clauses included, so rewriting the negated goal counts),
   "proof" (only when a refutation was found), "tail", "raw" (first `raw` output lines, for debugging)}.
Resumable: ids already present in out.jsonl are skipped.  Niceness 10 (the machine is shared)."""
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

# '[SA] active: 12. m(X0,X1) = X0 [superposition 3,4]'   (Vampire 5.1; extra text after the rule list is ignored)
ACTIVE = re.compile(r"^\[SA\] active:\s*(\d+)\.\s+(.*?)\s+\[([a-z_ ]+?)((?:\s+\d+(?:,\d+)*)?)\]")


def status_of(out: str) -> str:
    for line in out.splitlines():
        if "SZS status" in line:
            return line.split("SZS status", 1)[1].split()[0]
    if "Refutation found" in out:
        return "Theorem"
    if "Time limit reached" in out or "Time out" in out:
        return "Timeout"
    return "Unknown"


def is_unit(formula: str) -> bool:
    return "sK" not in formula and "!=" not in formula and "|" not in formula and "=" in formula and "$" not in formula


def run(vbin, job):
    t0 = time.time()
    keep, raw_n = int(job.get("keep", 3000)), int(job.get("raw", 0))
    units, uses, raw, other, other_len, n_active = [], {}, [], [], 0, 0
    in_proof = False        # once the proof starts, nothing is trimmed (reviewer's fix, 2026-11-16: a long proof
                            # used to lose its first steps, as in p8/wsl_vampire.py, which keeps the last 60,000 chars)
    with tempfile.TemporaryDirectory() as wd:
        p = os.path.join(wd, "p.p")
        with open(p, "w") as fh:
            fh.write(job["tptp"])
        cmd = (["nice", "-n", "10", vbin] + list(job.get("args", [])) + ["--show_active", "on"]
               + ["-t", f"{job['timeout']}s", p])
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors="replace")
        timer = threading.Timer(job["timeout"] + 10, proc.kill)
        timer.start()
        try:
            for line in proc.stdout:
                if len(raw) < raw_n:
                    raw.append(line.rstrip("\n"))
                if line.startswith("[SA]"):
                    m = ACTIVE.match(line)
                    if not m:
                        continue
                    n_active += 1
                    num, formula, rule, ps = int(m.group(1)), m.group(2), m.group(3).strip(), m.group(4).strip()
                    parents = [int(x) for x in ps.split(",")] if ps else []
                    for q in parents:
                        if q in uses:
                            uses[q] += 1
                    if len(units) < keep and is_unit(formula):
                        units.append([num, formula, rule, parents])
                        uses[num] = 0
                else:
                    if "SZS output start Proof" in line:
                        in_proof = True
                    other.append(line)
                    other_len += len(line)
                    while not in_proof and other_len > 80000 and len(other) > 1:
                        other_len -= len(other.pop(0))
            proc.wait()
        finally:
            timer.cancel()
    out = "".join(other)
    st = status_of(out)
    rec = {"id": job["id"], "status": st, "secs": round(time.time() - t0, 2), "n_active": n_active,
           "units": [u + [uses.get(u[0], 0)] for u in units]}
    if st in ("Theorem", "Unsatisfiable", "ContradictoryAxioms"):
        k = out.rfind("SZS output start Proof")
        rec["proof"] = out[k:] if k >= 0 else out[-60000:]
        if k < 0:
            rec["proof_truncated"] = True
    else:
        rec["tail"] = out[-300:]
    if raw_n:
        rec["raw"] = raw
    return rec


def main():
    vbin, jf, of, workers = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    jobs = json.load(open(jf))
    done = set()
    if os.path.exists(of):
        for line in open(of):
            try:
                done.add(json.loads(line)["id"])
            except Exception:
                pass
    todo = [j for j in jobs if j["id"] not in done]
    print(f"{len(todo)} jobs to run of {len(jobs)}", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(workers) as ex, open(of, "a") as fh:
        futs = [ex.submit(run, vbin, j) for j in todo]
        for i, f in enumerate(as_completed(futs), 1):
            rec = f.result()
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            if i % 50 == 0 or i == len(todo):
                print(f"  {i}/{len(todo)} done, {time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
