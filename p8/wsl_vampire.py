#!/usr/bin/env python3
"""Runs INSIDE WSL (python3, standard library only).  Batch driver for Vampire.
  python3 wsl_vampire.py <vampire> <jobs.json> <out.jsonl> <workers>
jobs.json: [{"id": ..., "tptp": "...", "args": ["--mode", "casc"], "timeout": 10}, ...]
out.jsonl: one line per job: {"id", "status", "secs", "proof" (text, only when a refutation was found), "tail"}.
Resumable: ids already present in out.jsonl are skipped.  Niceness 10 (the machine is shared)."""
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed


def status_of(out: str) -> str:
    for line in out.splitlines():
        if "SZS status" in line:
            return line.split("SZS status", 1)[1].split()[0]
    if "Refutation found" in out:
        return "Theorem"
    if "Time limit reached" in out or "Time out" in out:
        return "Timeout"
    return "Unknown"


def run(vbin, job):
    t0 = time.time()
    with tempfile.TemporaryDirectory() as wd:
        p = os.path.join(wd, "p.p")
        with open(p, "w") as fh:
            fh.write(job["tptp"])
        cmd = ["nice", "-n", "10", vbin] + list(job.get("args", [])) + ["-t", f"{job['timeout']}s", p]
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=job["timeout"] + 15)
            out = r.stdout
        except subprocess.TimeoutExpired:
            out = "Time out (driver)"
    st = status_of(out)
    rec = {"id": job["id"], "status": st, "secs": round(time.time() - t0, 2)}
    if "incomplete strategy" in out:                    # 2026-11-16 (new-channels review): a Satisfiable of an
        rec["incomplete"] = True                        # incomplete strategy is not a model
    if st in ("Theorem", "Unsatisfiable", "ContradictoryAxioms"):
        k = out.rfind("SZS output start Proof")         # 2026-11-16 (prover-engine review): the proof from its start
        rec["proof"] = out[k:] if k >= 0 else out[-60000:]       # (was the last 60,000 characters, which cut long
        if k < 0:                                                 # proofs and made them untranslatable)
            rec["proof_truncated"] = True
    else:
        rec["tail"] = out[-300:]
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
