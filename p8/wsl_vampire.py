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
    if "Refutation found" in out or "THEOREM PROVED" in out:
        return "Theorem"
    if "Time limit reached" in out or "Time out" in out or "max_seconds" in out:
        return "Timeout"
    return "Unknown"


def run_other(job, p):
    """2026-11-16 night: other provers (downloads approved by the user at 23:10).  job["prover"]: "twee" (TPTP input,
    --max-time in whole seconds; the driver stops it at job["timeout"]) or "prover9" (job["tptp"] is a Prover9 input
    file with its own max_seconds; job["lib"] is the directory of libladr)."""
    kind = job["prover"]
    env = dict(os.environ)
    if kind == "twee":
        cmd = ["nice", "-n", "10", job["bin"]] + list(job.get("args", [])) + ["--max-time", str(max(1, int(job["timeout"] + 0.999))), p]
    else:
        env["LD_LIBRARY_PATH"] = job.get("lib", "")
        cmd = ["nice", "-n", "10", job["bin"], "-f", p]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=job["timeout"] + (0.3 if kind == "twee" else 3), env=env)
        return r.stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout or ""
        return (out.decode("utf-8", "replace") if isinstance(out, bytes) else out) + "\nTime out (driver)"


def run(vbin, job):
    t0 = time.time()
    with tempfile.TemporaryDirectory() as wd:
        p = os.path.join(wd, "p.p" if job.get("prover") != "prover9" else "p.in")
        with open(p, "w") as fh:
            fh.write(job["tptp"])
        if job.get("prover") in ("twee", "prover9"):
            out = run_other(job, p)
        else:
            cmd = ["nice", "-n", "10", vbin] + list(job.get("args", [])) + ["-t", f"{job['timeout']}s", p]
            try:
                r = subprocess.run(cmd, capture_output=True, text=True, timeout=job["timeout"] + 15)
                out = r.stdout
            except subprocess.TimeoutExpired:
                out = "Time out (driver)"
    st = status_of(out)
    rec = {"id": job["id"], "status": st, "secs": round(time.time() - t0, 2)}
    if job.get("active"):
        # the saturation state (obstruction of a saturation that does not end): Vampire's active unit equations,
        # "[SA] active: 6. m(X0,X0) = X0 [superposition 4,4]"; the shortest job["active"] distinct ones are kept
        act, seen = [], set()
        for line in out.splitlines():
            if line.startswith("[SA] active: "):
                body = line[len("[SA] active: "):]
                body = body.split(". ", 1)[-1]
                eq = body.rsplit(" [", 1)[0].strip()
                if "!=" in eq or "|" in eq or "sK" in eq or eq in seen:
                    continue
                seen.add(eq)
                act.append(eq)
        rec["n_active"] = len(act)
        rec["active"] = sorted(act, key=len)[:int(job["active"])]
        rec["incomplete"] = "incomplete strategy" in out
    if job.get("prover") == "twee" and job.get("rules"):
        # the rewrite rules Twee derived, in order ("12. m(X, m(Y, X)) -> Y"): consequences of the axioms
        rules = []
        for line in out.splitlines():
            s = line.strip()
            k = s.find(". ")
            if 0 < k <= 6 and s[:k].isdigit() and " -> " in s:
                rules.append(s[k + 2:])
        rec["rules"] = rules[:int(job["rules"])]
        rec["n_rules"] = len(rules)
    if job.get("prover") == "prover9" and job.get("hint_given"):
        # given clauses that Prover9 selected because they match a hint: "given #3 (H,wt=17): 5 <clause>.  [para(...)]."
        hg = []
        for line in out.splitlines():
            if line.startswith("given #") and "(H," in line[:24]:
                body = line.split("): ", 1)[-1]
                body = body.split(" ", 1)[-1] if body[:1].isdigit() else body
                hg.append(body.split(".  [", 1)[0])
        rec["hint_given"] = hg[:400]
        rec["given"] = sum(1 for line in out.splitlines() if line.startswith("given #"))
    if job.get("prover") == "prover9" and st == "Theorem":
        k, e = out.find("============================== PROOF"), out.find("============================== end of proof")
        rec["proof"] = out[k:e] if k >= 0 else out[-60000:]
        return rec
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
