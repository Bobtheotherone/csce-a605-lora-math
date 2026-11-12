#!/usr/bin/env python3
"""The ALPS construction-channel judge as an independent acceptor for the hunt's hits (user's instruction of
2026-11-12). Runs under WSL with the system python3 (standard library only) and the Linux build of Vampire 5.1.0:
  python3 tools/alps_judge.py <ALPS dir> <vampire> <jobs.json> <out.json> [timeout_s] [processes]
It imports ALPS's own judge/llm_construct.py UNCHANGED and calls its `parse_E` and `certify`:
  (A) Vampire proves the law from the proposed equations E, and
  (B) Vampire saturates E together with "two elements differ" (Satisfiable, complete strategy).
A job is {"id", "law" (diamond syntax), "candidates": [[name, [equations]], ...]}; candidates are tried in order.
Nothing here decides anything: `accepted` is ALPS's own `certified` flag."""
import json
import multiprocessing as mp
import os
import sys

alps, vbin, jobs_f, out_f = sys.argv[1:5]
timeout = int(sys.argv[5]) if len(sys.argv) > 5 else 30
procs = int(sys.argv[6]) if len(sys.argv) > 6 else 4
sys.path.insert(0, os.path.join(alps, "generator"))
sys.path.insert(0, os.path.join(alps, "judge"))
import llm_construct as J  # noqa: E402

CERTS = os.path.join(os.path.dirname(os.path.abspath(out_f)), "alps_certs")


def run(job):
    res = {"id": job["id"], "law": job["law"], "tries": []}
    for name, E in job["candidates"]:
        ok, why = J.parse_E(json.dumps({"E": E}, ensure_ascii=False))          # ALPS's own input validation
        if ok is None:
            res["tries"].append({"name": name, "rejected_by_parser": why})
            continue
        r = J.certify(job["law"], E, vbin, timeout, certdir=CERTS, tag=f"{job['id']}_{name}")
        res["tries"].append({"name": name, "n_equations": len(E), "certified": bool(r["certified"]), "corr_theorem": bool(r["corr_theorem"]),
                             "nonvac_satisfiable": bool(r["nonvac_satisfiable"]), "cert": r.get("cert")})
        if r["certified"]:
            break
    res["accepted"] = any(t.get("certified") for t in res["tries"])
    return res


if __name__ == "__main__":
    jobs = json.load(open(jobs_f, encoding="utf-8"))
    with mp.Pool(procs) as pool:
        out = pool.map(run, jobs, chunksize=1)
    json.dump({"vampire": vbin, "timeout_s": timeout, "results": out}, open(out_f, "w", encoding="utf-8"), ensure_ascii=False, indent=0)
    print(len(out), "hits judged;", sum(r["accepted"] for r in out), "accepted by the ALPS judge")
