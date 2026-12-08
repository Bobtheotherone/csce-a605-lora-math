"""sweep_groups.py: semiregular search with NON-CYCLIC groups (agent-derived run driver, 2026-12-02).
  python3 runs9/semireg/sweep_groups.py WORKERS TIMEOUT
Same theories and outputs as sweep_all.py (records carry "group"); per-theory output <name>_groups.jsonl.
Resumable (decided instances, and timeouts with a limit >= TIMEOUT, are skipped)."""
import json
import multiprocessing as mp
import os
import sys

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import groups as G  # noqa: E402
import importlib.util  # noqa: E402

spec_ = importlib.util.spec_from_file_location("sweep_all", "runs9/semireg/sweep_all.py")
SA = importlib.util.module_from_spec(spec_)
spec_.loader.exec_module(SA)

D = "runs9/semireg"
GROUPS = ["C2xC2", "S3", "Q8", "D4", "C2xC4", "C2xC2xC2", "C3xC3", "D5", "A4", "Dic3", "D6", "C2xC6", "D7",
          "C4xC4", "C2xC2xC2xC2", "Q8xC2", "D8", "Dic4", "C2xC8", "D9", "C3xC6", "S3xC3", "D10", "Dic5", "F20",
          "C2xC10", "F21", "D11", "S4", "SL23", "D12", "Dic6", "C2xC2xC6", "A4xC2", "C2xC12", "C5xC5", "D13",
          "C3xC3xC3", "C3xC9", "D14", "D15"]
KMAX_BY_ORDER = lambda m: 3 if m <= 10 else (2 if m <= 20 else 1)


def done_keys(name, timeout):
    p = f"{D}/{name}_groups.jsonl"
    out = set()
    if os.path.exists(p):
        for line in open(p):
            r = json.loads(line)
            if r.get("status") in ("UNSAT", "SAT") or (r.get("status") == "TIMEOUT" and r.get("timeout_used", 0) >= timeout):
                out.add((r.get("group"), r["k"]))
    return out


def job(spec):
    r = SA.job(spec)
    r["group"] = spec["group"]
    return r


def main():
    W, TO = int(sys.argv[1]), int(sys.argv[2])
    specs = []
    for name, th, law, consts, nf in SA.THEORIES:
        dk = done_keys(name, TO)
        for g in GROUPS:
            m = G.order(g)
            for k in range(1, KMAX_BY_ORDER(m) + 1):
                if (g, k) in dk:
                    continue
                specs.append({"name": name, "theory": th, "law": law, "consts": consts, "nf": nf, "k": k, "m": m,
                              "extra": [], "timeout": TO, "group": g})
    specs.sort(key=lambda s: (s["nf"] + s["k"] * s["m"], s["k"], s["name"]))
    print(f"# {len(specs)} instances", flush=True)
    with mp.Pool(W, maxtasksperchild=1) as pool:
        for r in pool.imap_unordered(job, specs):
            name = r["name"]
            table = r.pop("table", None)
            r.pop("magma", None)
            with open(f"{D}/{name}_groups.jsonl", "a") as f:
                f.write(json.dumps(r) + "\n")
            print(json.dumps({x: r.get(x) for x in ("name", "group", "k", "m", "n", "status", "solve_s", "law_ok")}),
                  flush=True)
            if r.get("status") == "SAT":
                r["table"] = table
                bad_control = name == "E20911ss" and r["k"] == 1 and G.is_abelian(r["group"])
                tgt = "ALERT" if (r.get("law_ok") is False or bad_control) else "FOUND"
                with open(f"{D}/{tgt}.jsonl", "a") as f:
                    f.write(json.dumps(r) + "\n")


if __name__ == "__main__":
    main()
