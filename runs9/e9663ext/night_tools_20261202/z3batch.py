"""Run z3 (via tptp2z3) on a list of TPTP problems, one at a time, within a wall-clock budget; append results to a TSV
(name, result, seconds).  Skips names already in the TSV.  Agent-derived tool, 2026-12-02 (clock ~09:22).
  python z3batch.py DIR INDEX OUT_TSV PER_PROBLEM_S BUDGET_S
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tptp2z3 as T

d, idx, out, per, budget = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), float(sys.argv[5])
done = set()
if os.path.exists(out):
    done = {l.split("\t")[0] for l in open(out) if l.strip()}
names = [l.strip() for l in open(idx) if l.strip() and l.strip() not in done]
t0 = time.time()
n = 0
for nm in names:
    if time.time() - t0 + per > budget:
        break
    try:
        r, dt, used = T.prove(os.path.join(d, nm + ".p"), per)
    except Exception as e:  # noqa: BLE001
        r, dt = "error:" + type(e).__name__, 0.0
    with open(out, "a") as fh:
        fh.write(f"{nm}\t{r}\t{dt:.1f}\n")
    n += 1
    print(nm, r, f"{dt:.1f}", flush=True)
print(f"BATCH {n} problems in {time.time() - t0:.0f} s; remaining {len(names) - n}", flush=True)
