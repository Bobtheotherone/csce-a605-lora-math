"""Run a chain of <= 4 bursts sequentially, each in a fresh process; print one summary line per burst."""
import os
import subprocess
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
PY = sys.executable
env = dict(os.environ, PYTHONWARNINGS="ignore", TRANSFORMERS_VERBOSITY="error", HF_HUB_DISABLE_PROGRESS_BARS="1",
           TQDM_DISABLE="1")
ids = sys.argv[1:]
assert len(ids) <= 4, "chains are at most 4 bursts"
for bid in ids:
    t = time.time()
    p = subprocess.run([PY, "-m", "src.burst", f"bursts/specs/{bid}.json"], cwd=LAB, env=env,
                       capture_output=True, text=True)
    lines = [l for l in p.stdout.splitlines() if l.strip()]
    if p.returncode != 0:
        err = [l for l in p.stderr.splitlines() if l.strip() and "Loading weights" not in l]
        print(f"{bid} FAILED rc={p.returncode} ({time.time() - t:.0f}s wall)\n" + "\n".join(err[-15:]), flush=True)
        break
    print((lines[-1] if lines else f"{bid}: no output") + f" | wall {time.time() - t:.0f}s "
          f"@{time.strftime('%H:%M:%S')}", flush=True)
