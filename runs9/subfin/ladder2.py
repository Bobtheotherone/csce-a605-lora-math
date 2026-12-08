"""runs9/subfin/ladder2.py (2026-12-03 10:5x): ONE subvariety {T, E'} per process (ladder.py ran them in sequence,
so one hard size blocked the rest).  Starts at N0 = (bound of T alone) + 1: no model of T of size < N0 exists, so the
gen1sat 1-generation lemma holds inside the subvariety.  Stops at the first size that is not UNSAT (SAT -> ALERT)
or that runs past BUDGET seconds.
  python ladder2.py TAG N0 NMAX BUDGET WORKERS"""
import json, os, subprocess, sys, time
LAB = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab"
PY = "/home/<user>/Documents/LoRA_project/LoRA/venv/bin/python"
GEN = os.path.join(LAB, "runs9/gen1/gen1sat_v6.py")
OUT = os.path.join(LAB, "runs9/subfin")
F23357 = ["--noidem", "--noleftfix", "--norightfix", "--rownotsurj", "--gen-sqper", "--proj"]
F23337 = ["--gen-nonidem", "--f23337", "--proj"]
F17260 = ["--noidem", "--e17260p", "--gen-sqper", "--proj"]
SUBS = {"c": ("x = ((y*x)*y)*(x*(y*z))", F23357, "x = (x*x)*(x*x)"),
        "a": ("x = ((y*x)*x)*(z*(x*z))", F23337, "x = (x*x)*(x*x)"),
        "d": ("x = (y*x)*(z*(x*(z*z)))", F17260, "x = x*((x*x)*x)")}
tag, n0, nmax, budget, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
law, flags, ep = SUBS[tag]
log = open(os.path.join(OUT, f"ladder2_{tag}.log"), "a")


def say(msg):
    log.write(time.strftime("%H:%M:%S ") + msg + "\n")
    log.flush()


say(f"start {tag} T={law} E'={ep} n0={n0} nmax={nmax} budget={budget} W={W}")
for n in range(n0, nmax + 1):
    out = os.path.join(OUT, f"lad2_{tag}_n{n}.jsonl")
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={4 * W + 4}G", "-p", "MemorySwapMax=0",
           "nice", "-n", "19", "timeout", str(int(budget) + 300), PY, "-u", GEN, "run", "--law", law, "--n", str(n),
           *flags, "--extra", ep, "--workers", str(W), "--depth", "8", "--secs", str(int(budget)),
           "--memgb", "3.0", "--out", out]
    t0 = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    last = [l for l in r.stdout.splitlines() if l.startswith("{")]
    status, cs = None, None
    if last:
        try:
            d = json.loads(last[-1])
            status, cs = d.get("status"), d.get("cube_secs")
        except json.JSONDecodeError:
            pass
    say(f"{tag} n={n} status={status} wall={dt:.0f}s cube_secs={cs} rc={r.returncode}")
    if status == "SAT":
        say(f"ALERT {tag} n={n}: SAT (candidate) -> {out}")
        break
    if status != "UNSAT" or dt > budget:
        say(f"stop {tag} at n={n} (status {status}, {dt:.0f}s)")
        break
say("done")
