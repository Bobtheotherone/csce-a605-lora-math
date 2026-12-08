"""runs9/subfin/ladder.py (2026-12-03): smallest-model ladders for SUBVARIETIES {T, E'} of the finite-side laws, where
E' is one of the only order-<=3 identities that Prover9 does not collapse in 3 s (filter_o3.jsonl).  A finite model of
{T, E'} is a finite model of T (tier-5 candidate).  Interleaved by size; each subvariety starts at n = 4 so that the
gen1sat 1-generation lemma holds inside the subvariety (every smaller size UNSAT first).  A subvariety stops at its
first size that is not UNSAT (SAT -> candidate; OPEN -> budget) or when a size exceeds BUDGET seconds.
  python ladder.py NMAX BUDGET WORKERS"""
import json, os, subprocess, sys, time
LAB = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab"
PY = "/home/<user>/Documents/LoRA_project/LoRA/venv/bin/python"
GEN = os.path.join(LAB, "runs9/gen1/gen1sat_v6.py")
OUT = os.path.join(LAB, "runs9/subfin")
F23357 = ["--noidem", "--noleftfix", "--norightfix", "--rownotsurj", "--gen-sqper", "--proj"]
F23337 = ["--gen-nonidem", "--f23337", "--proj"]
F17260 = ["--noidem", "--e17260p", "--gen-sqper", "--proj"]
SUBS = [("c", "x = ((y*x)*y)*(x*(y*z))", F23357, "x = (x*x)*(x*x)"),
        ("a", "x = ((y*x)*x)*(z*(x*z))", F23337, "x = (x*x)*(x*x)"),
        ("b", "x = ((y*x)*x)*(z*(x*z))", F23337, "x*x = y*y"),
        ("d", "x = (y*x)*(z*(x*(z*z)))", F17260, "x = x*((x*x)*x)")]
nmax, budget, W = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
alive = {s[0]: True for s in SUBS}
log = open(os.path.join(OUT, "ladder.log"), "a")


def say(msg):
    log.write(time.strftime("%H:%M:%S ") + msg + "\n")
    log.flush()


for n in range(4, nmax + 1):
    for tag, law, flags, ep in SUBS:
        if not alive[tag]:
            continue
        out = os.path.join(OUT, f"lad_{tag}_n{n}.jsonl")
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=14G", "-p", "MemorySwapMax=0",
               "nice", "-n", "19", "timeout", str(int(budget) + 120), PY, "-u", GEN, "run", "--law", law, "--n", str(n),
               *flags, "--extra", ep, "--workers", str(W), "--depth", "8", "--secs", str(int(budget)),
               "--memgb", "3.0", "--out", out]
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True)
        dt = time.time() - t0
        last = [l for l in r.stdout.splitlines() if l.startswith("{")]
        status = None
        if last:
            try:
                status = json.loads(last[-1]).get("status")
            except json.JSONDecodeError:
                pass
        say(f"{tag} n={n} E'={ep} status={status} wall={dt:.0f}s rc={r.returncode} {last[-1][:160] if last else r.stdout[-200:]}")
        if status == "SAT":
            say(f"ALERT {tag} n={n}: SAT (candidate) -> see {out}")
            alive[tag] = False
        elif status != "UNSAT" or dt > budget:
            alive[tag] = False
            say(f"stop {tag} at n={n} (status {status}, {dt:.0f}s)")
    if not any(alive.values()):
        break
say("ladder done")
