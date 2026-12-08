"""p9.vmrun: run first-order problems on the cloud VM, resource-safe, with detached jobs.

The workstation may not install provers; the VM has Vampire 5.1.2, Twee 2.6.1, E 3.0 (~/atp; memory note
lean-cloud-vm).  Jobs run DETACHED on the VM under a slot lock (at most SLOTS at once across all callers), each with an
address-space limit, a wall-clock limit and low priority.  One ssh connection per call, never many at once (sshd drops
parallel connection storms).

  python -m p9.vmrun submit --prover twee|vampire|eprover|vfmb --secs 600 --tag NAME problem.p [--mem-gb 6]
  python -m p9.vmrun wait --tag NAME [--prover twee] [--max-wait 1800]   block until the job ends, print its answer
  python -m p9.vmrun collect [--prefix NAME]        statuses of finished/running jobs (one line each)
  python -m p9.vmrun show --tag NAME --prover twee [--lines 300]          print a finished job's output
  python -m p9.vmrun run ...same options as submit...                      submit + wait (convenience)
  python -m p9.vmrun status                          load and running provers on the VM
Outputs are copied to runs9/vmrun/<tag>.<prover>.out.
Human-written machinery (rule A1 provenance): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import time
from pathlib import Path

from p9 import lean_remote as LR

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "vmrun"
SLOTS = 14

JOB = r"""#!/bin/bash
set +u
. ~/atp/env.sh
P="$1"; T="$2"; MEMKB="$3"; TAG="$4"
f=~/vmrun/jobs/$TAG.p
o=~/vmrun/jobs/$TAG.$P.out
d=~/vmrun/jobs/$TAG.$P.done
mkdir -p ~/vmrun/lock
while true; do
  for s in $(seq 1 __SLOTS__); do
    exec 9>~/vmrun/lock/slot$s
    if flock -n 9; then
      echo "started $(date +%s) slot $s" > ~/vmrun/jobs/$TAG.$P.started
      ( ulimit -v "$MEMKB"
        case "$P" in
          vampire) nice -n 5 timeout $((T + 15)) vampire --mode casc --cores 1 -t ${T}s "$f" ;;
          vfmb)    nice -n 5 timeout $((T + 15)) vampire -sa fmb -t ${T}s "$f" ;;
          eprover) nice -n 5 timeout $((T + 15)) eprover --auto-schedule --cpu-limit=$T -s --proof-object "$f" ;;
          twee)    nice -n 5 timeout $T twee "$f" ;;
        esac ) > "$o" 2>&1
      echo "$? $(date +%s)" > "$d"
      exit 0
    fi
    exec 9>&-
  done
  sleep 3
done
"""


def _host():
    """VMRUN_HOST (user@address) selects another VM (e.g. the second VM of the night); default: lean_remote.host()."""
    import os
    return os.environ.get("VMRUN_HOST") or LR.host()


def _ssh(cmd, inp=None, timeout=120):
    for attempt in range(6):
        r = subprocess.run(LR.ssh_base() + [_host(), cmd], input=inp, capture_output=True, text=True, timeout=timeout)
        if "Connection reset" in r.stderr or "kex_exchange" in r.stderr or r.returncode == 255:
            time.sleep(3 + 4 * attempt)
            continue
        return r
    return r


def clean(tag):
    return re.sub(r"[^A-Za-z0-9_.-]", "_", tag)


def submit(text, prover, secs, tag, mem_gb=6.0):
    tag = clean(tag)
    import os
    job = JOB.replace("__SLOTS__", str(int(os.environ.get("VMRUN_SLOTS", SLOTS))))
    cmd = (f"mkdir -p ~/vmrun/jobs && cat > ~/vmrun/job.sh.tmp && mv ~/vmrun/job.sh.tmp ~/vmrun/job.sh && chmod +x ~/vmrun/job.sh")
    _ssh(cmd, inp=job)
    r = _ssh(f"rm -f ~/vmrun/jobs/{tag}.{prover}.done ~/vmrun/jobs/{tag}.{prover}.out ~/vmrun/jobs/{tag}.{prover}.started; "
             f"cat > ~/vmrun/jobs/{tag}.p && (nohup ~/vmrun/job.sh {prover} {int(secs)} {int(mem_gb * 2 ** 20)} {tag} > /dev/null 2>&1 < /dev/null &) ; echo SUBMITTED",
             inp=text)
    return "SUBMITTED" in r.stdout


def parse(out):
    m = re.search(r"SZS status (\w+)", out) or re.search(r"RESULT: (\w+)", out)
    return m.group(1) if m else "Unknown"


def fetch(tag, prover):
    tag = clean(tag)
    r = _ssh(f"cat ~/vmrun/jobs/{tag}.{prover}.done 2>/dev/null && cat ~/vmrun/jobs/{tag}.{prover}.out")
    if not r.stdout.strip():
        return None
    first, _, rest = r.stdout.partition("\n")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"{tag}.{prover}.out").write_text(rest)
    code = first.split()[0]
    st = parse(rest)
    if st == "Unknown" and code == "124":
        st = "Timeout"
    return st, rest


def cmd_submit(a):
    ok = submit(Path(a.problem).read_text(), a.prover, a.secs, a.tag or Path(a.problem).stem, a.mem_gb)
    print("submitted" if ok else "SUBMIT FAILED", clean(a.tag or Path(a.problem).stem), a.prover, int(a.secs), "s")


def cmd_wait(a):
    t0 = time.time()
    while time.time() - t0 < a.max_wait:
        got = fetch(a.tag, a.prover)
        if got:
            st, out = got
            print(f"STATUS {st}  ({a.prover}, tag {clean(a.tag)}; saved runs9/vmrun/{clean(a.tag)}.{a.prover}.out)")
            keep = [l for l in out.splitlines() if not l.startswith("% WARNING")]
            print("\n".join(keep[:a.lines]))
            return
        time.sleep(min(60, 10 + (time.time() - t0) / 10))
    print(f"STILL RUNNING after {a.max_wait} s (tag {clean(a.tag)}); use: python -m p9.vmrun wait --tag {clean(a.tag)} --prover {a.prover}")


def cmd_run(a):
    cmd_submit(a)
    a.max_wait = a.secs + 3600
    cmd_wait(a)


def cmd_collect(a):
    pre = clean(a.prefix or "")
    r = _ssh(f"cd ~/vmrun/jobs 2>/dev/null && for f in {pre}*.p; do b=${{f%.p}}; for P in twee vampire eprover vfmb; do "
             f"if [ -f $b.$P.done ]; then echo \"$b $P DONE $(head -1 $b.$P.done | cut -d' ' -f1) $(grep -o -m1 'SZS status [A-Za-z]*\\|RESULT: [A-Za-z]*' $b.$P.out | awk '{{print $NF}}')\"; "
             f"elif [ -f $b.$P.started ]; then echo \"$b $P RUNNING\"; elif pgrep -f \"job.sh $P [0-9]* [0-9]* $b\\$\" >/dev/null; then echo \"$b $P QUEUED\"; fi; done; done")
    print(r.stdout.strip() or "(no jobs)")


def cmd_show(a):
    got = fetch(a.tag, a.prover)
    if not got:
        print("not finished")
        return
    st, out = got
    print("STATUS", st)
    print("\n".join([l for l in out.splitlines() if not l.startswith("% WARNING")][:a.lines]))


def cmd_status(a):
    r = _ssh("uptime; free -g | sed -n 2p; echo running: $(pgrep -fc 'vampire|twee|eprover'); ls ~/vmrun/jobs/*.started 2>/dev/null | wc -l")
    print(r.stdout)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.vmrun")
    ap.add_argument("cmd", choices=["submit", "wait", "run", "collect", "show", "status"])
    ap.add_argument("problem", nargs="?")
    ap.add_argument("--prover", default="twee", choices=["twee", "vampire", "eprover", "vfmb"])
    ap.add_argument("--secs", type=float, default=600)
    ap.add_argument("--tag", default=None)
    ap.add_argument("--prefix", default="")
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.5)
    ap.add_argument("--max-wait", dest="max_wait", type=float, default=1800)
    ap.add_argument("--lines", type=int, default=300)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
