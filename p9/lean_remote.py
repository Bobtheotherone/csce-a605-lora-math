"""p9.lean_remote: compile the lab's Lean files on a machine that has Lean (the user's cloud VM), from the workstation.

The UAA workstation may not install Lean.  The user's Google Cloud VM is theirs to install on, and this module drives
it over ssh with a dedicated key (~/.ssh/lean_gce_ed25519, authorised on the VM by the user).  Nothing but Lean source
files and their compiler output crosses the wire; the files state magma laws and contain no personal data.

  setup     install elan and the project's toolchain in the VM's HOME (no sudo), print machine facts
  push      copy the selected .lean files                 (rsync over ssh)
  run       compile them there, in parallel, with a time limit per file; resumable
  pull      fetch the outcomes and write runs9/discovery/lean_remote_results.json
  all       push + run + pull
  status    one line about the remote queue
A file COUNTS only if: Lean exits 0; its text has no sorry / admit / native_decide; every '#print axioms' line names
nothing beyond propext, Classical.choice, Quot.sound; and (finite-collapse files) the statement re-read by
p9.lean_batch9 is the law with the right conclusion and no extra hypothesis.

Host: environment variable LEAN_REMOTE (user@address) or the one line of runs9/lean_remote/host.txt.
  python -m p9.lean_remote setup
  python -m p9.lean_remote all --set core            core = fin + folded; also: expanded, mathlib, or a glob
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
KEY = Path.home() / ".ssh" / "lean_gce_ed25519"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
WORK = "lean_work"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BAD = ("sorry", "admit", "native_decide")

RUNNER = r"""#!/bin/bash
# lean_run.sh <files dir> <results dir> <seconds per file> <parallel jobs> [toolchain]
set -u
D="$1"; R="$2"; T="${3:-600}"; J="${4:-2}"; TC="${5:-}"
LEAN="$HOME/.elan/bin/lean"
mkdir -p "$R"
one() {
  f="$1"; b=$(basename "$f" .lean)
  h=$(sha256sum "$f" | cut -c1-64)
  if [ -s "$R/$b.status" ] && grep -q " $h\$" "$R/$b.status"; then return 0; fi
  s=$(date +%s%N)
  if [ -n "$TC" ]; then timeout "$T" "$LEAN" "+$TC" "$f" > "$R/$b.out" 2>&1; else timeout "$T" "$LEAN" "$f" > "$R/$b.out" 2>&1; fi
  code=$?
  ms=$(( ($(date +%s%N) - s) / 1000000 ))
  echo "$b $code $ms $h" > "$R/$b.status"
}
export -f one; export R T LEAN TC
find "$D" -maxdepth 1 -name '*.lean' | sort | xargs -P "$J" -I{} bash -c 'one "$@"' _ {}
echo "done $(ls "$R"/*.status 2>/dev/null | wc -l)"
"""


def host():
    h = os.environ.get("LEAN_REMOTE", "").strip()
    f = LAB / "runs9" / "lean_remote" / "host.txt"
    if not h and f.exists():
        h = f.read_text().strip()
    if not h:
        sys.exit("no remote host: set LEAN_REMOTE=user@address or write runs9/lean_remote/host.txt")
    return h


def ssh_base():
    # one shared, persistent connection for every call from this machine (sshd drops bursts of new connections)
    return ["ssh", "-i", str(KEY), "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=accept-new",
            "-o", "ConnectTimeout=20", "-o", "ServerAliveInterval=30",
            "-o", "ControlMaster=auto", "-o", f"ControlPath={Path.home()}/.ssh/cm-%r@%h-%p", "-o", "ControlPersist=1800"]


def ssh(cmd, timeout=120, check=False):
    r = subprocess.run(ssh_base() + [host(), cmd], capture_output=True, text=True, timeout=timeout)
    if check and r.returncode != 0:
        sys.exit(f"remote command failed ({r.returncode}): {cmd[:120]}\n{r.stderr[-800:]}")
    return r


def tar_push(paths, remote_dir, timeout=1800):
    """Copy files to remote_dir by tar over ssh (the VM has no rsync); files are grouped by their directory."""
    import collections
    by = collections.defaultdict(list)
    for p in paths:
        by[str(p.parent)].append(p.name)
    cmd = ["tar", "cf", "-"]
    for d, names in by.items():
        cmd += ["-C", d] + names
    prod = subprocess.Popen(cmd, stdout=subprocess.PIPE)
    r = subprocess.run(ssh_base() + [host(), f"mkdir -p {remote_dir} && tar xf - -C {remote_dir}"], stdin=prod.stdout,
                       capture_output=True, text=True, timeout=timeout)
    prod.wait()
    return r


def tar_pull(remote_dir, local_dir, timeout=1800):
    Path(local_dir).mkdir(parents=True, exist_ok=True)
    prod = subprocess.Popen(ssh_base() + [host(), f"cd {remote_dir} && tar cf - ."], stdout=subprocess.PIPE)
    r = subprocess.run(["tar", "xf", "-", "-C", str(local_dir)], stdin=prod.stdout, capture_output=True, text=True, timeout=timeout)
    prod.wait()
    return r


def rsync(args, timeout=600):
    e = " ".join(shlex.quote(z) for z in ssh_base())
    return subprocess.run(["rsync", "-az", "--timeout=60", "-e", e] + args, capture_output=True, text=True, timeout=timeout)


def select(which):
    """{set name: [paths]}; the set name is also the remote sub-directory."""
    fin = sorted((LAB / "runs9/fin/lean").glob("*.lean"))
    q = sorted((LAB / "runs9/qprover/lean").glob("*.lean"))
    sets = {
        "fin": [p for p in fin if "_mathlib" not in p.name],
        "folded": [p for p in q if "_mathlib" not in p.name and "_expanded" not in p.name],
        "expanded": [p for p in q if "_expanded" in p.name and p.stat().st_size < 3 * 2 ** 20],
        "mathlib": [p for p in q if "_mathlib" in p.name],
        "models": sorted((LAB / "runs9/discovery/lean_models_all").glob("*.lean")),
        "v4": sorted(p for p in (LAB / "runs9/qprover/lean4").glob("*.lean") if "_mathlib" not in p.name),
        "v4dev": sorted(p for p in (LAB / "runs9/qprover/lean4_dev").glob("*.lean") if "_mathlib" not in p.name),
        "v4hard": sorted(p for p in (LAB / "runs9/qprover/lean4_hard").glob("*.lean") if "_mathlib" not in p.name),
        "v5c": sorted(p for p in (LAB / "runs9/qprover/lean5_C").glob("*.lean") if "_mathlib" not in p.name),
    }
    if which == "core":
        return {k: sets[k] for k in ("fin", "folded")}
    if which in sets:
        return {which: sets[which]}
    if which == "everything":
        return {k: sets[k] for k in ("fin", "folded", "expanded")}
    ps = sorted(LAB.glob(which))
    if not ps:
        sys.exit(f"nothing matches {which}")
    return {"custom": ps}


def cmd_setup(a):
    r = ssh("echo ok; uname -sr; nproc; free -m | sed -n 2p; df -h ~ | tail -1; command -v curl wget python3 rsync git | tr '\\n' ' '", check=True)
    print(r.stdout.strip())
    inst = (f"if [ ! -x ~/.elan/bin/elan ]; then curl -sSf https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh || "
            f"wget -q https://elan.lean-lang.org/elan-init.sh -O /tmp/elan-init.sh; sh /tmp/elan-init.sh -y --default-toolchain {TOOLCHAIN}; fi; "
            f"~/.elan/bin/elan toolchain install {TOOLCHAIN} 2>&1 | tail -2; ~/.elan/bin/lean +{TOOLCHAIN} --version")
    r = ssh(inst, timeout=900)
    print((r.stdout + r.stderr).strip()[-1200:])
    ssh(f"mkdir -p ~/{WORK}", check=True)
    p = subprocess.run(ssh_base() + [host(), f"cat > ~/{WORK}/lean_run.sh && chmod +x ~/{WORK}/lean_run.sh"], input=RUNNER, text=True,
                       capture_output=True, timeout=60)
    print("runner installed" if p.returncode == 0 else "runner NOT installed: " + p.stderr[-300:])


def cmd_push(a):
    for name, ps in select(a.set).items():
        ssh(f"mkdir -p ~/{WORK}/{name}/files", check=True)
        r = tar_push(ps, f"{WORK}/{name}/files")
        print(f"push {name}: {len(ps)} files, exit {r.returncode} {r.stderr.strip()[-200:]}")


def cmd_run(a):
    for name in select(a.set):
        c = (f"cd ~/{WORK} && (nohup ./lean_run.sh {name}/files {name}/results {int(a.secs)} {int(a.jobs)} {TOOLCHAIN} "
             f"> {name}/run.log 2>&1 < /dev/null &)")
        ssh(c, check=True)
        print(f"started {name}: {a.jobs} jobs, {int(a.secs)} s per file")


def cmd_status(a):
    for name in select(a.set):
        r = ssh(f"cd ~/{WORK}/{name} 2>/dev/null && echo files $(ls files/*.lean | wc -l) done $(ls results/*.status 2>/dev/null | wc -l) "
                f"ok $(cat results/*.status 2>/dev/null | awk '$2==0' | wc -l) running $(pgrep -fc 'bin/lean ' || true); tail -1 run.log 2>/dev/null")
        print(name, "|", r.stdout.strip().replace("\n", " | "))


def cmd_pull(a):
    out = {}
    res_file = LAB / "runs9" / "discovery" / "lean_remote_results.json"
    if res_file.exists():
        out = {r["file"]: r for r in json.loads(res_file.read_text())["files"]}
    try:
        dry = {r["file"]: r for r in json.loads((LAB / "runs9/discovery/lean_results.json").read_text())["files"]}
    except Exception:                                    # noqa: BLE001
        dry = {}
    ver = ssh(f"~/.elan/bin/lean +{TOOLCHAIN} --version").stdout.strip()
    for name, ps in select(a.set).items():
        loc = LAB / "runs9" / "lean_remote" / name
        loc.mkdir(parents=True, exist_ok=True)
        r = tar_pull(f"{WORK}/{name}/results", loc)
        if r.returncode != 0:
            print(f"pull {name}: exit {r.returncode} {r.stderr.strip()[-200:]}")
            continue
        for p in ps:
            b = p.name[:-5]
            st = loc / f"{b}.status"
            if not st.exists():
                continue
            _, code, ms, h = st.read_text().split()
            src = p.read_text(encoding="utf-8")
            local_h = hashlib.sha256(p.read_bytes()).hexdigest()
            txt = (loc / f"{b}.out").read_text(encoding="utf-8", errors="replace") if (loc / f"{b}.out").exists() else ""
            ax_lines = [l.strip() for l in txt.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
            axioms = sorted({z.strip() for l in ax_lines if "depends on axioms" in l for z in l.split("[", 1)[1].rstrip("]").split(",")})
            rel = str(p.relative_to(LAB))
            d = dry.get(rel, {})
            rec = {"file": rel, "id": p.name.split(".")[0].split("_")[0], "set": name, "sha256": local_h, "same_file_compiled": h == local_h,
                   "exit_code": int(code), "seconds": round(int(ms) / 1000, 1), "axiom_lines": ax_lines, "axioms": axioms,
                   "forbidden_words": [w for w in BAD if re.search(r"\b" + w + r"\b", src)],
                   "errors": [l.strip()[:240] for l in txt.splitlines() if "error" in l][:4],
                   "statement_ok": bool(d.get("statement_is_the_law") and d.get("conclusion_ok") and not d.get("extra_hypotheses")) if d else None,
                   "lean": ver}
            rec["compiled"] = bool(rec["exit_code"] == 0 and rec["same_file_compiled"] and not rec["forbidden_words"] and not rec["errors"]
                                   and ax_lines and set(axioms) <= ALLOWED_AXIOMS)
            rec["verified"] = bool(rec["compiled"] and rec["statement_ok"] is not False)
            out[rel] = rec
    rows = sorted(out.values(), key=lambda r: r["file"])
    res_file.write_text(json.dumps({"written": time.strftime("%Y-%m-%d %H:%M:%S"), "toolchain": TOOLCHAIN, "files": rows}, indent=1), encoding="utf-8")
    by = {}
    for r in rows:
        by.setdefault(r["set"], []).append(r)
    for name, rs in sorted(by.items()):
        ok = [r for r in rs if r["compiled"]]
        print(f"{name:9} files {len(rs):4d} | compiled, axioms within the three standard ones {len(ok):4d} | failed {len(rs) - len(ok):4d} "
              f"| timeouts (exit 124) {sum(1 for r in rs if r['exit_code'] == 124)} | laws {len({r['id'] for r in ok})}")
    bad = [r for r in rows if not r["compiled"]]
    for r in bad[:a.show]:
        print("  FAILED", r["file"].split("/")[-1], "exit", r["exit_code"], "|", (r["errors"] or [""])[0][:200])
    print(f"wrote {res_file.relative_to(LAB)}")


def cmd_all(a):
    cmd_push(a)
    cmd_run(a)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.lean_remote")
    ap.add_argument("cmd", choices=["setup", "push", "run", "pull", "status", "all"])
    ap.add_argument("--set", default="core")
    ap.add_argument("--secs", type=float, default=900.0)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--show", type=int, default=12)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
