"""Box run 11 package builder (role D2, 2026-11-20).  Everything the box needs, built on the laptop from stored files:

  masksets  certified-valid mask sets of NON-target development laws (every mask of both orientations through the
            exact checker, each under a time limit; resumable) -> runs8/swarm/D2/masksets_<src>.jsonl
  rows      training rows of the one-pass mask LoRA (non-held-out laws only) and the held-out known-answer eval set
            -> runs8/swarm/D2/pkg/rows_mask.json, pkg/eval11.json
  targets   the frozen run-11 target order: ALPS hard tier first (admissible: an acceptance is an Austin candidate),
            then ALPS-OPEN; laws with a checker-accepted program on record are left out -> pkg/targets11.json
  devtargets  development laws in the targets format, for the stub dry run -> runs8/swarm/D2/dry/targets_dev.json
  pack      runs8/swarm/D2/run11_pkg.tgz (code + data, MANIFEST.sha256 inside) and the commands to paste
  commands  print the exact install and run commands

Rules kept here: development material is firewalled (p8.common.firewall_keys(), plus every ALPS AUSTIN_PROVEN class);
training rows never contain a held-out law (sha256(str(class_key))[0] in '0123'); nothing is read from the
Trace-Tree quarantine or from ALPS answer fields; target laws are only listed (texts and ids), never studied.
  python -m tools.pack_run11 masksets --src dev7 --n 300 --workers 2
  python -m tools.pack_run11 rows
  python -m tools.pack_run11 targets
  python -m tools.pack_run11 pack
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import multiprocessing as mp
import random
import sys
import tarfile
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, dual, show_law, class_key
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import strix_q36 as Q

LAB = K.LAB
OUT = LAB / "runs8" / "swarm" / "D2"
PKG = OUT / "pkg"
BOX = "user@<box>"


def ck(law_text: str) -> str:
    return str(class_key(parse_law(law_text)))


def alps_austin_keys() -> set:
    st = json.loads((LAB / "runs8/alps_status.json").read_text())
    return {ck(r["law"]) for r in st["rows"] if r["status"] == "AUSTIN_PROVEN"}


ALPS_BAD = ("OPEN", "NO_FINITE_MODEL", "AUSTIN_PROVEN", "SATISFIABLE_ONLY")     # E2's exclusion statuses (p8/attrib10.py)


def _set_keys(path: str) -> set:
    d = json.loads((LAB / path).read_text())["laws"]
    return {ck(t.replace("◇", "*")) for t in (d.values() if isinstance(d, dict) else d)}


def forbidden_keys() -> set:
    """every class development must not touch (2026-11-20, after the restart): p8.common.firewall_keys() (the frozen
    open list, the listed order-five laws, the ladder units), every ALPS class with status OPEN, NO_FINITE_MODEL,
    AUSTIN_PROVEN or SATISFIABLE_ONLY, and the swarm's O and hard-tier sets.  (The 14:44 rows file held 7 ALPS-OPEN
    classes, two of them O entries, and 1 SATISFIABLE_ONLY class: runs8/swarm/D2/dev_overlap_detail.txt.)"""
    st = json.loads((LAB / "runs8/alps_status.json").read_text())
    bad = {str(k) for k in K.firewall_keys()}
    bad |= {ck(r["law"]) for r in st["rows"] if r["status"] in ALPS_BAD}
    bad |= _set_keys("runs8/sets/open_all.json") | _set_keys("runs8/sets/hard_all.json")
    return bad


def dev_sources(src: str) -> list:
    """[(law_text, src)] in a fixed order"""
    if src == "rows":
        rows = json.loads((LAB / "runs8/clause/rows_clause.json").read_text())
        laws = sorted({r["law"] for r in rows})
    elif src == "dev7":
        laws = [t for _, t in K.dev_laws("train", ("HARD",))]
    elif src == "pool8":
        laws = [r["law"] for r in json.loads((LAB / "runs8/repair/pool8_train.json").read_text())]
    else:
        raise SystemExit(f"unknown source {src}")
    laws = list(dict.fromkeys(laws))
    random.Random(f"run11|{src}").shuffle(laws)
    return [(t, src) for t in laws]


def _maskset_job(args):
    law, src, check_secs, law_secs, low = args
    if low:
        K.low_priority()
    t0 = time.time()
    rec = {"law": law, "src": src, "key_sha": hashlib.sha256(ck(law).encode()).hexdigest()[:16], "heldout": Q.heldout(law)}
    for o in ("L", "D"):
        LL = Q.oriented(law, o)
        n = Q.nbits(LL)
        rec["n"] = n
        seq, _ = Q.sym_order(n)
        side = {"valid": [], "timeout": [], "branches": 0, "checked": 0, "secs": 0.0, "complete": True}
        for bits in seq:
            if time.time() - t0 > law_secs:
                side["complete"] = False
                break
            r = Q.check_mask(law, o, bits, secs=check_secs, semantic=0)
            side["checked"] += 1
            side["secs"] = round(side["secs"] + r.get("secs", 0.0), 3)
            if r["verdict"] == "valid":
                side["valid"].append(bits)
            elif r["verdict"] == "timeout":
                side["timeout"].append(bits)
                side["complete"] = False
            elif r["verdict"] == "branches":
                side["branches"] += 1
        rec[o] = side
    rec["secs"] = round(time.time() - t0, 2)
    return rec


def cmd_masksets(a):
    if not K.on_ac():
        print("on battery: not starting")
        return 2
    if a.low_priority:
        K.low_priority()
    bad = forbidden_keys()
    out = OUT / f"masksets_{a.src}.jsonl"
    OUT.mkdir(parents=True, exist_ok=True)
    done = {json.loads(l)["law"] for l in out.read_text().splitlines() if l.strip()} if out.exists() else set()
    laws = [(t, s) for t, s in dev_sources(a.src) if ck(t) not in bad and D.x_ok(parse_law(t))]
    todo = [(t, s, a.check_secs, a.law_secs, a.low_priority) for t, s in laws[:a.n] if t not in done]
    prov = {"cmd": "masksets", "src": a.src, "n": a.n, "check_secs": a.check_secs, "law_secs": a.law_secs, "workers": a.workers,
            "checker": "protected/phase6/clause6.py check_law, max_branches 20000",
            "time_limit": "CPU seconds per mask (p8.strix_q36.TimeLimit); law_secs is wall-clock per law",
            "started": Q.now(), "pool_after_firewall": len(laws), "todo": len(todo), "already": len(done)}
    (OUT / f"masksets_{a.src}.prov.json").write_text(json.dumps(prov, indent=1))
    print(f"{Q.now()} masksets {a.src}: {len(todo)} laws to do ({len(done)} on file; pool {len(laws)} after the firewall)", flush=True)
    t0 = time.time()
    with mp.get_context("spawn").Pool(a.workers) as pool, out.open("a", encoding="utf-8") as fh:
        for i, r in enumerate(pool.imap_unordered(_maskset_job, todo)):
            fh.write(json.dumps(r) + "\n")
            fh.flush()
            if (i + 1) % 10 == 0 or i + 1 == len(todo):
                print(f"{Q.now()} {i + 1}/{len(todo)} laws, {time.time() - t0:.0f} s", flush=True)
            if not K.on_ac():
                print("on battery: stopping (resumable)")
                pool.terminate()
                return 2
            if a.max_secs and time.time() - t0 > a.max_secs:
                print(f"time box {a.max_secs} s reached (resumable)")
                pool.terminate()
                break
    return 0


E1_DIR = LAB / "runs8" / "swarm" / "E1"


def from_e1(r: dict, fname: str):
    """one record of E1's validsets (p8/maskranker.py: checks['o:bits'] = [1 valid | 0 rejected | -1 timeout, secs])
    in this module's format; None if the record does not cover every mask"""
    n = r["n"]
    out = {"law": r["law"], "src": f"E1:{fname}:{r.get('status', '')}", "n": n, "heldout": Q.heldout(r["law"]),
           "mb": r.get("mb"), "cpu_limit": r.get("cpu_limit")}
    if "held_out" in r and bool(r["held_out"]) != out["heldout"]:
        raise SystemExit(f"E1's held-out flag disagrees with the HELD-OUT RULE for {r['law']}")
    if n != Q.nbits(parse_law(r["law"])):
        raise SystemExit(f"E1's n disagrees for {r['law']}")
    for o in ("L", "D"):
        seq, _ = Q.sym_order(n)
        side = {"valid": [], "timeout": [], "branches": 0, "checked": 0, "complete": True}
        for bits in seq:
            v = r["checks"].get(f"{o}:{bits}")
            if v is None:
                side["complete"] = False
                continue
            side["checked"] += 1
            if v[0] == 1:
                side["valid"].append(bits)
            elif v[0] == -1:
                side["timeout"].append(bits)
                side["complete"] = False
        out[o] = side
    return out


def load_masksets(with_e1: bool = True) -> tuple:
    """(records, sources): this role's masksets_*.jsonl first, then E1's validsets records for other classes"""
    recs, src = {}, {}
    for f in sorted(OUT.glob("masksets_*.jsonl")):
        src[str(f.relative_to(LAB))] = K.sha_file(f)
        for l in f.read_text().splitlines():
            if l.strip():
                r = json.loads(l)
                recs.setdefault(ck(r["law"]), r)          # one law per duality class
    if with_e1 and E1_DIR.exists():
        for f in sorted(E1_DIR.glob("validsets_*.jsonl")):
            src[str(f.relative_to(LAB))] = K.sha_file(f)
            for l in f.read_text().splitlines():
                if not l.strip():
                    continue
                try:
                    r = json.loads(l)
                except json.JSONDecodeError:                # a line being written right now
                    continue
                if "checks" not in r or "law" not in r:
                    continue
                k = ck(r["law"])
                if k in recs:
                    continue
                x = from_e1(r, f.name)
                if x is not None:
                    recs[k] = x
    return list(recs.values()), src


def cmd_rows(a):
    bad = forbidden_keys()
    recs, sources = load_masksets(not a.no_e1)
    rows, ev, stats = [], [], {"laws": len(recs), "firewalled": 0, "heldout": 0, "train_laws": 0, "rows": 0,
                                "eval_laws": 0, "no_valid": 0, "eval_incomplete": 0,
                                "laws_by_source": {}}
    for r in recs:
        s_ = r["src"].split(":")[0] if r["src"].startswith("E1") else r["src"]
        stats["laws_by_source"][s_] = stats["laws_by_source"].get(s_, 0) + 1
        if ck(r["law"]) in bad:
            stats["firewalled"] += 1
            continue
        if Q.heldout(r["law"]) != r["heldout"]:
            raise SystemExit(f"held-out flag disagrees for {r['law']}")
        nv = len(r["L"]["valid"]) + len(r["D"]["valid"])
        if nv == 0:
            stats["no_valid"] += 1
        if r["heldout"]:
            stats["heldout"] += 1
            complete = r["L"]["complete"] and r["D"]["complete"] and r.get("mb", 20000) in (None, 20000)
            if nv and complete:
                ev.append({"law": r["law"], "n": r["n"], "valid": {"L": r["L"]["valid"], "D": r["D"]["valid"]},
                           "src": r["src"], "checked": r["L"]["checked"] + r["D"]["checked"]})
            elif nv:
                stats["eval_incomplete"] += 1
            continue
        used = False
        for o in ("L", "D"):
            vs = r[o]["valid"]
            if not vs:
                continue
            LL = Q.oriented(r["law"], o)
            n = Q.nbits(LL)
            marg = [round(sum(1 for b in vs if b[i] == "1") / len(vs), 4) for i in range(n)]
            rows.append({"law": show_law(LL), "o_of_source": o, "source_law": r["law"], "n": n, "marg": marg,
                         "valid": vs, "n_valid": len(vs), "complete": r[o]["complete"], "src": r["src"], "w": 1.0})
            used = True
        stats["train_laws"] += used
    assert not any(Q.heldout(x["law"]) for x in rows), "a held-out law reached the training rows"
    random.Random("run11|rows").shuffle(rows)
    random.Random("run11|eval").shuffle(ev)
    stats["rows"] = len(rows)
    stats["eval_laws"] = len(ev)
    stats["rows_by_n"] = {n: sum(1 for x in rows if x["n"] == n) for n in sorted({x["n"] for x in rows})}
    stats["eval_by_n"] = {n: sum(1 for x in ev if x["n"] == n) for n in sorted({x["n"] for x in ev})}
    PKG.mkdir(parents=True, exist_ok=True)
    meta = {"written": Q.now(), "rule": "certified-valid masks (clause6.check_law accepted) of non-target development laws; "
            "soft targets = share of valid masks containing each node; no held-out law", "stats": stats,
            "sources_sha256": sources}
    (PKG / "rows_mask.json").write_text(json.dumps({"meta": meta, "rows": rows}))
    (PKG / "eval11.json").write_text(json.dumps({"meta": {"written": Q.now(), "rule": "held-out development laws (HELD-OUT "
                                     "RULE) whose two orientations were checked completely (no timeout)"}, "laws": ev}))
    print(json.dumps(stats, indent=1))
    return 0


def cmd_targets(a):
    ol = K.open_list()
    ent = {e["id"]: e["law"] for e in ol["entries"]}
    acc = set()
    sw = {}
    for l in (LAB / "runs8/sweep/clause.jsonl").read_text().splitlines():
        r = json.loads(l)
        sw[r["id"]] = r
        if r.get("accepted"):
            acc.add(r["id"])
    for f in ("runs8/sweep/budget_probe.jsonl", "runs8/clause/open_probe.jsonl", "runs8/clause/r10_s0_vet.jsonl"):
        p = LAB / f
        if p.exists():
            for l in p.read_text().splitlines():
                r = json.loads(l)
                if r.get("accepted") or "check_law" in r:
                    acc.add(r["id"].split(":")[-1])
    groups = {"H-exhausted": [], "H-capped": [], "H-unswept": []}
    for i, law in sorted(ent.items()):
        if not i.startswith("H") or i in acc:
            continue
        if not D.x_ok(parse_law(law)):
            continue
        r = sw.get(i)
        if r is None:
            groups["H-unswept"].append(i)
        elif r.get("killed") or r.get("timeout"):
            groups["H-capped"].append(i)
        else:
            groups["H-exhausted"].append(i)
    old = json.loads((LAB / "runs8/clause/targets.json").read_text())
    opens = [(x["id"].split(":")[1], x["law"]) for x in old if x["id"].startswith("open_all:")]
    o_ids = [(i, law) for i, law in opens if i not in acc]
    laws = []
    for g in ("H-exhausted", "H-capped", "H-unswept"):
        ids = groups[g]
        random.Random(f"run11|{g}").shuffle(ids)
        laws += [{"id": i, "law": ent[i], "set": "H", "group": g} for i in ids]
    random.Random("run11|O").shuffle(o_ids)
    laws += [{"id": i, "law": law, "set": "O", "group": "O-open"} for i, law in o_ids]
    # symbolic ranks already checked without acceptance by the system's own earlier runs with the same checker settings
    # (branch limit 20,000; the 2026-11-16 sweep and the budget probe stop at a check boundary, and E1 verified that
    # the sweep's order is p8.variants.greedy's, i.e. sym_rank): every arm skips them, the matched pair included
    known = {}
    for i, r in sw.items():
        if not r.get("accepted") and not r.get("killed") and r.get("calls", 0) > 0:
            known[i] = r["calls"]
    for l in (LAB / "runs8/sweep/budget_probe.jsonl").read_text().splitlines():
        r = json.loads(l)
        if not r.get("accepted") and not r.get("killed") and r.get("calls", 0) > 0:
            known[r["id"]] = max(known.get(r["id"], 0), r["calls"])
    for x in laws:
        x["n"] = Q.nbits(parse_law(x["law"]))
        x["sym_checked"] = min(known.get(x["id"], 0), 2 << x["n"]) if x["set"] == "H" else 0
    gid = lambda g: [x["id"] for x in laws if x["group"] == g]
    lora_order = gid("H-capped") + gid("H-unswept") + gid("O-open")
    symx_order = gid("H-exhausted") + gid("O-open")[::-1]
    meta = {"written": Q.now(), "open_list_sha256": K.OPEN_LIST_SHA,
            "rule": "ALPS hard tier first (H: admissible and unresolved in ALPS 2026-08-16; a nontrivial model is an Austin "
                    "candidate), then the ALPS-OPEN laws of runs8/clause/targets.json; laws with a checker-accepted program "
                    "on record are left out; fixed random order inside each group.  H-exhausted: the 2026-11-16 sweep spent "
                    "its 48 calls without a timeout (median 0.004 s per check); H-capped: the sweep hit its 3 s cap or 6 s "
                    "wall (0.2 to 2 s per check, heavy tail); H-unswept: not in the sweep.",
            "sym_checked": "per law: symbolic ranks 0..k-1 already checked without acceptance (sweep / budget probe, "
                           "same checker settings); every arm skips them",
            "lora_order": "H-capped, H-unswept, O-open: the LoRA's ranking matters where checks are expensive (T12.3)",
            "symx_order": "H-exhausted, then O-open from the end: cheap checks, so the symbolic arm enumerates every mask",
            "left_out_accepted": len(acc), "counts": {g: len(v) for g, v in groups.items()} | {"O-open": len(o_ids)}}
    PKG.mkdir(parents=True, exist_ok=True)
    (PKG / "targets11.json").write_text(json.dumps({"meta": meta, "laws": laws, "lora_order": lora_order,
                                                    "symx_order": symx_order}))
    print(json.dumps(meta, indent=1))
    print("total", len(laws))
    return 0


def cmd_devtargets(a):
    """development laws in the targets format (set DEV), for the stub dry run: held-out eval laws first (answers on file)"""
    ev = json.loads((PKG / "eval11.json").read_text())["laws"]
    laws = [{"id": f"dev{i:04d}", "law": e["law"], "set": "DEV", "group": "dev-eval", "n": e["n"]} for i, e in enumerate(ev)]
    ids = [x["id"] for x in laws]
    (PKG / "targets_dev.json").write_text(json.dumps({"meta": {"written": Q.now(), "rule": "held-out development laws "
                                                               "only (answers on file in eval11.json)"}, "laws": laws,
                                                      "lora_order": ids[0::2], "symx_order": ids[1::2]}))
    print(f"{len(laws)} development laws -> {PKG / 'targets_dev.json'}")
    # the box's 20 s CPU pipeline check: every development law of the package (eval laws, then the training rows'
    # laws), symbolic arm only, so 28 workers have enough work to measure throughput
    rows = json.loads((PKG / "rows_mask.json").read_text())["rows"]
    seen = {e["law"] for e in ev}
    extra = []
    for r in rows:
        if r["source_law"] not in seen:
            seen.add(r["source_law"])
            extra.append(r["source_law"])
    chk = laws + [{"id": f"chk{i:04d}", "law": t, "set": "DEV", "group": "dev-train", "n": Q.nbits(parse_law(t))}
                  for i, t in enumerate(extra)]
    (PKG / "targets_check.json").write_text(json.dumps({"meta": {"written": Q.now(), "rule": "development laws only "
                                                                 "(eval11.json, then rows_mask.json), symbolic arm"},
                                                        "laws": chk, "lora_order": [], "symx_order": [x["id"] for x in chk]}))
    print(f"{len(chk)} development laws -> {PKG / 'targets_check.json'}")
    return 0


PACK_DATA = ["runs8/swarm/D2/pkg/rows_mask.json", "runs8/swarm/D2/pkg/targets11.json", "runs8/swarm/D2/pkg/eval11.json",
             "runs8/swarm/D2/pkg/targets_dev.json", "runs8/swarm/D2/pkg/targets_check.json"]


def cmd_pack(a):
    files = Q.PKG_FILES + PACK_DATA
    man = []
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for f in files:
            p = LAB / f
            data = p.read_bytes()
            man.append(f"{hashlib.sha256(data).hexdigest()}  {f}")
            ti = tarfile.TarInfo(f)
            ti.size = len(data)
            ti.mtime = int(p.stat().st_mtime)
            tf.addfile(ti, io.BytesIO(data))
        mtxt = ("\n".join(man) + "\n").encode()
        ti = tarfile.TarInfo("runs8/swarm/D2/pkg/MANIFEST.sha256")
        ti.size = len(mtxt)
        ti.mtime = int(time.time())
        tf.addfile(ti, io.BytesIO(mtxt))
    out = OUT / "run11_pkg.tgz"
    out.write_bytes(buf.getvalue())
    (PKG / "MANIFEST.sha256").write_bytes(mtxt)
    print(mtxt.decode())
    print(f"package {out} ({out.stat().st_size / 1024:.0f} KiB) sha256 {hashlib.sha256(out.read_bytes()).hexdigest()}")
    cmd_commands(a)
    return 0


def cmd_commands(a):
    tgz = "/mnt/d/Claude/Project_LoRA/lab/runs8/swarm/D2/run11_pkg.tgz"
    sh = "/mnt/d/Claude/Project_LoRA/strix_audit/run11.sh"
    print("\n# 1. laptop (PowerShell): copy the package and the script to the box (one password prompt)")
    print(f"wsl -e scp {tgz} {sh} {BOX}:strix_lora/")
    print("\n# 2. box (in your ssh session: wsl -e ssh " + BOX + ")")
    print("bash ~/strix_lora/run11.sh check      # unpack, verify sha256, self-test + benchmark, tokenizer, 20 s CPU pipeline (no GPU, < 3 min)")
    print("bash ~/strix_lora/run11.sh train      # training round 0 (< 5 min)")
    print("bash ~/strix_lora/run11.sh train      # training round 1: continues from round 0 (< 5 min)")
    print("bash ~/strix_lora/run11.sh 0          # run 0: rank + check (< 5 min); then 1, 2, ... (each continues with new laws)")
    print("bash ~/strix_lora/run11.sh base 0     # control: the laws of run 0 with the adapter disabled (< 5 min)")
    print("bash ~/strix_lora/run11.sh symonly 0  # control: the laws of run 0, symbolic arm only, no model (< 5 min)")
    print("bash ~/strix_lora/run11.sh report 0   # print the result table of run 0 again (no computation)")
    print("bash ~/strix_lora/run11.sh results    # pack all run-11 folders (no adapter weights) and logs into ~/strix_lora/r11_results.tgz")
    print("\n# 3. laptop: fetch the results for the attribution, Lean and Level-3 work (one file, one password prompt)")
    print(f"wsl -e scp {BOX}:strix_lora/r11_results.tgz /mnt/d/Claude/Project_LoRA/lab/runs8/swarm/D2/box/")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["masksets", "rows", "targets", "devtargets", "pack", "commands"])
    ap.add_argument("--src", default="dev7", choices=["rows", "dev7", "pool8"])
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--check-secs", dest="check_secs", type=float, default=5.0)
    ap.add_argument("--law-secs", dest="law_secs", type=float, default=60.0)
    ap.add_argument("--max-secs", dest="max_secs", type=float, default=0.0)
    ap.add_argument("--no-e1", dest="no_e1", action="store_true", help="rows: do not import E1's valid sets")
    ap.add_argument("--low-priority", dest="low_priority", action="store_true",
                    help="masksets at BELOW_NORMAL (on the loaded laptop this starves the job almost completely)")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
