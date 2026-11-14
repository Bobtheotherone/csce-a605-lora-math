"""Mechanical checks of the handoff invariants that can be checked from files (handoff/INVARIANTS.md).
Run from lab/ with the usual PYTHONPATH:   python -m tools.check_invariants [--staged DIR]
  1  frozen open list: unchanged, with the recorded sha256                                       (INVARIANTS A6)
  2  training-data firewall: no clause training row and no in-context example has the duality class of a target
     of the frozen open list, or of an order-five law the ETP lists as open                       (A1, A3, David's I7)
  3  answer-file quarantine: the lab repository has never tracked anything under external/; a staged package
     contains no Trace-Tree path and no JSON key that holds ALPS answers                         (A4)
  4  provenance: the hunt's proposal files and the queue log name the adapter whose sha256 the adapter file has (A5)
  5  Lean files: the sha256 prefixes stated in INVARIANTS.md B1                                  (B1)
Exit status 0 iff every check that could run passed."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import class_key, parse_law
from tools import ladder7 as L

LIST_F = Path("research/hunt_open_list.json")
LIST_SHA = "f58e653d00253ea2bc47ffd4333aeed68c8fba31ce8c559357ddcf379542fa63"
ADAPTER = Path("artifacts/phase7/L2c-8B/lora.pt")
LEAN = {"proofs/phase7/RetentionDuality.lean": "B1B2C63BDC4C2423", "proofs/phase7/CertifiedSet.lean": "BEA44BA8D4B70222",
        "proofs/phase7/FreeRetention.lean": "7229C91083BBB224", "proofs/phase7/CertifiedProjection.lean": "D571A69212395465",
        "proofs/EffortSharp.lean": "62903507AD15E5C0"}
FORBIDDEN_KEYS = {"model_witness", "witness", "cert_id", "baseline_resolution", "gold", "nontrivial_model"}
# ALPS's "cert" field is a 12-character certificate id; the lab's own tables use "cert" as the name of an arm (a dict),
# so "cert" is flagged only when it holds such a string.
QUARANTINE_MARKS = ("_quarantine_trace_tree", "trace-tree-magmas", "trace_tree_index")
key = lambda t: str(class_key(parse_law(t)))
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
results = []


def report(name, ok, detail):
    status = "SKIP" if ok is None else ("PASS" if ok else "FAIL")
    results.append(status)
    print(f"[{status}] {name}: {detail}")


def keys_of(x, acc):
    if isinstance(x, dict):
        for k, v in x.items():
            if k != "cert" or (isinstance(v, str) and len(v) == 12):
                acc.add(k)
            keys_of(v, acc)
    elif isinstance(x, list):
        for v in x:
            keys_of(v, acc)
    return acc


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--staged", default=None)
    a = ap.parse_args(argv)

    # 1 frozen open list
    h = sha(LIST_F)
    report("1 frozen open list", h == LIST_SHA, f"{LIST_F} sha256 {h[:16]}... (recorded {LIST_SHA[:16]}...)")

    # 2 training-data firewall
    ol = json.loads(LIST_F.read_text())["entries"]
    targets = {key(e["law"]): e["id"] for e in ol if e["target"]}
    listed = {key(s): k for k, s in record5.all_order5_listed().items() if k not in record5.KNOWN_AUSTIN_10}
    train = {key(t): t for t in L.train_law_texts()}
    hit_t = sorted(targets[k] for k in train if k in targets)
    hit_l = sorted(listed[k] for k in train if k in listed)
    report("2 training-data firewall", not hit_t and not hit_l,
           f"{len(train)} training-law classes (rows, patch rows, in-context examples) against {len(targets)} target classes "
           f"and {len(listed)} listed order-five classes; overlaps: targets {hit_t[:10]}, listed {hit_l[:10]}")

    # 3 answer-file quarantine
    tracked = subprocess.run(["git", "log", "--all", "--format=", "--name-only"], capture_output=True, text=True).stdout.splitlines()
    ext = sorted({p for p in tracked if p.startswith("external/") or any(m in p for m in QUARANTINE_MARKS)})
    report("3a repository never tracked external/ or Trace-Tree files", not ext, f"{len(set(tracked))} paths ever tracked; offending: {ext[:5]}")
    if a.staged:
        root = Path(a.staged)
        bad_paths, bad_keys, n_json = [], [], 0
        for p in root.rglob("*"):
            if not p.is_file():
                continue
            rel = p.relative_to(root).as_posix()
            if any(m in rel.lower() for m in QUARANTINE_MARKS):
                bad_paths.append(rel)
            if p.suffix in (".json", ".jsonl"):
                n_json += 1
                text = p.read_text(encoding="utf-8", errors="replace")
                docs = [json.loads(l) for l in text.splitlines() if l.strip()] if p.suffix == ".jsonl" else [json.loads(text)]
                ks = set()
                for d in docs:
                    keys_of(d, ks)
                if ks & (FORBIDDEN_KEYS | {"cert"}):
                    bad_keys.append((rel, sorted(ks & (FORBIDDEN_KEYS | {"cert"}))))
        report("3b staged package free of answer files", not bad_paths and not bad_keys,
               f"{n_json} JSON files scanned; Trace-Tree paths {bad_paths[:5]}; answer keys {bad_keys[:5]}")
    else:
        report("3b staged package free of answer files", None, "no --staged directory given")

    # 4 provenance of the adapter
    if ADAPTER.exists():
        ah = sha(ADAPTER).lower()
        named = {}
        for f in sorted(Path("runs7h").glob("*.texts.json")):
            named[f.name] = (json.loads(f.read_text()).get("adapter_sha256") or "").lower()
        ql = Path("runs7h/logs/queue.log")
        qh = [m.group(1).lower() for m in re.finditer(r"adapter present: ([0-9A-Fa-f]{64})", ql.read_text(encoding="utf-8-sig"))] if ql.exists() else []
        ok = all(v == ah for v in named.values()) and bool(named) and (not qh or qh[-1] == ah)
        report("4 adapter provenance", ok, f"adapter sha256 {ah[:16]}...; proposal files naming it: "
               f"{sum(v == ah for v in named.values())} of {len(named)}; queue log: {qh[-1][:16] + '...' if qh else 'no line'}; "
               "note: the ladder's proposal files (runs7s0/L2_s0.texts.json) carry no adapter hash; the queue log does")
    else:
        report("4 adapter provenance", None, f"{ADAPTER} not on this machine")

    # 5 Lean hashes
    got = {f: (sha(f).upper()[:16] if Path(f).exists() else "MISSING") for f in LEAN}
    report("5 Lean file hashes", all(got[f] == v for f, v in LEAN.items()),
           "; ".join(f"{Path(f).name} {got[f]}" + ("" if got[f] == v else f" (stated {v})") for f, v in LEAN.items()))

    fails = results.count("FAIL")
    print(f"\n{results.count('PASS')} passed, {fails} failed, {results.count('SKIP')} skipped")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
