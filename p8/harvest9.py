"""Phase 8: Level-3 harvest of EVERY proposal on record (2026-11-19).

The directive: every certified artifact is checked automatically against the whole frozen open list.  Until now only
the proposals that settled their own target law went through that check (p8.tmopen9 harvest: 11 systems).  A proposal
that does not prove its own target can still be a complete rewrite system: its exact completion ends (p8.kb9), so it
is a certified artifact with a model of two elements, and an open entry x = T holds in that model as soon as T (or
its mirror image) has the normal form x (finding A11).  This module completes every distinct proposal of every run
on record and scans the completed systems against the open sets (law texts and ids only, p8.cone9.open_sets()).
Classes of the writer: lora (adapter arms), frozen (base model with worked examples), control (grammar, random
walks, random rule sets).  An entry is LoRA-ONLY when adapter-written systems settle it and no system on record
(runs8/tm/open_ledger.json), no control or frozen-model system, and none of the earlier settlements does.
  python -m p8.harvest9 scan [--extra file.json ...]   -> runs8/harvest/scan.jsonl (resumable), then the table
  python -m p8.harvest9 table
An --extra file is {"run": name, "cls": "lora", "proposals": {law id: [texts]}} or a plain {law id: [texts]} (cls lora).
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import sys
import time

from protected.phase5.terms5 import parse_law
from p8 import common as K
from p8 import kb9
from p8 import openled9
from p8 import tm9

OUT = K.LAB / "runs8" / "harvest"
LORA = ("act", "facts", "unrel", "trace")
CONTROL = ("grammar", "enum", "randgen", "randsys", "vampire", "twee")


def cls_of(d: dict, run: str) -> str:
    arm = d.get("arm") or d.get("kind") or ""
    if d.get("cls"):
        return d["cls"]
    if arm == "frozen" or "frozen" in run:
        return "frozen"
    if arm in LORA and d.get("adapter"):
        return "lora"
    if arm in CONTROL or d.get("kind"):
        return "control"
    return "lora" if arm in LORA else "control"


def sources(extra) -> dict:
    """canonical proposal text -> {"eqs": [texts], "by": {cls: [run, ...]}}"""
    out = {}
    files = sorted((K.LAB / "runs8" / "tm").glob("*/proposals.json")) + sorted((K.LAB / "runs8" / "tmopen").glob("*/proposals.json")) \
        + sorted((K.LAB / "runs8" / "repair").glob("*/proposals.json"))
    items = [(f.parent.parent.name + "/" + f.parent.name, json.loads(f.read_text())) for f in files]
    for p in extra or []:
        d = json.loads(open(p).read())
        if "proposals" not in d:
            d = {"proposals": d, "cls": "lora"}
        items.append((d.get("run") or p.replace("\\", "/").split("/")[-1], d))
    for run, d in items:
        cls = cls_of(d, run)
        for tid, xs in d["proposals"].items():
            for x in xs:
                E = tm9.parse_rules(x)
                if not E:
                    continue
                key = " ; ".join(tm9.eq_text(*(kb9.orient(a, b) or (a, b))) for a, b in E)
                rec = out.setdefault(key, {"eqs": [x.strip().split("\n")[0]], "by": {}})
                rs = rec["by"].setdefault(cls, [])
                if run not in rs and len(rs) < 4:
                    rs.append(run)
    return out


def _one(args):
    key, text, t = args
    try:
        E = tm9.parse_rules(text)
        c = kb9.complete(list(E), max_rules=10, max_steps=400, time_limit=t)
    except RecursionError:
        return {"key": key, "ok": False, "why": "recursion"}
    if not (c["ok"] and c["rules"]):
        return {"key": key, "ok": False, "why": c["why"]}
    rules = [tm9.eq_text(l, r) for l, r in c["rules"]]
    _, ent = openled9._scan((key, rules))
    return {"key": key, "ok": True, "rules": rules, "entries": [[n, j, h] for n, j, h in ent]}


def cmd_scan(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    src = sources(a.extra)
    (OUT / "sources.json").write_text(json.dumps(src))
    of = OUT / "scan.jsonl"
    done = {json.loads(x)["key"] for x in of.read_text().splitlines()} if of.exists() else set()
    jobs = [(k, v["eqs"][0], a.t) for k, v in src.items() if k not in done]
    K.log(f"distinct proposals on record {len(src)}; to complete and scan now {len(jobs)}")
    t0 = time.time()
    n = ok = 0
    pool = mp.Pool(a.workers, initializer=openled9._init)
    try:
        with of.open("a") as fh:
            for rec in pool.imap_unordered(_one, jobs, chunksize=8):
                fh.write(json.dumps(rec) + "\n")
                n += 1
                ok += rec["ok"]
                if n % 2000 == 0:
                    fh.flush()
                    K.log(f"{n} of {len(jobs)} done; complete systems {ok}")
                if time.time() - t0 > 60 * a.minutes:
                    K.log("time box reached")
                    break
    finally:
        pool.terminate()
    K.log(f"{n} proposals completed in {time.time() - t0:.0f} s; complete systems {ok}")
    return cmd_table(a)


def known() -> dict:
    """open entries settled before this harvest: (set, id) -> where"""
    out = {}
    lf = K.LAB / "runs8" / "tm" / "open_ledger.json"
    if lf.exists():
        for r in json.loads(lf.read_text())["rows"]:
            out[(r["set"], r["open_id"])] = "systems on record"
    hf = K.LAB / "runs8" / "tmopen" / "harvest.json"
    if hf.exists():
        for r in json.loads(hf.read_text())["rows"]:
            for n, j, _ in r["entries"]:
                out.setdefault((n, j), "open-law stage (P16)")
    of = K.LAB / "runs8" / "obgram" / "hits_confirmed.json"
    if of.exists():
        for r in json.loads(of.read_text())["rows"]:
            s, j = r["id"].split(":")
            out.setdefault((s, j), "fixed grammar on the open laws")
    tf = K.LAB / "runs8" / "tmopen" / "tasks.json"
    if tf.exists():
        for r in json.loads(tf.read_text())["tasks"]:
            if r["direct_exact"]:
                out.setdefault((r["set"], r["open_id"]), "the law's own completion")
    return out


def cmd_table(a):
    src = json.loads((OUT / "sources.json").read_text())
    recs = [json.loads(x) for x in (OUT / "scan.jsonl").read_text().splitlines()]
    ok = [r for r in recs if r["ok"]]
    why = {}
    for r in recs:
        if not r["ok"]:
            why[r["why"]] = why.get(r["why"], 0) + 1
    ncls = {}
    for r in ok:
        for c in src.get(r["key"], {}).get("by", {}):
            ncls[c] = ncls.get(c, 0) + 1
    print(f"distinct proposals completed {len(recs)}; complete systems (certified artifacts) {len(ok)} by writer {ncls}; not complete: {why}")
    kn = known()
    ent = {}
    for r in ok:
        for n, j, h in r["entries"]:
            ent.setdefault((n, str(j)), []).append(r)
    kn = {(n, str(j)): v for (n, j), v in kn.items()}
    new = {e: rs for e, rs in ent.items() if e not in kn}
    print(f"open entries that hold in some harvested system: {len(ent)}; settled before {len(ent) - len(new)}; NEW {len(new)}")
    lora_only = []
    for e, rs in sorted(new.items()):
        classes = sorted({c for r in rs for c in src.get(r["key"], {}).get("by", {})})
        tag = "LORA-ONLY" if classes == ["lora"] else "+".join(classes)
        if classes == ["lora"]:
            lora_only.append(e)
        best = min(rs, key=lambda r: (len(r["rules"]), len(r["key"])))
        runs = sorted({x for r in rs for v in src.get(r["key"], {}).get("by", {}).values() for x in v})[:3]
        print(f"  {e[0]:<9}{e[1]:<7}{tag:<16}{len(rs):>4} systems; smallest: {best['key'][:70]}  ({len(best['rules'])} rules)  runs {runs}")
    print(f"NEW entries settled only by adapter-written systems: {len(lora_only)}; with a control or frozen-model system: {len(new) - len(lora_only)}")
    (OUT / "new_entries.json").write_text(json.dumps({"written": K.now(), "new": [
        {"set": e[0], "open_id": e[1], "classes": sorted({c for r in rs for c in src.get(r["key"], {}).get("by", {})}),
         "systems": [{"key": r["key"], "rules": r["rules"], "how": [h for n, j, h in r["entries"] if (n, str(j)) == e][0],
                      "by": src.get(r["key"], {}).get("by", {})} for r in sorted(rs, key=lambda r: len(r["key"]))[:6]]}
        for e, rs in sorted(new.items())]}, indent=0))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["scan", "table"])
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--t", type=float, default=1.0)
    ap.add_argument("--minutes", type=float, default=40.0)
    ap.add_argument("--extra", nargs="*", default=[])
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
