"""p9.fin9: the finite side for ALPS-OPEN classes that now have a nontrivial infinite model in the lab.

A law with a nontrivial model all of whose finite models are trivial is an Austin law.  ALPS lists a law as OPEN when
it has neither a finite model nor a proof that there is none.  Role A4 of the swarm of 2026-11-20 ran its prover of
finite collapse (p8/fintheory.py: theorems T1 to T6 of A4.md, an INDEPENDENT checker of every derivation, Lean
export) on the 11 ALPS-OPEN laws that had a clause model then: 0 of 11.  Since then the lab has models for many more
ALPS-OPEN classes (instance closure of D3, the implications and the shared masks of 2026-11-30), and the prover was
never run on them.

  python -m p9.fin9 laws  --out runs9/fin/open_models.json
        every open_all class with a certified nontrivial infinite model in the lab and no finite model on record
  python -m p9.fin9 run   --laws runs9/fin/open_models.json --out runs9/fin/<name>.jsonl --secs 20 [--wall 280]
        p8.fintheory.prove with A4's frozen configuration v1 (target_settings.json), both orientations, then
        p8.fintheory.check (independent) on every derivation; Lean files are WRITTEN for a later replay, not compiled
  python -m p9.fin9 table --out ...
p8/fintheory.py is used unchanged (its sha256 must equal the one frozen by A4 on 2026-11-20).  A proof found here is
"prover + independent checker accepted; Lean file written, not compiled on this machine".
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3" / "main"
FROZEN_SHA = "93543ca498b3b8a8b275e1ee65c78986786f347f77f8e3d8517e9930989872ea"


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rj(p):
    p = Path(p)
    out = []
    if p.exists():
        for l in p.read_text(encoding="utf-8").splitlines():
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError:
                    pass
    return out


def cmd_laws(a):
    from protected.phase5.terms5 import parse_law, show_law
    from p8.common import key
    oa = json.loads((LAB / "runs8" / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"]
    U = json.loads((D3 / "universe.json").read_text(encoding="utf-8"))
    P = json.loads((D3 / "programs.json").read_text(encoding="utf-8"))["programs"]
    col = {c["key"]: c for c in U["columns"]}
    src = collections.defaultdict(set)
    owned = {k for p in P for k in p["home_keys"]}
    for z in json.loads((D3 / "level3.json").read_text(encoding="utf-8"))["rows"]:
        if z["open_all_ids"]:
            src[z["class_key"]].add("instance closure (D3)")
    led = LAB / "runs9" / "ledger" / "level3_v2.json"
    if led.exists():
        for e in json.loads(led.read_text(encoding="utf-8"))["entries"]:
            if e["open_all_ids"]:
                src[e["class_key"]].add("instance (wcheck)" if e["instance_of"] else "implication (wcheck + z3)")
    for f, name in (("main_shared.jsonl", "shared mask (wcheck)"), ("main_drop.jsonl", "dropped-premise mask (wcheck)")):
        for r in rj(LAB / "runs9" / "vsearch" / f):
            if r.get("solved") and r.get("tag") == "open_all":
                src[key(parse_law(r["law"]))].add(name)
    for r in rj(LAB / "runs9" / "msweep" / "targets_open.jsonl"):
        if r.get("w") or r.get("c6"):
            src[key(parse_law(r["law"]))].add("mask (check_law or wcheck)")
    fin = {r["id"] for r in rj(LAB / "runs8" / "fin" / "open_all.jsonl") if r.get("found")}
    ext = {r["id"] for r in rj(LAB / "runs8" / "extcomp" / "open.jsonl") if r.get("hits") not in (None, "", "{}", {})}
    a4 = {}
    for f in ("targets.jsonl", "targets_run2.jsonl"):
        for r in rj(LAB / "runs8" / "swarm" / "A4" / f):
            if "id" in r:
                a4[r["id"].split(":")[-1]] = r["status"]
    laws, stat = [], collections.Counter()
    for oid, t in sorted(oa.items()):
        L = parse_law(t)
        k = key(L)
        s = set(src.get(k, ()))
        if k in owned:
            s.add("own program")
        if not s:
            stat["no model in the lab"] += 1
            continue
        c = col.get(k)
        status = "+".join(sorted({x["status"] for x in c["alps"]})) if c else "?"
        if oid in fin or oid in ext:
            stat["model, but a finite model is on record (not Austin)"] += 1
            continue
        if status != "OPEN":
            stat["model, ALPS status " + status] += 1
            continue
        stat["model, finite side open"] += 1
        laws.append({"id": oid, "law": show_law(L), "class_key": k, "model_from": sorted(s),
                     "a4_status": a4.get(oid)})
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "laws": laws}), encoding="utf-8")
    print(f"open_all laws {len(oa)}: {dict(stat)}")
    print(f"written {a.out}: {len(laws)} laws on {len({l['class_key'] for l in laws})} classes; by source of the model "
          f"{dict(collections.Counter(s for l in laws for s in l['model_from']))}; already run by A4 "
          f"{sum(1 for l in laws if l['a4_status'])}; sha256 {sha(out)[:16]}")


_G = {}


def _task(i):
    from p8 import fintheory as F
    it = _G["laws"][i]
    c0 = time.process_time()
    law = F.parse(it["law"])
    res = F.prove(law, secs=_G["secs"], both=True, **_G["prover"])
    row = {"id": it["id"], "law": it["law"], "status": res["status"], "orientation": res["orientation"],
           "secs": res["secs"], "active": res.get("active"), "fir": res.get("fir"), "can": res.get("can"),
           "other_side": res.get("dual_side") or res.get("law_side"), "model_from": it["model_from"]}
    if res["status"] == "PROVED":
        der = res["derivation"]
        ok, why = F.check(der, it["law"], res["orientation"])
        row.update(checked=bool(ok), check=str(why)[:200], n_eqs=len(der["eqs"]), final_kind=der["final"]["kind"],
                   derivation=der)
        if ok:
            ld = LAB / "runs9" / "fin" / "lean"
            ld.mkdir(parents=True, exist_ok=True)
            name = it["id"].replace(":", "_")
            if res["orientation"] == "dual":
                core = F.lean_file(der, F.dual_law(law), orig=law)
                ml = F.lean_file(der, F.dual_law(law), orig=law, mathlib=True, theorem="fc_" + name)
            else:
                core = F.lean_file(der, law)
                ml = F.lean_file(der, law, mathlib=True, theorem="fc_" + name)
            (ld / f"{name}.lean").write_text(core, encoding="utf-8")
            (ld / f"{name}_mathlib.lean").write_text(ml, encoding="utf-8")
            row["lean_written"] = [f"runs9/fin/lean/{name}.lean", f"runs9/fin/lean/{name}_mathlib.lean"]
    row["cpu"] = round(time.process_time() - c0, 2)
    row["time"] = now()
    return row


def cmd_run(a):
    from p9 import pool9
    if sha(LAB / "p8" / "fintheory.py") != FROZEN_SHA:
        raise SystemExit("p8/fintheory.py is not the file A4 froze on 2026-11-20")
    st = json.loads((LAB / "runs8" / "swarm" / "A4" / "target_settings.json").read_text(encoding="utf-8"))
    laws = json.loads((LAB / a.laws).read_text(encoding="utf-8"))["laws"]
    if a.skip_a4:
        laws = [l for l in laws if not l["a4_status"]]
    from p8 import fintheory as F
    prover = dict(st["prover"]) if a.config == "v1" else dict(F.CONFIGS[a.config])
    st = dict(st, config=a.config, prover=prover)
    if a.only_status:
        keep = {r["id"] for r in rj(LAB / a.only_from) if r.get("status") in a.only_status.split(",")}
        laws = [l for l in laws if l["id"] in keep]
    _G.update(laws=laws, secs=a.secs, prover=prover)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "laws": a.laws, "laws_sha256": sha(LAB / a.laws),
                                 "n": len(laws), "secs_total_per_law": a.secs, "config": st["config"],
                                 "prover": st["prover"], "fintheory_sha256": FROZEN_SHA, "host": os.uname().nodename,
                                 "python": sys.version.split()[0],
                                 "sha256": {"p9/fin9.py": sha(LAB / "p9" / "fin9.py")}}) + "\n")
    todo = [i for i, l in enumerate(laws) if l["id"] not in done]
    print(f"{now()} finite collapse: {len(laws)} laws, {len(done)} done, {len(todo)} to do; {a.secs} CPU-s per law "
          f"(both orientations), config {st['config']}", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": laws[item]["id"], "law": laws[item]["law"], "status": "KILLED", "secs": a.secs, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, stp = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs * 1.5 + 30, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'wall limit' if stp else 'complete'}, {time.time() - t0:.1f} s")
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "id" in r]
    print(f"file {a.out}: started {head.get('time')}, laws {len(rows)} of {head.get('n')}, {head.get('secs_total_per_law')} "
          f"CPU-s per law, config {head.get('config')}, fintheory {str(head.get('fintheory_sha256'))[:12]}")
    st = collections.Counter(r["status"] for r in rows)
    print("status:", dict(st))
    pr = [r for r in rows if r["status"] == "PROVED"]
    print(f"PROVED {len(pr)}; accepted by the independent checker {sum(1 for r in pr if r.get('checked'))}; "
          f"Lean files written {sum(1 for r in pr if r.get('lean_written'))}")
    for r in pr:
        print(f"   {r['id']} [{r.get('orientation')}] checked {r.get('checked')} ({r.get('final_kind')}, {r.get('n_eqs')} "
              f"equations, {r['secs']} s); model from {r.get('model_from')}; law {r['law']}")
    print(f"cpu {sum(r.get('cpu', 0) for r in rows):.0f} s")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.fin9")
    ap.add_argument("cmd", choices=["laws", "run", "table"])
    ap.add_argument("--laws", default="runs9/fin/open_models.json")
    ap.add_argument("--out", required=True)
    ap.add_argument("--secs", type=float, default=20.0)
    ap.add_argument("--skip-a4", dest="skip_a4", action="store_true")
    ap.add_argument("--config", default="v1", help="a configuration of p8.fintheory.CONFIGS (A4, developed on development laws)")
    ap.add_argument("--only-status", dest="only_status", default="", help="e.g. EXHAUSTED,TIMEOUT: only laws with that status in --only-from")
    ap.add_argument("--only-from", dest="only_from", default="")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
