"""p9.modlean9: Lean files for the INFINITE halves of the candidate Austin laws, with the lab's frozen generator.

p8/clauselean.py (role B1, 2026-11-20) replays the case analysis of protected/phase6/clause6.check_law as a core Lean 4
proof of ALPS's statement
    Problem.AustinGoal : exists (M : Type) (op : M -> M -> M), (exists a b : M, a != b) and Problem.Law op
for the law as written.  On the laptop it also compiled the file; here the file is only GENERATED (the workstation has
no Lean) and compiled on the remote machine by p9.lean_remote.  Nothing of the generator is changed: this module calls
its functions in the order of clauselean.certify and stops before the compiler.

  python -m p9.modlean9 candidates            every candidate of runs9/discovery/candidates.json with a clause model
  python -m p9.modlean9 all                   every law of the frozen hard tier (H....) and of ALPS's OPEN classes
                                              (O....) for which a stored file holds a program; the programs of every
                                              stored source are tried in turn, each in both orientations, until the
                                              generator's own certificate and clause6.check_law accept one
  python -m p9.modlean9 table [--dir lean_models_all]
Output: runs9/discovery/lean_models/<id>.lean (candidates), runs9/discovery/lean_models_all/<id>.lean, each with an
index.jsonl
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01 (a driver; the generator is B1's).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs9" / "discovery" / "lean_models"


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


def generate(law_text, program_text, orientation, path, max_branches=20000):
    from p8 import clauselean as CL
    rec = {"law": law_text, "program": program_text, "orientation": orientation, "gen": CL.GEN_VERSION, "gen_sha": CL.GEN_SHA, "ok": False}
    t0 = time.process_time()
    try:
        law = CL.parse_law(law_text)
        lm = law if orientation == "law" else CL.dual(law)
        clauses = CL.parse_program(program_text, CL.nvars(lm))
    except Exception as e:                               # noqa: BLE001
        rec["why"] = f"parse: {e!r}"[:300]
        return rec
    okc, why, cert, stats = CL.check_law_cert(lm, clauses, max_branches)
    rec["cert_cpu"] = round(time.process_time() - t0, 2)
    if not okc:
        rec["why"] = f"certificate: the re-implementation rejects: {why}"[:300]
        return rec
    rec.update(clauses=len(clauses), stats=stats, backlink_checker=bool(CL.tree_has_backlink(cert)))
    rec["refsearch"] = CL.build_refutations(cert, clauses)
    trusted = CL.C6.check_law(lm, clauses, max_branches)
    rec["clause6_check_law"] = bool(trusted[0])
    if not trusted[0]:
        rec["why"] = "clause6.check_law rejects this orientation"
        return rec
    try:
        info = {}
        text = CL.lean_file(law, lm, orientation, clauses, cert, program_text, info)
        rec["emit"] = info
    except CL.Unsupported as e:
        rec["why"] = f"unsupported: {e}"[:300]
        return rec
    bad = CL.scan(text.split("end Problem", 1)[1])
    if bad:
        rec["why"] = f"banned tokens {bad}"
        return rec
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(text, encoding="utf-8", newline="\n")
    rec.update(ok=True, lean=str(Path(path).relative_to(LAB)), sha256=hashlib.sha256(text.encode("utf-8")).hexdigest(),
               lean_bytes=len(text), cpu=round(time.process_time() - t0, 2))
    return rec


def _task(it):
    try:
        r = generate(it["law"], it["program"], it["orientation"], OUT / f"{it['id']}.lean")
    except RecursionError:
        r = {"ok": False, "why": "recursion limit"}
    except MemoryError:
        r = {"ok": False, "why": "memory"}
    return {"id": it["id"], "tier": it.get("tier"), **r}


def stored_programs():
    """{id: {'law': text, 'programs': [(program, orientation or None, source)]}} from the lab's stored result files."""
    hl = {e["id"]: e["law"] for e in json.loads((LAB / "research/hunt_open_list.json").read_text())["entries"]}
    oa = json.loads((LAB / "runs8/sets/open_all.json").read_text())["laws"]
    out = {}

    def add(i, prog, ori, src):
        i = str(i).split(":")[-1]
        law = hl.get(i) or oa.get(i)
        if not law or not prog:
            return
        d = out.setdefault(i, {"law": law, "programs": []})
        o = {"L": "law", "D": "dual"}.get(ori, ori)
        if not any(pp == prog and oo == o for pp, oo, _ in d["programs"]):
            d["programs"].append((prog, o, src))
    for fn in ("runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl", "runs8/clause/open_probe.jsonl"):
        for r in rj(LAB / fn):
            if r.get("accepted") is True and r.get("id"):
                add(r["id"], r.get("program"), r.get("orientation"), fn)
    for r in rj(LAB / "runs8/clause/r10_s0_vet.jsonl"):
        if isinstance(r.get("check_law"), list) and r["check_law"][0] is True:
            add(r["id"], r.get("program"), None, "runs8/clause/r10_s0_vet.jsonl")
    for fn in sorted((LAB / "runs9/msweep").glob("*.jsonl")):
        for r in rj(fn):
            for k in ("c6", "w"):
                w = r.get(k) if "id" in r else None
                if isinstance(w, dict) and w.get("program"):
                    add(r["id"], w["program"], w.get("orientation"), f"runs9/msweep/{fn.name}:{k}")
    for fn in sorted((LAB / "runs9/vsearch").glob("*.jsonl")):
        for r in rj(fn):
            if r.get("solved") and r.get("program") and "id" in r:
                add(r["id"], r["program"], r.get("orientation"), f"runs9/vsearch/{fn.name}")
    try:
        for c in json.loads((LAB / "runs9/discovery/candidates.json").read_text())["candidates"]:
            m = (c.get("infinite_half") or {}).get("clause_model")
            if m:
                add(c["id"], m["program"], m["orientation"], "runs9/discovery/candidates.json")
    except FileNotFoundError:
        pass
    for e in json.loads((LAB / "runs9/ledger/level3_v2.json").read_text())["entries"]:
        for i in (e.get("hunt_ids") or []) + (e.get("open_all_ids") or []):
            add(i, e.get("program"), e.get("orientation"), "runs9/ledger/level3_v2.json")
    return out


def _task_all(it):
    last = {"ok": False, "why": "no program"}
    tried = 0
    for prog, ori, src in it["programs"]:
        for o in ([ori] if ori else []) + [z for z in ("law", "dual") if z != ori]:
            tried += 1
            try:
                r = generate(it["law"], prog, o, _DIR["all"] / f"{it['id']}.lean")
            except RecursionError:
                r = {"ok": False, "why": "recursion limit"}
            except MemoryError:
                r = {"ok": False, "why": "memory"}
            except Exception as ex:                      # noqa: BLE001
                r = {"ok": False, "why": f"error: {ex!r}"[:200]}
            if r.get("ok"):
                return {"id": it["id"], "source": src, "tried": tried, "programs_on_record": len(it["programs"]), **r}
            last = r
    return {"id": it["id"], "tried": tried, "programs_on_record": len(it["programs"]), "ok": False, "why": last.get("why")}


_DIR = {"all": LAB / "runs9" / "discovery" / "lean_models_all"}


def cmd_all(a):
    from p9 import pool9
    sp = stored_programs()
    items = [{"id": i, **d} for i, d in sorted(sp.items())]
    _DIR["all"].mkdir(parents=True, exist_ok=True)
    idx = _DIR["all"] / "index.jsonl"
    done = {r["id"] for r in rj(idx)}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(items)} laws with a stored program (hard tier {sum(1 for it in items if it['id'].startswith('H'))}, "
          f"ALPS-OPEN {sum(1 for it in items if it['id'].startswith('O'))}), {len(done)} done, {len(todo)} to do", flush=True)
    fh = idx.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "ok": False, "why": str({k: res[k] for k in ("killed", "crashed") if k in res})[:200]}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    dn, k, st = pool9.run(_task_all, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"this call: {dn} laws, {k} killed, {'stopped at the wall limit' if st else 'complete'}")
    a.dir = "lean_models_all"
    cmd_table(a)


def cmd_candidates(a):
    from p9 import pool9
    cands = json.loads((LAB / "runs9/discovery/candidates.json").read_text())["candidates"]
    items = []
    for c in cands:
        m = (c.get("infinite_half") or {}).get("clause_model")
        if c["tier"] and m:
            items.append({"id": c["id"], "tier": c["tier"], "law": c["law"], "program": m["program"], "orientation": m["orientation"]})
    OUT.mkdir(parents=True, exist_ok=True)
    idx = OUT / "index.jsonl"
    done = {r["id"] for r in rj(idx)}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(items)} candidates with a clause model, {len(done)} done, {len(todo)} to do", flush=True)
    fh = idx.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "tier": item.get("tier"), "ok": False, "why": str(res)[:200]}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    cmd_table(a)


def cmd_table(a):
    rows = rj(LAB / "runs9" / "discovery" / a.dir / "index.jsonl")
    ok = [r for r in rows if r.get("ok")]
    print(f"index: {len(rows)} programs | Lean file written {len(ok)} | not written {len(rows) - len(ok)}")
    why = collections.Counter((r.get("why") or "")[:70] for r in rows if not r.get("ok"))
    for w, n in why.most_common(8):
        print(f"   {n:3d}  {w}")
    if ok:
        print("   bytes:", sorted(r["lean_bytes"] for r in ok)[:3], "...", sorted(r["lean_bytes"] for r in ok)[-3:],
              "| hard tier:", sum(1 for r in ok if r["id"].startswith("H")), "| ALPS-OPEN:", sum(1 for r in ok if r["id"].startswith("O")))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.modlean9")
    ap.add_argument("cmd", choices=["candidates", "all", "table"])
    ap.add_argument("--dir", default="lean_models")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--wall", type=float, default=270.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=200.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    sys.setrecursionlimit(100000)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
