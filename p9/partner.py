"""p9.partner: partner clauses for failed derivations (the obstruction-driven joint search).

A CANDIDATE is a pair (program P, oriented law L) that passes D3's exact filters, on which wcheck finds no
derivation with P alone (an "unproved lead": the derivation lacks a lemma).  A PARTNER is a second certified
one-clause program K from the library.  A HIT is a candidate and a partner with
    (1) a main-line derivation of L from the clauses of P and K        (p9.implies.mainline, the cheap filter),
    (2) wcheck accepting L in the program P + K                         (the acceptor),
    (3) clause6.check_F accepting P + K                                 (the program is a function).
A hit gives L a nontrivial infinite model, M_{P+K}, built from the programs of two other laws.
An accepted law on a column ALPS lists as TRIVIAL is a CONSISTENCY ALARM: candidates of that kind are added on
purpose in the development universe.

  python -m p9.partner cands --universe dev|main --out runs9/partner/<u>_cands.json [--trivial 400]
  python -m p9.partner run   --cands ... --lib runs9/joint/<u>_lib.json --out runs9/partner/<name>.jsonl [--wall 280]
  python -m p9.partner table --cands ... --lib ... --out ...
Symbolic: the library is the lab's certified one-clause programs; no model, no learning.  This is the enumerable
control for any proposer of partner clauses.  Human-written machinery: this module, p9.implies, p9.wcheck
(2026-11-30), serendip10 (D3).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3"
LIGHT = {"sld_depth": 4, "sld_steps_root": 20000, "inner_depth": 2, "sld_steps_inner": 2000}
WCFG = {"sld_depth": 6, "sld_steps_root": 200000, "inner_depth": 3, "sld_steps_inner": 5000}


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


def cmd_cands(a):
    from protected.phase5.terms5 import parse_law
    from p8 import serendip10 as S10
    d = D3 / a.universe
    U = json.loads((d / "universe.json").read_text(encoding="utf-8"))
    P = {p["pid"]: p for p in json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]}
    cands = []

    def info(ol):
        c = U["columns"][U["olaws"][ol]["col"]]
        return {"status": "+".join(sorted({x["status"] for x in c["alps"]}) or ["-"]),
                "open": bool(c["hunt"] or c["open_all"]), "class_key": c["key"],
                "ids": [h["id"] for h in c["hunt"]] + [h["id"] for h in c["open_all"]]}
    if a.universe == "dev":
        for r in rj(LAB / "runs9" / "wcheck" / "dev_v1_d6.jsonl"):
            if r.get("kind") == "survivor" and r.get("accepted") is False:
                cands.append({"pid": r["pid"], "ol": r["ol"], "law": r["law"], "kind": "undecided", **info(r["ol"])})
        # alarm candidates: TRIVIAL laws whose root the program's head matches at the generic assignment
        Dg = S10.Dag(U)
        rng = random.Random("partner-trivial")
        triv = []
        for pid, p in sorted(P.items()):
            prog = S10.Prog(p["text"])
            if len(prog.clauses) != 1:
                continue
            prem, head, nv = prog.clauses[0]
            for k in S10.vmatch((head[0], head[1]), Dg.Ln, Dg.Rn, Dg.ISP, Dg.pairs).tolist():
                for j in Dg.root_of.get(k, []):
                    c = U["columns"][U["olaws"][j]["col"]]
                    if any(x["status"] == "TRIVIAL" for x in c["alps"]):
                        triv.append((pid, j))
        rng.shuffle(triv)
        for pid, j in triv[:a.trivial]:
            cands.append({"pid": pid, "ol": j, "law": U["olaws"][j]["law"], "kind": "trivial-alarm", **info(j)})
        print(f"alarm candidates: {len(triv)} head matches on TRIVIAL columns, {min(len(triv), a.trivial)} sampled")
    else:
        lk = {o["law"]: o["ol"] for o in U["olaws"]}
        acc = {(r["pid"], r["ol"]) for r in rj(LAB / "runs9" / "wcheck" / "main_leads_all.jsonl") if r.get("accepted") is True}
        for z in json.loads((d / "leads.json").read_text(encoding="utf-8"))["rows"]:
            ol = lk[z["law"]]
            if (z["pid"], ol) in acc:
                continue
            cands.append({"pid": z["pid"], "ol": ol, "law": z["law"], "kind": "undecided",
                          "own_program": z["class_has_own_program"], **info(ol)})
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "universe": a.universe, "cands": cands}), encoding="utf-8")
    print(f"{len(cands)} candidates {dict(collections.Counter(c['kind'] for c in cands))} on "
          f"{len({c['pid'] for c in cands})} programs; sha256 {sha(out)[:16]}")


_G = {}
CHUNK = 48


def _task(item):
    """One candidate against a chunk of partners.  For each partner K:
      alone   K's clause alone gives a main-line derivation of L and wcheck accepts L in K alone: an ordinary
              implication from K's home law (a single-program entry, nothing joint about it);
      joint   K alone gives no derivation, P + K gives one, wcheck accepts L in P + K and P + K is functional:
              a JOINT-ESSENTIAL hit (neither clause set alone derives L within the settings)."""
    ci, j0, j1 = item
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from p8 import serendip10 as S10
    from p9.implies import mainline
    from p9.wcheck import wcheck
    cand, lib, progs = _G["cands"][ci], _G["lib"], _G["progs"]
    c0 = time.process_time()
    L = parse_law(cand["law"])
    base_text = progs[cand["pid"]]
    base = S10.parse_clauses(base_text)
    base_canon = S10.canon_program(base_text)
    rec = {"ci": ci, "j0": j0, "j1": j1, "pid": cand["pid"], "ol": cand["ol"], "kind": cand["kind"], "tried": 0,
           "alone_mainline": 0, "alone": [], "joint_mainline": 0, "joint_wcheck": 0, "joint": [], "errors": 0}
    for j in range(j0, j1):
        it = lib[j]
        if it["canon"] == base_canon:
            continue
        rec["tried"] += 1
        try:
            other = _G["clauses"][j]
            if mainline(L, other, LIGHT) is not None:
                rec["alone_mainline"] += 1
                ok, _, _ = wcheck(L, other, **WCFG)
                if ok:
                    rec["alone"].append(it["lid"])
                continue
            Q = base + other
            if mainline(L, Q, LIGHT) is None:
                continue
            rec["joint_mainline"] += 1
            if len(rec["joint"]) >= 3:
                continue                                   # enough verified partners in this chunk
            ok, info, cert = wcheck(L, Q, assume_functional=True, **WCFG)
            if not ok:
                continue
            rec["joint_wcheck"] += 1
            okF, _ = C.check_F(Q)
            if okF:
                rec["joint"].append({"partner": it["lid"], "j": j, "branches": len(cert)})
        except RecursionError:
            rec["errors"] += 1
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


# ------------------------------------------------------------------------------ two passes: screen, then verify
def _screen_task(item):
    """Cheap pass, no acceptance: which partners give a main-line derivation alone, and which only together."""
    ci, j0, j1 = item
    from protected.phase5.terms5 import parse_law
    from p8 import serendip10 as S10
    from p9.implies import mainline
    cand, lib, progs = _G["cands"][ci], _G["lib"], _G["progs"]
    c0 = time.process_time()
    L = parse_law(cand["law"])
    base_text = progs[cand["pid"]]
    base = S10.parse_clauses(base_text)
    base_canon = S10.canon_program(base_text)
    rec = {"ci": ci, "j0": j0, "j1": j1, "tried": 0, "alone": [], "joint": [], "errors": 0}
    for j in range(j0, j1):
        if lib[j]["canon"] == base_canon:
            continue
        rec["tried"] += 1
        try:
            other = _G["clauses"][j]
            if mainline(L, other, LIGHT) is not None:
                rec["alone"].append(j)
            elif mainline(L, base + other, LIGHT) is not None:
                rec["joint"].append(j)
        except RecursionError:
            rec["errors"] += 1
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


def _verify_task(item):
    """One (candidate, partner) pair: the acceptor.  mode 'alone': wcheck of L in the partner's program alone.
    mode 'joint': wcheck of L in base + partner, then clause6.check_F of base + partner."""
    ci, j, mode = item
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from p8 import serendip10 as S10
    from p9.wcheck import wcheck
    cand, lib, progs = _G["cands"][ci], _G["lib"], _G["progs"]
    c0 = time.process_time()
    L = parse_law(cand["law"])
    rec = {"ci": ci, "j": j, "mode": mode, "partner": lib[j]["lid"], "accepted": False}
    try:
        other = _G["clauses"][j]
        if mode == "alone":
            ok, info, cert = wcheck(L, other, **WCFG)
            rec["accepted"] = bool(ok)
        else:
            Q = S10.parse_clauses(progs[cand["pid"]]) + other
            ok, info, cert = wcheck(L, Q, assume_functional=True, **WCFG)
            rec["wcheck"] = bool(ok)
            if ok:
                okF, _ = C.check_F(Q)
                rec["functional"] = bool(okF)
                rec["accepted"] = bool(okF)
                rec["branches"] = len(cert)
    except RecursionError:
        rec["error"] = "recursion"
    rec["secs"] = round(time.process_time() - c0, 2)
    return rec


def _setup(a):
    from p8 import serendip10 as S10
    Cd = json.loads((LAB / a.cands).read_text(encoding="utf-8"))
    Lb = json.loads((LAB / a.lib).read_text(encoding="utf-8"))
    cands, lib = Cd["cands"], Lb["library"]
    d = D3 / Cd["universe"]
    progs = {p["pid"]: p["text"] for p in json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]}
    for it in lib:
        it["canon"] = S10.canon_program(it["text"])
    _G.update(cands=cands, lib=lib, progs=progs, clauses=[S10.parse_clauses(it["text"]) for it in lib])
    order = list(range(len(cands)))
    if a.only:
        order = [i for i in order if cands[i]["kind"] == a.only]
    if a.select:
        sel = set(json.loads((LAB / a.select).read_text()))
        order = [i for i in order if i in sel]
    if a.limit:
        order = order[:a.limit]
    return cands, lib, order


def _header(a, out, kind, n_order, n_lib):
    with out.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps({"header": True, "pass": kind, "time": now(), "cands": a.cands,
                             "cands_sha256": sha(LAB / a.cands), "lib": a.lib, "lib_sha256": sha(LAB / a.lib),
                             "library": n_lib, "candidates": n_order, "select": a.select, "light": LIGHT,
                             "wcheck_settings": WCFG, "host": os.uname().nodename, "python": sys.version.split()[0],
                             "sha256": {f: sha(LAB / f) for f in ("p9/partner.py", "p9/implies.py", "p9/wcheck.py")}}) + "\n")


def cmd_screen(a):
    from p9 import pool9
    cands, lib, order = _setup(a)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    if not prev:
        _header(a, out, "screen", len(order), len(lib))
    done = {(r["ci"], r["j0"]) for r in prev if "ci" in r}
    todo = [(i, j0, min(j0 + CHUNK, len(lib))) for i in order for j0 in range(0, len(lib), CHUNK) if (i, j0) not in done]
    random.Random(a.seed).shuffle(todo)
    print(f"{now()} screen: {len(order)} candidates x {len(lib)} partners, {len(done)} chunks done, {len(todo)} to do", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"ci": item[0], "j0": item[1], "j1": item[2], "tried": 0, "alone": [], "joint": [], **res}
        fh.write(json.dumps(res) + "\n")
    t0 = time.time()
    dn, k, st = pool9.run(_screen_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    rows = [r for r in rj(out) if "ci" in r]
    print(f"{now()} screen this call: {dn} chunks, {k} killed, {'wall limit' if st else 'complete'}, {time.time() - t0:.1f} s; "
          f"total chunks {len(rows)}: pairs tried {sum(r['tried'] for r in rows)}, partner-alone derivations "
          f"{sum(len(r['alone']) for r in rows)}, joint-only derivations {sum(len(r['joint']) for r in rows)}, "
          f"candidates with a joint-only derivation {len({r['ci'] for r in rows if r['joint']})}, cpu "
          f"{sum(r.get('secs', 0) for r in rows):.0f} s")


def cmd_verify(a):
    """Rounds: for every candidate with fewer than --want accepted partners of a mode, the next --per-round screened
    partners of that mode (fixed random order) that were not verified yet."""
    from p9 import pool9
    cands, lib, order = _setup(a)
    scr = [r for r in rj(LAB / a.screen) if "ci" in r]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    if not prev:
        _header(a, out, "verify", len(order), len(lib))
    seen = {(r["ci"], r["j"], r["mode"]) for r in prev if "ci" in r}
    acc = collections.Counter((r["ci"], r["mode"]) for r in prev if "ci" in r and r.get("accepted"))
    todo = []
    for mode in ("alone", "joint"):
        by = collections.defaultdict(list)
        for r in scr:
            by[r["ci"]] += r[mode]
        for ci in order:
            js = sorted(set(by.get(ci, [])))
            random.Random(f"{a.seed}:{ci}:{mode}").shuffle(js)
            if acc[(ci, mode)] >= a.want:
                continue
            new = [j for j in js if (ci, j, mode) not in seen][:a.per_round]
            todo += [(ci, j, mode) for j in new]
    random.Random(a.seed).shuffle(todo)
    print(f"{now()} verify round: {len(todo)} pairs to check ({sum(1 for t in todo if t[2] == 'alone')} alone, "
          f"{sum(1 for t in todo if t[2] == 'joint')} joint); already checked {len(seen)}", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"ci": item[0], "j": item[1], "mode": item[2], "partner": lib[item[1]]["lid"], "accepted": False, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_verify_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} verify this call: {dn} pairs, {k} killed at {a.per_task} s, {'wall limit' if st else 'round complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_vtable(a)


def cmd_vtable(a):
    Cd = json.loads((LAB / a.cands).read_text(encoding="utf-8"))
    cands = Cd["cands"]
    rows = [r for r in rj(LAB / a.out) if "ci" in r]
    scr = [r for r in rj(LAB / a.screen) if "ci" in r] if a.screen else []
    sc = {}
    for r in scr:
        t = sc.setdefault(r["ci"], [0, 0])
        t[0] += len(r["alone"])
        t[1] += len(r["joint"])
    per = {}
    for r in rows:
        t = per.setdefault(r["ci"], {"alone": [], "joint": [], "checked": 0, "killed": 0})
        t["checked"] += 1
        t["killed"] += 1 if (r.get("killed") or r.get("crashed")) else 0
        if r.get("accepted"):
            t[r["mode"]].append(r["partner"])
    print(f"file {a.out}: pairs verified {len(rows)} (killed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}), "
          f"candidates touched {len(per)}; screened candidates {len(sc)} (with a partner-alone derivation "
          f"{sum(1 for v in sc.values() if v[0])}, with a joint-only derivation {sum(1 for v in sc.values() if v[1])})")
    md = collections.Counter((r["mode"], bool(r.get("accepted"))) for r in rows)
    print("verified pairs by (mode, accepted):", {f"{k[0]}:{'accepted' if k[1] else 'rejected'}": v for k, v in sorted(md.items())})
    al = [ci for ci, t in per.items() if (t["alone"] or t["joint"]) and
          (cands[ci]["kind"] == "trivial-alarm" or "TRIVIAL" in cands[ci].get("status", ""))]
    print("CONSISTENCY ALARMS (an accepted law on a TRIVIAL column):", len(al))
    for name, sel in (("settled by a partner ALONE (an implication from the partner's home law)", lambda t: bool(t["alone"])),
                      ("with a JOINT-ESSENTIAL hit", lambda t: bool(t["joint"])),
                      ("with ONLY joint-essential hits", lambda t: bool(t["joint"]) and not t["alone"])):
        hit = [ci for ci, t in per.items() if sel(t)]
        cls = {cands[ci]["class_key"] for ci in hit}
        opn = {cands[ci]["class_key"] for ci in hit if cands[ci].get("open")}
        st = collections.Counter(cands[ci]["status"] for ci in hit)
        print(f"candidates {name}: {len(hit)} on {len(cls)} classes; open classes {len(opn)}; by ALPS status {dict(st)}")
    pc = collections.Counter(p for t in per.values() for p in t["joint"])
    print(f"partners in joint-essential hits: {len(pc)}; most used {pc.most_common(5)}")


def cmd_run(a):
    from p8 import serendip10 as S10
    from p9 import pool9
    Cd = json.loads((LAB / a.cands).read_text(encoding="utf-8"))
    Lb = json.loads((LAB / a.lib).read_text(encoding="utf-8"))
    cands, lib = Cd["cands"], Lb["library"]
    d = D3 / Cd["universe"]
    progs = {p["pid"]: p["text"] for p in json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]}
    for it in lib:
        it["canon"] = S10.canon_program(it["text"])
    _G.update(cands=cands, lib=lib, progs=progs, clauses=[S10.parse_clauses(it["text"]) for it in lib])
    order = list(range(len(cands)))
    if a.only:
        order = [i for i in order if cands[i]["kind"] == a.only]
    if a.limit:
        order = order[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "cands": a.cands, "cands_sha256": sha(LAB / a.cands),
                                 "lib": a.lib, "lib_sha256": sha(LAB / a.lib), "library": len(lib),
                                 "candidates": len(order), "light": LIGHT, "wcheck_settings": WCFG,
                                 "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/partner.py", "p9/implies.py",
                                                                      "p9/wcheck.py")}}) + "\n")
    done = {(r["ci"], r["j0"]) for r in prev if "ci" in r}
    todo = [(i, j0, min(j0 + CHUNK, len(lib))) for i in order for j0 in range(0, len(lib), CHUNK)
            if (i, j0) not in done]
    random.Random(a.seed).shuffle(todo)
    print(f"{now()} {len(order)} candidates x {len(lib)} partners in chunks of {CHUNK}: {len(done)} chunks done, "
          f"{len(todo)} to do; wall {a.wall} s", flush=True)
    fh = out.open("a", encoding="utf-8")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            c = cands[item[0]]
            res = {"ci": item[0], "j0": item[1], "j1": item[2], "pid": c["pid"], "ol": c["ol"], "kind": c["kind"],
                   "tried": 0, "alone_mainline": 0, "alone": [], "joint_mainline": 0, "joint_wcheck": 0, "joint": [],
                   **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    t0 = time.time()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task, on_result=on_result)
    fh.close()
    print(f"{now()} this call: {dn} chunks, {k} killed at {a.per_task} s, {'wall limit' if st else 'complete'}, "
          f"{time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    Cd = json.loads((LAB / a.cands).read_text(encoding="utf-8"))
    cands = Cd["cands"]
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "ci" in r]
    per = {}
    for r in rows:
        t = per.setdefault(r["ci"], {"kind": r["kind"], "chunks": 0, "killed": 0, "tried": 0, "alone_mainline": 0,
                                     "alone": [], "joint_mainline": 0, "joint_wcheck": 0, "joint": [], "secs": 0.0})
        t["chunks"] += 1
        t["killed"] += 1 if (r.get("killed") or r.get("crashed")) else 0
        for k in ("tried", "alone_mainline", "joint_mainline", "joint_wcheck"):
            t[k] += r.get(k, 0)
        t["alone"] += r.get("alone", [])
        t["joint"] += r.get("joint", [])
        t["secs"] += r.get("secs", 0)
    print(f"file {a.out}: started {head.get('time')}, candidates touched {len(per)} of {head.get('candidates')}, "
          f"chunks {len(rows)}, library {head.get('library')}, wcheck {str(head.get('sha256', {}).get('p9/wcheck.py'))[:12]}")
    tab = collections.defaultdict(collections.Counter)
    for ci, t in per.items():
        z = tab[t["kind"]]
        z["candidates"] += 1
        z["chunks killed"] += t["killed"]
        z["pairs tried"] += t["tried"]
        z["partner alone: derivation"] += t["alone_mainline"]
        z["partner alone: wcheck accepts"] += len(t["alone"])
        z["joint: derivation"] += t["joint_mainline"]
        z["joint: wcheck accepts"] += t["joint_wcheck"]
        z["joint-essential hits"] += len(t["joint"])
        z["candidates completed by a partner alone"] += 1 if t["alone"] else 0
        z["candidates with a joint-essential hit"] += 1 if t["joint"] else 0
        z["candidates with ONLY joint-essential hits"] += 1 if t["joint"] and not t["alone"] else 0
        z["cpu s"] += int(t["secs"])
    for k in sorted(tab):
        print(f"[{k}]")
        for c, v in tab[k].items():
            print(f"    {c:48} {v}")
    al = sum(len(t["alone"]) + len(t["joint"]) for ci, t in per.items()
             if t["kind"] == "trivial-alarm" or "TRIVIAL" in cands[ci].get("status", ""))
    print("CONSISTENCY ALARMS (an accepted law on a TRIVIAL column):", al)
    for name, sel in (("completed by a partner alone", lambda t: bool(t["alone"])),
                      ("joint-essential hit", lambda t: bool(t["joint"])),
                      ("ONLY joint-essential hits", lambda t: bool(t["joint"]) and not t["alone"])):
        hit = [ci for ci, t in per.items() if t["kind"] == "undecided" and sel(t)]
        cls = {cands[ci]["class_key"] for ci in hit}
        opn = {cands[ci]["class_key"] for ci in hit if cands[ci].get("open")}
        noown = {cands[ci]["class_key"] for ci in hit if cands[ci].get("open") and cands[ci].get("own_program") is False}
        st = collections.Counter(cands[ci]["status"] for ci in hit)
        print(f"undecided candidates, {name}: {len(hit)} on {len(cls)} classes; open classes {len(opn)}; open classes "
              f"without a program of their own {len(noown)}; by ALPS status {dict(st)}")
    pc = collections.Counter(h["partner"] for t in per.values() if t["kind"] == "undecided" for h in t["joint"])
    print(f"partners in joint-essential hits: {len(pc)}; most used {pc.most_common(5)}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.partner")
    ap.add_argument("cmd", choices=["cands", "run", "table", "screen", "verify", "vtable"])
    ap.add_argument("--universe", default="dev", choices=["dev", "main"])
    ap.add_argument("--cands", default="runs9/partner/dev_cands.json")
    ap.add_argument("--lib", default="runs9/joint/dev_lib.json")
    ap.add_argument("--out", default="")
    ap.add_argument("--trivial", type=int, default=400)
    ap.add_argument("--only", default="")
    ap.add_argument("--select", default="", help="JSON list of candidate indices to restrict to")
    ap.add_argument("--screen", default="", help="screen file (for verify / vtable)")
    ap.add_argument("--want", type=int, default=3)
    ap.add_argument("--per-round", dest="per_round", type=int, default=8)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=40.0)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd == "cands":
        a.out = a.out or a.cands
        cmd_cands(a)
    elif a.cmd == "run":
        cmd_run(a)
    elif a.cmd == "screen":
        cmd_screen(a)
    elif a.cmd == "verify":
        cmd_verify(a)
    elif a.cmd == "vtable":
        cmd_vtable(a)
    else:
        cmd_table(a)


if __name__ == "__main__":
    main()
