"""p9.joint: joint clause models (programs whose clauses read as two different laws) and what they settle.

WHY (statement C, NOTEBOOK 2026-11-30).  A program all of whose clauses read as consequences of one law H can only
satisfy consequences of H.  A hit on a law that is NOT a consequence of the home law needs a program whose clauses
read as more than one law.  The first such family: Q = {c_i, c_j}, two certified one-clause programs with home laws
H_i and H_j.  If Q is functional and M_Q satisfies H_i and H_j (wcheck), M_Q is a nontrivial infinite model of the
conjunction, and every law of Cn(H_i, H_j) is settled.  A law that holds in M_Q and fails in both M_{c_i} and
M_{c_j} is a JOINT-ONLY hit: by statement C it is a consequence of neither home law alone.

  python -m p9.joint lib   --universe dev|main --out runs9/joint/<u>_lib.json
  python -m p9.joint run   --lib runs9/joint/<u>_lib.json --out runs9/joint/<name>.jsonl [--wall 280] [--seed 0]
  python -m p9.joint table --lib ... --out ...

lib: the library (one-clause definitional programs whose reading is a recorded home law, with that law), the list
of oriented laws the theories are measured on, and each program's own decided theory at the generic assignment
(D3's stage A; exact for a program that satisfies its reading).
run: random pairs i < j.  (1) clause6.check_F on the union; (2) wcheck of both home laws in the union; (3) stage A
of the union on all laws; joint-only = decided passes of the union that neither program passes or leaves unknown;
(4) wcheck of every joint-only law in the union (at most 40 per pair).  An accepted joint-only law on a column that
is TRIVIAL is a CONSISTENCY ALARM; a home consequence that the union definitely rejects is recorded as a loss
(it would contradict the acceptance of the home law).
Symbolic: no model, no learning.  Human-written machinery: this module, p9.wcheck (2026-11-30), serendip10 (D3).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import os
import random
import signal
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
D3 = LAB / "runs8" / "swarm" / "D3"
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


# -------------------------------------------------------------------------------------------------------- library
def cmd_lib(a):
    from protected.phase5.terms5 import dual, law_key, parse_law, show_law
    from p8 import serendip10 as S10
    from p9.conserv import program_readings
    d = D3 / a.universe
    U = json.loads((d / "universe.json").read_text(encoding="utf-8"))
    P = json.loads((d / "programs.json").read_text(encoding="utf-8"))["programs"]
    lib, seen = [], set()

    def add(lid, text, home_law, src):
        rd = program_readings(text)
        if len(rd) != 1 or rd[0] is None:
            return
        if law_key(rd[0]) != law_key(home_law):
            return
        ck = S10.canon_program(text)
        if ck in seen:
            return
        seen.add(ck)
        lib.append({"lid": lid, "text": text, "home": show_law(home_law), "src": src})
    for p in P:
        for o in p["origins"]:
            L = parse_law(o["law"])
            add(p["pid"], p["text"], L if o["orientation"] == "law" else dual(L), "D3:" + a.universe)
    olaws = [{"law": o["law"], "tag": "+".join(sorted({x["status"] for x in U["columns"][o["col"]]["alps"]}) or
                                              (["open"] if (U["columns"][o["col"]]["hunt"] or
                                                            U["columns"][o["col"]]["open_all"]) else ["other"])),
              "open": bool(U["columns"][o["col"]]["hunt"] or U["columns"][o["col"]]["open_all"]),
              "col": o["col"]} for o in U["olaws"]]
    if a.universe == "dev":
        known = {law_key(parse_law(o["law"])) for o in olaws}
        ncol = 1 + max(o["col"] for o in olaws)
        for r in rj(LAB / "runs9" / "msweep" / "dev_hard.jsonl"):
            if "id" not in r:
                continue
            L = parse_law(r["law"])
            if r.get("w"):
                add("M" + r["id"], r["w"]["program"], L if r["w"]["orientation"] == "law" else dual(L), "msweep:dev-hard")
            for LL in (L, dual(L)):
                if law_key(LL) not in known:
                    known.add(law_key(LL))
                    olaws.append({"law": show_law(LL), "tag": "devpool:HARD" + (":mask" if r.get("w") else ":nomask"),
                                  "open": False, "col": ncol})
            ncol += 1
    # each program's own decided theory at the generic assignment
    D = S10.Dag({"olaws": olaws})
    t0 = time.time()
    for it in lib:
        passes, unks, _, _, _ = S10.stage_a_program(D, S10.Prog(it["text"]))
        D.T.truncate(D.N)
        it["pass"], it["unk"] = passes, unks
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({"written": now(), "universe": a.universe, "library": lib, "olaws": olaws}), encoding="utf-8")
    tags = collections.Counter(o["tag"] for o in olaws)
    print(f"library {len(lib)} one-clause programs ({dict(collections.Counter(i['src'] for i in lib))}); "
          f"{len(olaws)} oriented laws {dict(tags)}; own theories in {time.time() - t0:.1f} s; "
          f"sha256 {sha(out)[:16]}")
    hf = sum(1 for it in lib if any(olaws[j]["law"] == it["home"] for j in it["pass"]))
    print(f"programs whose own home law is a decided pass of their stage A: {hf} of {len(lib)}")


# ------------------------------------------------------------------------------------------------------------ run
_G = {}


def _task(pair):
    i, j = pair
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from p8 import serendip10 as S10
    from p9.wcheck import wcheck
    lib, olaws, D = _G["lib"], _G["olaws"], _G["D"]
    a, b = lib[i], lib[j]
    text = a["text"] + " ; " + b["text"]
    c0 = time.process_time()
    rec = {"i": i, "j": j, "functional": False, "joint": False}
    try:
        clauses = S10.parse_clauses(text)
        # 14:5x: the two home laws first (their rejections are fast), functionality last and once: check_F was the
        # cost of the first call (about 2 s a pair, 55 pairs beyond 30 s).  The verdict "joint" is the same
        # conjunction: functional and both home laws accepted.
        ha, _, _ = wcheck(parse_law(a["home"]), clauses, assume_functional=True, **WCFG)
        rec["home_i"] = bool(ha)
        if not ha:
            rec["functional"] = None
            rec["secs"] = round(time.process_time() - c0, 3)
            return rec
        hb, _, _ = wcheck(parse_law(b["home"]), clauses, assume_functional=True, **WCFG)
        rec["home_j"] = bool(hb)
        if not hb:
            rec["functional"] = None
            rec["secs"] = round(time.process_time() - c0, 3)
            return rec
        okF, _ = C.check_F(clauses)
        rec["functional"] = bool(okF)
        if not okF:
            rec["secs"] = round(time.process_time() - c0, 3)
            return rec
        rec["joint"] = True
        passes, unks, _, _, model = S10.stage_a_program(D, S10.Prog(text))
        D.T.truncate(D.N)
        single_ok = set(a["pass"]) | set(a["unk"]) | set(b["pass"]) | set(b["unk"])
        rec["pass"] = len(passes)
        rec["unk"] = len(unks)
        rec["lost"] = sorted((set(a["pass"]) | set(b["pass"])) - set(passes) - set(unks))[:20]
        jo = [k for k in passes if k not in single_ok]
        rec["joint_only_stageA"] = len(jo)
        hits = []
        for k in jo[:40]:
            ok, info, _ = wcheck(parse_law(olaws[k]["law"]), clauses, assume_functional=True, **WCFG)
            hits.append({"ol": k, "law": olaws[k]["law"], "tag": olaws[k]["tag"], "accepted": bool(ok)})
        rec["hits"] = hits
    except RecursionError:
        rec["error"] = "recursion"
    except Exception as e:                                   # noqa: BLE001
        rec["error"] = repr(e)[:200]
    rec["secs"] = round(time.process_time() - c0, 3)
    return rec


def cmd_run(a):
    from p8 import serendip10 as S10
    from p9 import pool9
    L = json.loads((LAB / a.lib).read_text(encoding="utf-8"))
    lib, olaws = L["library"], L["olaws"]
    _G.update(lib=lib, olaws=olaws, D=S10.Dag({"olaws": olaws}))
    pairs = list(itertools.combinations(range(len(lib)), 2))
    random.Random(a.seed).shuffle(pairs)
    if a.limit:
        pairs = pairs[:a.limit]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {(r["i"], r["j"]) for r in prev if "i" in r}
    if not prev:
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"header": True, "time": now(), "lib": a.lib, "lib_sha256": sha(LAB / a.lib),
                                 "library": len(lib), "olaws": len(olaws), "pairs_total": len(pairs), "seed": a.seed,
                                 "wcheck_settings": WCFG, "host": os.uname().nodename, "python": sys.version.split()[0],
                                 "sha256": {f: sha(LAB / f) for f in ("p9/joint.py", "p9/wcheck.py",
                                                                      "p8/serendip10.py")}}) + "\n")
    todo = [p for p in pairs if p not in done]
    print(f"{now()} library {len(lib)}, {len(pairs)} pairs, {len(done)} done, {len(todo)} to do; wall {a.wall} s", flush=True)
    fh = out.open("a", encoding="utf-8")
    t0 = time.time()

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"i": item[0], "j": item[1], "functional": None, "joint": False, **res}
        fh.write(json.dumps(res) + "\n")
    done_n, killed, stopped = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.per_task,
                                        on_result=on_result)
    fh.close()
    print(f"{now()} this call: {done_n} pairs finished, {killed} killed at {a.per_task} s, "
          f"{'wall limit reached' if stopped else 'all pairs done'}, {time.time() - t0:.1f} s", flush=True)
    cmd_table(a)


def cmd_table(a):
    L = json.loads((LAB / a.lib).read_text(encoding="utf-8"))
    lib = L["library"]
    rows = rj(LAB / a.out)
    head = rows[0] if rows and rows[0].get("header") else {}
    rows = [r for r in rows if "i" in r]
    n = len(rows)
    fun = [r for r in rows if r["functional"]]
    joint = [r for r in rows if r["joint"]]
    stage = collections.Counter("killed/crashed" if (r.get("killed") or r.get("crashed")) else
                                "joint model" if r["joint"] else
                                "home law i fails" if r.get("home_i") is False else
                                "home law j fails" if r.get("home_j") is False else
                                "both home laws hold, not functional" if r["functional"] is False else "other"
                                for r in rows)
    print("pairs by outcome (v2 pipeline: home laws first, functionality last):", dict(stage))
    print(f"file {a.out}: started {head.get('time')}, pairs examined {n} of {head.get('pairs_total')}, library "
          f"{head.get('library')}, laws {head.get('olaws')}, wcheck {str(head.get('sha256', {}).get('p9/wcheck.py'))[:12]}")
    print(f"pairs {n} | killed or crashed {sum(1 for r in rows if r['functional'] is None)} | functional {len(fun)} "
          f"({100 * len(fun) / max(1, n):.1f} %) | both home laws hold (joint model) {len(joint)} "
          f"({100 * len(joint) / max(1, len(fun)):.1f} % of functional) | errors {sum(1 for r in rows if r.get('error'))}")
    one = sum(1 for r in fun if not r["joint"] and (r.get("home_i") or r.get("home_j")))
    print(f"functional but only one home law holds: {one}; neither: {len(fun) - len(joint) - one}")
    jo = [r for r in joint if r.get("joint_only_stageA")]
    acc = [(r, h) for r in joint for h in r.get("hits", []) if h["accepted"]]
    print(f"joint models with a joint-only decided pass at the generic assignment: {len(jo)}; "
          f"joint-only laws checked {sum(len(r.get('hits', [])) for r in joint)}, accepted by wcheck {len(acc)} "
          f"in {len({(r['i'], r['j']) for r, _ in acc})} joint models, {len({h['law'] for _, h in acc})} distinct oriented laws")
    bt = collections.Counter(h["tag"] for _, h in acc)
    print("accepted joint-only laws by tag:", dict(bt))
    print("CONSISTENCY ALARMS (accepted joint-only law on a TRIVIAL column):", sum(v for k, v in bt.items() if "TRIVIAL" in k))
    print("joint models that definitely reject a consequence of one of their home laws (losses):",
          sum(1 for r in joint if r.get("lost")))
    print(f"cpu {sum(r.get('secs', 0) for r in rows):.0f} s")
    for r, h in acc[:8]:
        print(f"   e.g. {lib[r['i']]['lid']} + {lib[r['j']]['lid']} settle [{h['tag']}] {h['law']}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.joint")
    ap.add_argument("cmd", choices=["lib", "run", "table"])
    ap.add_argument("--universe", default="dev", choices=["dev", "main"])
    ap.add_argument("--lib", default="runs9/joint/dev_lib.json")
    ap.add_argument("--out", default="")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--wall", type=float, default=280.0)
    ap.add_argument("--per-task", dest="per_task", type=float, default=30.0)
    ap.add_argument("--limit", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd == "lib":
        a.out = a.out or a.lib
        cmd_lib(a)
    elif a.cmd == "run":
        cmd_run(a)
    else:
        cmd_table(a)


if __name__ == "__main__":
    main()
