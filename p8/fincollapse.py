"""p8/fincollapse.py -- role A1 (swarm 2026-11-20): finite-collapse engine with Lean certificates.

Question answered for a magma law L:  is every FINITE magma satisfying L trivial?  The engine proves "yes" (it never
proves "no"); a proof is
  1. found by p8/fincollapse_prover.py  (unfailing completion + the finite rule FININV: in a finite magma a one-sided
     inverse is two-sided; see that file for the mathematics),
  2. re-checked step by step by p8/fincollapse_check.py (separate code, no shared term functions),
  3. turned into a Lean 4 + Mathlib file by p8/fincollapse_lean.py and compiled with `lake env lean` (the kernel is
     the acceptor; axioms must be propext, Classical.choice, Quot.sound).
A law with a Lean-verified finite-collapse proof and a nontrivial (infinite) model is an Austin law.

Development (INVARIANTS A1; data in p8/fincollapse_data.py): the ten public Austin laws, ALPS TRIVIAL / HAS_FINITE_MODEL
/ NO_FINITE_MODEL laws whose classes are off the frozen open list and outside the firewall, the phase-5 dev pool.
A proof for a HAS_FINITE_MODEL law is a soundness bug.  Targets run only with the frozen settings FROZEN below.

CLI (from lab/, PYTHONPATH = lab\\compat;lab):
  python -m p8.fincollapse one --law "x = y*(x*(x*(y*(z*z))))" [--time 30] [--lean]
  python -m p8.fincollapse dev --set austin10|trivial|hasfin|nofin|devpool [--n 60] [--time 20] [--tag v1]
  python -m p8.fincollapse lean --rows runs8/swarm/A1/dev_austin10_v1.jsonl [--limit 5]
  python -m p8.fincollapse targets --set open11|hsample [--time T]      (frozen settings; CPU budget is logged)
  python -m p8.fincollapse table
"""
from __future__ import annotations

import argparse
import hashlib
import json
import threading
import time
from pathlib import Path

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import fincollapse_check as CHK
from p8 import fincollapse_data as D
from p8 import fincollapse_lean as LEAN
from p8 import fincollapse_prover as P

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A1"
PROOFS = LAB / "proofs" / "phase8" / "fincollapse"

# settings frozen before any target run (changed only by a new tag, never after a target run).
# v3p = development result of 2026-11-20 (research/swarm_20261120/A1.md): on the 103 nofin development classes
# max_size 26 and max_size 34 each proved 89 at 10 CPU-s per side, their union 92; so the long-budget sets use the
# portfolio [26, 34] (half the time each), the 5-s set uses max_size 26 alone (88 of its 89 within 5 CPU-s).
# The dual side is tried where the budget allows (on development data it helped once in 206 law runs).
FROZEN = {"tag": "v3p",
          "cfg": {"open11": [{"max_size": 26, "time": 20.0}, {"max_size": 34, "time": 20.0}],
                  "hsample": [{"max_size": 26, "time": 5.0}],
                  "table203": [{"max_size": 26, "time": 20.0}, {"max_size": 34, "time": 20.0}]},
          "try_dual": {"open11": True, "hsample": False, "table203": True}}


def now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def on_ac() -> bool:
    from p8 import common as K
    return K.on_ac()


def run_big_stack(fn, *args):
    box = {}

    def target():
        try:
            box["v"] = fn(*args)
        except BaseException as ex:  # noqa: BLE001 - reported to the caller
            box["e"] = ex
    old = threading.stack_size()
    threading.stack_size(64 * 1024 * 1024)
    try:
        th = threading.Thread(target=target)
        th.start()
        th.join()
    finally:
        threading.stack_size(old)
    if "e" in box:
        raise box["e"]
    return box["v"]


def mirror_proof(proof: dict) -> dict:
    """the proof for dual(L) turned into a proof for L: mirror every term, flip every position bit"""
    def mt(text):
        return P.show(P.mirror(_parse(text)))
    out = []
    for e in proof["eqs"]:
        j = dict(e["just"])
        if j["rule"] == "chain":
            j["steps"] = [{"pos": "".join("1" if c == "0" else "0" for c in s["pos"]), "eq": s["eq"], "dir": s["dir"],
                           "sub": {k: mt(v) for k, v in s["sub"].items()}} for s in j["steps"]]
        elif j["rule"] == "fininv":
            j["f"] = mt(j["f"])
        out.append({"id": e["id"], "lhs": mt(e["lhs"]), "rhs": mt(e["rhs"]), "just": j})
    return {**proof, "eqs": out}


def _parse(text: str):
    """prover-format term from a proof string (v0, v1, ... and fully parenthesised products)"""
    t = CHK.parse_term(text)

    def conv(u):
        if isinstance(u, str):
            return int(u[1:])
        return (conv(u[1]), conv(u[2]))
    return conv(t)


def _portfolio(law, cfgs: list, hl: list):
    """run the configurations in order until one finds a collapse; returns (result, index of the config)"""
    tried = []
    res = None
    for i, c in enumerate(cfgs):
        res = run_big_stack(P.prove, law, c, hl)
        if res["status"] == "collapse":
            res["stats"]["portfolio_index"] = i
            if tried:
                res["stats"]["portfolio_failed"] = tried
            return res, i
        tried.append({"status": res["status"], **res["stats"]})
    res["stats"]["portfolio_failed"] = tried[:-1]
    return res, None


def prove_text(law_text: str, cfg=None, try_dual: bool = True, hints: list | None = None) -> dict:
    """search, then independent check.  Returns a row (without the proof) and the proof (or None).
    cfg: one configuration dict or a list of them (a portfolio, tried in order on the law, then on the dual).
    hints: equation texts 's = t' proposed from outside; each is used only after the engine proves it."""
    law = parse_law(law_text)
    canon_text = show_law(law)
    hl = [parse_law(h) for h in (hints or [])]
    cfgs = cfg if isinstance(cfg, list) else [cfg or {}]
    t0 = time.perf_counter()
    res, _ = _portfolio(law, cfgs, hl)
    side = "law"
    if res["status"] != "collapse" and try_dual:
        res2, _ = _portfolio(dual(law), cfgs, [dual(h) for h in hl])
        if res2["status"] == "collapse":
            res2["proof"] = mirror_proof(res2["proof"])
            res2["stats"]["first_try"] = res["stats"]
            res, side = res2, "dual"
        else:
            res["stats"]["dual"] = {"status": res2["status"], **res2["stats"]}
    row = {"law": canon_text, "status": res["status"], "side": side, "stats": res["stats"],
           "secs": round(time.perf_counter() - t0, 3)}
    proof = res.get("proof")
    if proof is not None:
        ok, why = CHK.check(proof, canon_text)
        row["checked"] = ok
        row["check_msg"] = why
        row["n_eqs"] = len(proof["eqs"])
        row["n_fininv"] = proof["n_fininv"]
        row["uses_fininv"] = proof["n_fininv"] > 0
    return row, proof


def _done_ids(path: Path) -> set:
    if not path.exists():
        return set()
    return {json.loads(x)["id"] for x in path.read_text(encoding="utf-8").splitlines() if x.strip()}


def run_set(name: str, rows: list, out: Path, cfg: dict, try_dual: bool, proof_dir: Path, budget_s: float | None = None,
            meta: dict | None = None):
    """rows = [(id, law_text, ...)]; resumable through `out` (jsonl).  Normal priority: on this shared machine a
    below-normal process got about 1 % of a CPU (measured 2026-11-20 13:19); limits are in CPU seconds anyway."""
    out.parent.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)
    done = _done_ids(out)
    spent = 0.0
    if out.exists():
        for x in out.read_text(encoding="utf-8").splitlines():
            if x.strip():
                spent += json.loads(x).get("cpu_s", 0.0)
    for r in rows:
        rid, text = r[0], r[1]
        if rid in done:
            continue
        if budget_s is not None and spent >= budget_s:
            print(now(), "budget reached", round(spent, 1), "s", flush=True)
            break
        if not on_ac():
            print(now(), "on battery: stopping", flush=True)
            break
        c0 = time.process_time()
        row, proof = prove_text(text, cfg, try_dual)
        cpu = time.process_time() - c0
        spent += cpu
        row = {"id": rid, "set": name, "held_out": D.held_out(text), **row, "cpu_s": round(cpu, 3), "at": now()}
        if meta:
            row.update(meta)
        if proof is not None:
            pf = proof_dir / f"{rid.replace(':', '_')}.json"
            pf.write_text(json.dumps({"law": row["law"], "proof": proof}), encoding="utf-8")
            row["proof_file"] = str(pf.relative_to(LAB))
            row["proof_sha256"] = hashlib.sha256(pf.read_bytes()).hexdigest()
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row) + "\n")
        print(now(), rid, row["status"], row.get("side"), row.get("checked"), row["secs"], "s", flush=True)
    return spent


def lean_rows(rows_path: Path, limit: int, out_dir: Path, results: Path, only_fininv: bool = False):
    """emit + compile Lean for checked collapse rows, `limit` certificates per batch file (resumable via `results`)"""
    out_dir.mkdir(parents=True, exist_ok=True)
    done = _done_ids(results)
    todo = []
    for x in rows_path.read_text(encoding="utf-8").splitlines():
        if not x.strip():
            continue
        r = json.loads(x)
        if r["status"] != "collapse" or not r.get("checked") or r["id"] in done:
            continue
        if only_fininv and not r.get("uses_fininv"):
            continue
        todo.append(r)
    todo = todo[:limit]
    if not todo:
        print(now(), "nothing to compile", flush=True)
        return
    if not on_ac():
        print(now(), "on battery: stopping", flush=True)
        return
    items = []
    for r in todo:
        pr = json.loads((LAB / r["proof_file"]).read_text(encoding="utf-8"))
        items.append((r["id"].replace(":", "_"), r["law"], pr["proof"],
                      f"id {r['id']}; proof file {r['proof_file']} sha256 {r['proof_sha256']}"))
    k = len(list(out_dir.glob(f"{rows_path.stem}_batch*.lean")))
    lf = out_dir / f"{rows_path.stem}_batch{k:02d}.lean"
    res = LEAN.batch_compile(items, lf)
    ok_tags = set(res["ok_tags"])
    with results.open("a", encoding="utf-8") as fh:
        for r in todo:
            tag = r["id"].replace(":", "_")
            row = {"id": r["id"], "law": r["law"], "lean_ok": tag in ok_tags, "reason": res["failed"].get(tag, ""),
                   "lean_file": str(Path(res["file"]).relative_to(LAB)), "lean_sha256": res["sha256"],
                   "batch_final_ok": res["final_ok"], "batch_secs": round(res["secs"], 1), "batch_size": len(items),
                   "at": now()}
            fh.write(json.dumps(row) + "\n")
    print(now(), "LEAN batch", lf.name, "ok", len(ok_tags), "of", len(items), "secs", round(res["secs"], 1),
          "final file exit 0:", res["final_ok"], flush=True)


SETS = {
    "austin10": lambda n: D.austin10(),
    "trivial": lambda n: D.alps_dev("TRIVIAL", n, seed=1),
    "hasfin": lambda n: D.alps_dev("HAS_FINITE_MODEL", n, seed=2),
    "nofin": lambda n: D.alps_dev("NO_FINITE_MODEL", n, seed=3),
    "devpool": lambda n: D.dev_pool(n, seed=4),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--law")
    ap.add_argument("--set")
    ap.add_argument("--n", type=int, default=None)
    ap.add_argument("--time", type=float, default=None)
    ap.add_argument("--tag", default="v1")
    ap.add_argument("--cfg", default="{}")
    ap.add_argument("--no-dual", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--rows")
    ap.add_argument("--limit", type=int, default=5)
    ap.add_argument("--heldout", choices=["all", "tune", "held"], default="all")
    ap.add_argument("--budget", type=float, default=None, help="CPU seconds for this command")
    ap.add_argument("--only-fininv", action="store_true")
    ap.add_argument("--no-fininv", action="store_true", help="plain equational completion (valid in every magma)")
    ap.add_argument("--hints", help="JSON file: list of equation texts 's = t' (used only once proved)")
    ap.add_argument("--portfolio", help="max_size:seconds,max_size:seconds,... (a portfolio of configurations)")
    a = ap.parse_args()
    cfg = json.loads(a.cfg)
    if a.time is not None:
        cfg["time"] = a.time
    if a.no_fininv:
        cfg["fininv"] = False
    if a.portfolio:
        cfg = [{**cfg, "max_size": int(p.split(":")[0]), "time": float(p.split(":")[1])}
               for p in a.portfolio.split(",")]
    if a.cmd == "one":
        hints = json.loads(Path(a.hints).read_text(encoding="utf-8")) if a.hints else None
        row, proof = prove_text(a.law, cfg, not a.no_dual, hints)
        print(json.dumps(row, indent=1))
        if proof is not None:
            OUT.mkdir(parents=True, exist_ok=True)
            pf = OUT / "one_last_proof.json"
            pf.write_text(json.dumps({"law": row["law"], "proof": proof}), encoding="utf-8")
            if a.lean and row.get("checked"):
                lf = PROOFS / "one_last.lean"
                lf.write_text(LEAN.certificate(row["law"], proof, "one_last"), encoding="utf-8")
                print(json.dumps(LEAN.compile_lean(lf), indent=1))
    elif a.cmd == "dev":
        if a.set.startswith("failed:"):
            src = LAB / a.set.split(":", 1)[1]
            assert "tgt_" not in src.name, "development files only"
            rows = [(r["id"], r["law"]) for r in (json.loads(x) for x in src.read_text(encoding="utf-8").splitlines()
                                                    if x.strip()) if not (r["status"] == "collapse" and r.get("checked"))]
            a.set = "fail_" + src.stem.replace("dev_", "")
        else:
            rows = SETS[a.set](a.n)
        if a.heldout == "tune":
            rows = [r for r in rows if not D.held_out(r[1])]
        elif a.heldout == "held":
            rows = [r for r in rows if D.held_out(r[1])]
        out = OUT / f"dev_{a.set}_{a.tag}.jsonl"
        meta = {"tag": a.tag, "cfg": cfg, "try_dual": not a.no_dual}
        run_set(a.set, rows, out, cfg, not a.no_dual, OUT / "proofs" / f"{a.set}_{a.tag}", a.budget, meta)
    elif a.cmd == "lean":
        rp = LAB / a.rows
        stem = rp.stem
        lean_rows(rp, a.limit, PROOFS / stem, OUT / f"lean_{stem}.jsonl", a.only_fininv)
    elif a.cmd == "targets":
        run_targets(a.set, a.budget)
    else:
        raise SystemExit(f"unknown command {a.cmd}")


TARGET_BUDGET_S = 1500.0          # the session cap for batch runs on targets: 25 CPU-minutes over all target sets


def code_hashes() -> dict:
    return {f: hashlib.sha256((LAB / "p8" / f).read_bytes()).hexdigest()
            for f in ("fincollapse.py", "fincollapse_prover.py", "fincollapse_check.py", "fincollapse_lean.py",
                      "fincollapse_data.py")}


def run_targets(which: str, budget: float | None):
    """frozen settings; provenance file first; resumable; the CPU budget is shared by all target sets"""
    rows = {"open11": D.open11, "hsample": lambda: D.hsample(100), "table203": D.table203}.get(which, lambda: None)()
    if rows is None:
        raise SystemExit("set must be open11, hsample or table203")
    cfg = [dict(c) for c in FROZEN["cfg"][which]]
    tag = FROZEN["tag"]
    try_dual = FROZEN["try_dual"][which]
    out = OUT / f"tgt_{which}_{tag}.jsonl"
    prov = OUT / f"tgt_{which}_{tag}.provenance.json"
    if not prov.exists():
        prov.write_text(json.dumps({
            "written": now(), "role": "A1", "set": which, "tag": tag, "cfg": cfg, "try_dual": try_dual,
            "defaults": P.DEFAULT, "code_sha256": code_hashes(),
            "inputs": [{"id": r[0], "law": r[1]} for r in rows],
            "note": "symbolic engine, no model or adapter; settings frozen after development on non-target laws"},
            indent=1), encoding="utf-8")
    spent = 0.0
    for p in OUT.glob("tgt_*.jsonl"):          # every target file of every tag counts against the session cap
        for x in p.read_text(encoding="utf-8").splitlines():
            if x.strip():
                spent += json.loads(x).get("cpu_s", 0.0)
    cap = TARGET_BUDGET_S if budget is None else min(budget, TARGET_BUDGET_S)
    left = cap - spent
    print(now(), which, "target CPU spent so far", round(spent, 1), "s; left", round(left, 1), "s", flush=True)
    if left <= 0:
        return
    # run_set counts the CPU of rows already in `out`; give it the budget of this file plus what is left
    own = 0.0
    if out.exists():
        own = sum(json.loads(x).get("cpu_s", 0.0) for x in out.read_text(encoding="utf-8").splitlines() if x.strip())
    # a law is started only if its worst case (both sides at the limit, plus the check) still fits under the cap
    per_law = sum(c["time"] for c in cfg) * (2 if try_dual else 1) + 5.0
    run_set(which, [(r[0], r[1]) for r in rows], out, cfg, try_dual, OUT / "proofs" / f"tgt_{which}_{tag}",
            own + left - per_law, {"tag": tag, "frozen": True})


if __name__ == "__main__":
    main()
