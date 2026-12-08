"""p8/fincollapse_v4.py -- role A1 (swarm 2026-11-20), engine v4: FININV on identified instances.

Mathematics.  FININV (p8/fincollapse_prover.py): from a proved  v = R  (v a variable of R) and a subterm f of R that
covers v (every occurrence of v in R lies inside an occurrence of f), conclude  f{v := R[f := v]} = v  in every
FINITE model.  The rule is not stable under instantiation: for a substitution sigma that IDENTIFIES variables other
than v, the instance  v = R.sigma  is proved too, and R.sigma can have covering subterms f' that are not images of
covering subterms of R (two different subterms g1, g2 of R with g1.sigma = g2.sigma = f' that together cover v).
Completion never derives such instances by itself (they are subsumed by v = R and deleted), so FININV never sees
them.  v4 adds, for every activated equation with a variable side and at most `ident_maxvars` other variables, every
set partition sigma of those variables (one representative per block, identity excluded):
    instance   v = R.sigma          justified as a chain of one root step with the parent and substitution sigma;
    conclusion f'{v := R.sigma[f' := v]} = v   for every covering subterm f' of R.sigma that is NOT g.sigma for a
               covering subterm g of R (those conclusions are instances of plain FININV conclusions).
Both are ordinary steps for the independent checker (p8/fincollapse_check.py) and the Lean emitter
(p8/fincollapse_lean.py); nothing new is trusted.  Option `ident_with_v`: the partitions may also put other variables
in the block of v (sigma(y) = v), still a substitution instance of the proved equation.

Development only on non-target laws (p8/fincollapse_data.py sets); targets only with settings frozen in FROZEN4
before the run, provenance first (p8/fincollapse_run2.py ledger for the session cap).
CLI (from lab/):
  python -m p8.fincollapse_v4 one --law "..." [--portfolio 26:10,34:10] [--no-dual]
  python -m p8.fincollapse_v4 dev --set austin10|nofin|hasfin|trivial|failed:<dev file> --tag v4a [--portfolio ..]
                                  [--n N] [--no-dual] [--with-v]
  python -m p8.fincollapse_v4 targets --set open11 --budget S          (frozen FROZEN4 settings)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path

from protected.phase5.terms5 import dual, parse_law, show_law
from p8 import fincollapse as F
from p8 import fincollapse_check as CHK
from p8 import fincollapse_data as D
from p8 import fincollapse_prover as P

V4_DEFAULT = {"ident": True, "ident_maxvars": 5, "ident_max": 600, "ident_with_v": False}


def set_partitions(items: list):
    """all set partitions of items, as lists of blocks (each block a list, in order of first element)"""
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def covers(R, v) -> set:
    """non-variable subterms f of R at non-root positions such that every occurrence of v in R lies in an f"""
    nv = P.occ(R, {}).get(v, 0)
    cnt: dict = {}
    for pos, sub in P.fpos(R):
        if pos and v in P.tvars(sub):
            cnt[sub] = cnt.get(sub, 0) + 1
    return {f for f, c in cnt.items() if not P.is_var(f) and c * P.occ(f, {})[v] == nv}


class Prover4(P.Prover):
    def __init__(self, law, cfg=None, hints=None):
        super().__init__(law, cfg, hints)
        for k, v in V4_DEFAULT.items():
            self.cfg.setdefault(k, v)
        self.stats["ident_inst"] = 0
        self.stats["ident_fininv"] = 0

    def fininv(self, eid):
        super().fininv(eid)
        if not self.cfg.get("ident"):
            return
        e = self.eqs[eid]
        for vside, v, R in ((0, e.l, e.r), (1, e.r, e.l)):
            if not P.is_var(v) or v not in P.tvars(R):
                continue
            others = sorted(P.tvars(R) - {v})
            if not others or len(others) > self.cfg["ident_maxvars"]:
                continue
            base = covers(R, v)
            items = others + ([v] if self.cfg.get("ident_with_v") else [])
            for part in set_partitions(items):
                if all(len(b) == 1 for b in part):
                    continue
                sigma = {}
                for b in part:
                    rep = v if v in b else b[0]
                    for y in b:
                        if y != rep:
                            sigma[y] = rep
                if v in sigma:
                    continue
                R2 = P.subst(R, sigma)
                img = {P.subst(g, sigma) for g in base}
                new = [f for f in covers(R2, v) if f not in img]
                if not new:
                    continue
                if self.stats["ident_fininv"] >= self.cfg["ident_max"]:
                    return
                full = {x: sigma.get(x, x) for x in P.tvars(e.l) | P.tvars(e.r)}
                l2, r2 = (v, R2) if vside == 0 else (R2, v)
                iid = self.register(l2, r2, ("chain", [((), eid, 1, full)]))
                self.stats["ident_inst"] += 1
                for f in sorted(new, key=P.size):
                    newl = P.subst(f, {v: P.replace_all(R2, f, v)})
                    if P.size(newl) > self.cfg["max_size"]:
                        continue
                    fid = self.register(newl, v, ("fininv", iid, vside, f))
                    self.stats["fininv"] += 1
                    self.stats["ident_fininv"] += 1
                    self.add_candidate(newl, v, ("ref", fid), bonus=self.cfg["fininv_bonus"])
                    self.check_time()


def prove4(law, cfg=None, hints=None) -> dict:
    return Prover4(law, cfg, hints).run()


def _portfolio(law, cfgs, hl):
    tried = []
    res = None
    for i, c in enumerate(cfgs):
        res = F.run_big_stack(prove4, law, c, hl)
        if res["status"] == "collapse":
            res["stats"]["portfolio_index"] = i
            if tried:
                res["stats"]["portfolio_failed"] = tried
            return res, i
        tried.append({"status": res["status"], **res["stats"]})
    res["stats"]["portfolio_failed"] = tried[:-1]
    return res, None


def prove_text(law_text: str, cfg, try_dual: bool = True) -> tuple:
    law = parse_law(law_text)
    canon_text = show_law(law)
    cfgs = cfg if isinstance(cfg, list) else [cfg or {}]
    t0 = time.perf_counter()
    res, _ = _portfolio(law, cfgs, [])
    side = "law"
    if res["status"] != "collapse" and try_dual:
        res2, _ = _portfolio(dual(law), cfgs, [])
        if res2["status"] == "collapse":
            res2["proof"] = F.mirror_proof(res2["proof"])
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


def run_set(name, rows, out: Path, cfg, try_dual, proof_dir: Path, budget_s=None, meta=None):
    out.parent.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)
    done = F._done_ids(out)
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
            print(F.now(), "budget reached", round(spent, 1), "s", flush=True)
            break
        if not F.on_ac():
            print(F.now(), "on battery: stopping", flush=True)
            break
        c0 = time.process_time()
        row, proof = prove_text(text, cfg, try_dual)
        cpu = time.process_time() - c0
        spent += cpu
        row = {"id": rid, "set": name, "held_out": D.held_out(text), **row, "cpu_s": round(cpu, 3), "at": F.now()}
        if meta:
            row.update(meta)
        if proof is not None:
            pf = proof_dir / f"{rid.replace(':', '_')}.json"
            pf.write_text(json.dumps({"law": row["law"], "proof": proof}), encoding="utf-8")
            row["proof_file"] = str(pf.relative_to(F.LAB))
            row["proof_sha256"] = hashlib.sha256(pf.read_bytes()).hexdigest()
        with out.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row) + "\n")
        st = row["stats"]
        print(F.now(), rid, row["status"], row.get("side"), row.get("checked"), row["secs"], "s",
              "identF", st.get("ident_fininv"), flush=True)
    return spent


# settings for target runs: written here BEFORE any target run of v4 (frozen; a change needs a new tag).
# Basis (development, 2026-11-20 16:04-16:10): austin10 10/10 unchanged; on the 10 nofin development laws that v3 + the
# portfolio left unproved, v4a proved 1 (alps06134, by a FININV step on an identified instance).  The dual side is
# dropped (it helped once in 206 development law runs, and it halves the budget per side under the CPU cap).
FROZEN4 = {"tag": "v4a",
           "cfg": {"open11": [{"max_size": 26, "time": 10.0, "ident": True, "ident_with_v": False},
                              {"max_size": 34, "time": 10.0, "ident": True, "ident_with_v": False}]},
           "try_dual": {"open11": False}}


def run_targets(which: str, budget: float):
    """frozen FROZEN4 settings; provenance first; resumable; shares the A1 session ledger (p8/fincollapse_run2.py)"""
    from p8 import fincollapse_run2 as R2
    if which != "open11":
        raise SystemExit("set must be open11")
    rows = D.open11()
    cfg = [dict(c) for c in FROZEN4["cfg"][which]]
    tag = FROZEN4["tag"]
    try_dual = FROZEN4["try_dual"][which]
    out = F.OUT / f"tgt_{which}_{tag}.jsonl"
    prov = F.OUT / f"tgt_{which}_{tag}.provenance.json"
    if not prov.exists():
        hashes = F.code_hashes()
        hashes["fincollapse_v4.py"] = hashlib.sha256((F.LAB / "p8" / "fincollapse_v4.py").read_bytes()).hexdigest()
        prov.write_text(json.dumps({
            "written": F.now(), "role": "A1", "set": which, "tag": tag, "engine": "v4 (FININV on identified instances)",
            "cfg": cfg, "try_dual": try_dual, "defaults": {**P.DEFAULT, **V4_DEFAULT}, "code_sha256": hashes,
            "inputs": [{"id": r[0], "law": r[1]} for r in rows],
            "note": "symbolic engine, no model or adapter; settings frozen after development on non-target laws"},
            indent=1), encoding="utf-8")
    s = R2.spent_all()
    left = R2.CAP - s["total"]
    own = 0.0
    if out.exists():
        own = sum(json.loads(x).get("cpu_s", 0.0) for x in out.read_text(encoding="utf-8").splitlines() if x.strip())
    allow = min(left, budget)
    print(F.now(), which, tag, "ledger", s, "left under the cap", round(left, 1), "this command", round(allow, 1),
          flush=True)
    if allow <= 0:
        return
    per_law = sum(c["time"] for c in cfg) * (2 if try_dual else 1) + 5.0
    run_set(which, [(r[0], r[1]) for r in rows], out, cfg, try_dual, F.OUT / "proofs" / f"tgt_{which}_{tag}",
            own + allow - per_law, {"tag": tag, "frozen": True, "engine": "v4"})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--law")
    ap.add_argument("--set")
    ap.add_argument("--n", type=int, default=None)
    ap.add_argument("--tag", default="v4a")
    ap.add_argument("--portfolio", default="26:10,34:10")
    ap.add_argument("--no-dual", action="store_true")
    ap.add_argument("--with-v", action="store_true")
    ap.add_argument("--no-ident", action="store_true")
    ap.add_argument("--budget", type=float, default=None)
    a = ap.parse_args()
    extra = {"ident": not a.no_ident, "ident_with_v": a.with_v}
    cfg = [{"max_size": int(p.split(":")[0]), "time": float(p.split(":")[1]), **extra} for p in a.portfolio.split(",")]
    if a.cmd == "one":
        row, proof = prove_text(a.law, cfg, not a.no_dual)
        print(json.dumps(row, indent=1))
    elif a.cmd == "dev":
        if a.set.startswith("failed:"):
            src = F.LAB / a.set.split(":", 1)[1]
            assert "tgt_" not in src.name, "development files only"
            rows = [(r["id"], r["law"]) for r in (json.loads(x) for x in src.read_text(encoding="utf-8").splitlines()
                                                    if x.strip()) if not (r["status"] == "collapse" and r.get("checked"))]
            name = "fail_" + src.stem.replace("dev_", "")
        else:
            rows = F.SETS[a.set](a.n)
            name = a.set
        out = F.OUT / f"dev4_{name}_{a.tag}.jsonl"
        meta = {"tag": a.tag, "cfg": cfg, "try_dual": not a.no_dual, "engine": "v4"}
        run_set(name, rows, out, cfg, not a.no_dual, F.OUT / "proofs" / f"v4_{name}_{a.tag}", a.budget, meta)
    elif a.cmd == "targets":
        run_targets(a.set, a.budget if a.budget is not None else 250.0)
    else:
        raise SystemExit("unknown command")


if __name__ == "__main__":
    main()
