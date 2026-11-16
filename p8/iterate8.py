"""Phase 8: expert-iteration driver for the lemma proposer (the paper's loop D12.1).

One round r is a resumable state machine; every stage is idempotent and is marked in r<r>/stage.json:
  sample   p8.arm8.run with adapter r (in a child process, so that VRAM is free again before the trainer starts);
           the child writes provenance (prov.json, texts_r<k>.json) before any prover call, as arm8 always does
  certify  p8.arm8.certify: a core-Lean certificate for every solved chain
  harvest  the run's states.json -> training rows in the prompt format of p8.steps8, with provenance per row:
             kind "cut": (law, cuts known so far) -> the next proved cut, for every cut Vampire proved
             kind "seq": for a solved chain, the whole lemma sequence of its proofs, thinned exactly as
                         p8.steps8.build thins the base proofs
  merge    base rows + the harvests of rounds 0..r, deduplicated.  Rows of non-target laws always; rows of target
           laws only if their chain is Lean-certified AND --allow-certified-targets is given (INVARIANTS A3);
           the firewall is asserted on the merged set.  Laws with steps8.is_dev go to the held-out rows.
  train    p8.lora8 on the merged rows -> adapter r+1 (a child process)
A JSON ledger (ledger.json) is recomputed from the stored files after every stage (INVARIANTS I6): GPU seconds,
prover seconds, Lean seconds, proposals, distinct candidates, laws solved, rows added.

  python -m p8.iterate8 run --name it1 --model Qwen3-4B --adapter0 artifacts/phase8/step-4B-r0 --rounds 3
  python -m p8.iterate8 run --name dry --dry-run --max-id L0300 --limit 20 --rounds 2 --workers 2 --b 1
  python -m p8.iterate8 status --name it1
  python -m p8.iterate8 harvest --run-dir runs8/arms/<run> --out <file>          (rows of any arm8 run)
--dry-run replaces the GPU steps: the proposer is arm8's symbolic 'rand' generator and the trainer is a no-op, so
the whole loop runs on CPU.  Nothing here loads a model in the driver process.

Consolidated with p8.ttt8 at the 2026-11-16 takeover: harvested rows use ttt8's row format (ttt8.make_row: prompt,
target, law, weight, prov); --weighting ttt replaces the uniform cut rows by ttt8's reward-weighted rows (the same
certified cuts, re-checked against their refutation cores); the merge applies ttt8.admissible (one firewall rule)
and ttt8.materialise (weights -> copies for the unweighted p8.lora8); ledger.json is the ONE cost ledger of the
loop, with ttt8's per-law view, its distinct-candidate metrics and the test-time seconds (r<r>/ttt_secs.json).

Human-written machinery (credit, INVARIANTS A1): this driver, p8.arm8, p8.chain, p8.steps8, p8.lean_cert.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from types import SimpleNamespace

from protected.phase5.terms5 import parse_law, show_law
from p8 import arm8 as A
from p8 import chain as CH
from p8 import common as K
from p8 import steps8 as S
from p8 import tptp as T
from p8 import ttt8 as TT

ROOT = K.LAB / "runs8" / "iterate"
STAGES = ("sample", "certify", "harvest", "merge", "train")
CFG_KEYS = ("name", "dry_run", "set", "max_id", "ids_file", "limit", "holdout", "targets_ok", "allow_certified_targets",
            "model", "adapter0", "adapter_root", "seed", "k", "T", "max_new", "max_size", "arm_rounds", "sub_legs",
            "patience", "b", "budget", "chunk", "tok_budget", "workers", "carry_cuts", "resample_solved",
            "base_rows", "base_dev", "unsolved", "per_law_cap", "per_law_seq", "proof_lemmas", "max_factor", "new_repeat",
            "steps", "batch", "lora_r", "lr", "warm_start", "steps_round", "rounds", "weighting", "new_frac")


# ------------------------------------------------------------------ small helpers
def _load(p, default=None):
    p = Path(p)
    return json.loads(p.read_text()) if p.exists() else default


def _dump(p, obj, indent=1):
    p = Path(p)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(obj, indent=indent))
    os.replace(tmp, p)                                              # atomic: a killed driver never leaves half a file


def rel(p) -> str:
    try:
        return str(Path(p).resolve().relative_to(K.LAB.resolve())).replace("\\", "/")
    except ValueError:
        return str(p)


def lab_path(s) -> Path:
    return K.LAB / s                                                # an absolute s stays absolute


def row_sha(row) -> str:
    return hashlib.sha1((row["prompt"] + "\x00" + row["target"]).encode()).hexdigest()[:16]


def norm_text(w: str) -> str:
    return show_law(parse_law(w))


# ------------------------------------------------------------------ harvest
def full_sequence(state: dict, with_proof_lemmas=True) -> tuple:
    """the lemma sequence of a chain in proof order: for every leg the equations Vampire derived inside the leg's
    proof (p8.tptp.proof_lemmas: consequences of the law and the earlier cuts) and then the cut the leg proved.
    `state` is one raw entry of states.json.  Returns (list of equation texts, number of unparsable proofs)."""
    law_c = norm_text(state["law"])
    out, seen, bad = [], {law_c, "x = y"}, 0

    def add(w):
        if w not in seen:
            seen.add(w)
            out.append(w)
    for g, proof in state["proofs"]:
        if with_proof_lemmas:
            try:
                for e, _, _ in T.proof_lemmas(proof):
                    add(show_law(e))
            except Exception:
                bad += 1
        if g is not None:
            add(norm_text(g))
    return out, bad


def harvest_run(run_dir, rnd: int, per_law_seq=8, with_proof_lemmas=True, max_factor=2.0, weighting="uniform") -> dict:
    """states.json (+ lean_report.json) of one arm8 run -> {"rows": [ttt8.make_row rows], "stats"}.
    Every target is an equation Vampire proved from the law and earlier proved cuts; nothing else is emitted.
    weighting "uniform": one row per new cut, (law, cuts so far) -> cut, weight 1.  weighting "ttt": the cut rows are
    p8.ttt8's reward-weighted rows (cuts whose stored refutation core checks out; proposal and chain contexts; per-law
    cap).  In both modes a solved chain also gives its whole lemma sequence ("seq" rows, weight 1)."""
    if weighting not in ("uniform", "ttt"):
        raise ValueError(f"weighting {weighting!r}")
    run_dir = Path(run_dir)
    raw = _load(run_dir / "states.json", {})
    lean = _load(run_dir / "lean_report.json", {})
    rows, st = [], Counter()
    weighted = defaultdict(list)
    if weighting == "ttt" and raw:
        run = TT.load_run(run_dir)
        wrows, winfo = TT.build_rows(TT.cut_facts(run))
        st["ttt_dropped_uncertified"] = run.get("dropped", 0)
        for r in wrows:
            weighted[r["prov"]["law_id"]].append(r)
    for i in sorted(raw):
        s = raw[i]
        law = s["law"]
        cuts = [norm_text(c) for c in s["cuts"]]
        cert = lean.get(i, {})
        lean_ok = bool(cert.get("lean_ok")) and bool(s["solved"])
        base = {"law_id": i, "round": rnd, "run": rel(run_dir), "solved": bool(s["solved"]), "lean_ok": lean_ok,
                "lean_sha256": cert.get("sha256") if lean_ok else None}
        st["laws"] += 1
        st["solved"] += bool(s["solved"])
        st["with_cut"] += bool(cuts)
        lim = max_factor * S.eq_size(law) if max_factor else None
        carried = int(s.get("carried_cuts", 0))
        st["cuts_carried"] += min(carried, len(cuts))
        if weighting == "ttt":
            for r in weighted.get(i, []):
                if lim is not None and S.eq_size(r["target"]) > lim:
                    st["cuts_too_large"] += 1
                    continue
                p = r["prov"]
                p.update(base, kind="cut", arm_round=p.get("round"), round=rnd)
                rows.append(r)
                st["rows_cut"] += 1
        else:
            for j, w in enumerate(cuts):
                if j < carried:
                    continue
                if lim is not None and S.eq_size(w) > lim:
                    st["cuts_too_large"] += 1
                    continue
                rows.append(TT.make_row(S.prompt(law, cuts[:j]), w, law, 1.0, **base, kind="cut", cut_index=j))
                st["rows_cut"] += 1
        if s["solved"]:
            seq, bad = full_sequence(s, with_proof_lemmas)
            st["unparsable_proofs"] += bad
            if seq:
                seed = int(hashlib.sha1(f"{law}|{rnd}".encode()).hexdigest()[:8], 16)
                for e in S.build([{"law": law, "lemmas": seq}], seed=seed, per_law=per_law_seq,
                                 max_factor=max_factor or 1e9):
                    rows.append(TT.make_row(e["prompt"], e["target"], law, 1.0, **base, kind="seq"))
                    st["rows_seq"] += 1
    return {"rows": rows, "stats": dict(st), "weighting": weighting}


# ------------------------------------------------------------------ merge (the firewall lives here)
def merge_rows(base_train, base_dev, harvested, bad_keys, allow_certified_targets=False, holdout=(), unsolved="keep",
               per_law_cap=32, new_repeat=1, new_frac=0.0):
    """base rows + harvested rows -> (train rows, dev rows, provenance of the admitted new rows, info).
    Deterministic in its inputs, so repeating it is idempotent.  Firewall: a row whose law is in bad_keys is
    admitted only when allow_certified_targets is set and the row's chain has a Lean certificate; the merged set is
    asserted to satisfy this, and the base rows are asserted to contain no such law at all."""
    kc = {}

    def key(law):
        if law not in kc:
            kc[law] = K.key(parse_law(law))
        return kc[law]
    for r in list(base_train) + list(base_dev):
        assert key(r["law"]) not in bad_keys, "firewall: target or calibration law in the base training rows"
    seen = {(r["prompt"], r["target"]) for r in base_train} | {(r["prompt"], r["target"]) for r in base_dev}
    hold = set(holdout)
    train_new, dev_new, prov, excl, per_law = [], [], [], Counter(), Counter()
    for h in harvested:
        p, law = h["prov"], h["law"]
        tgt = key(law) in bad_keys
        if p["law_id"] in hold:
            excl["holdout"] += 1
            continue
        if not TT.admissible(p, tgt, allow_certified_targets):         # the one firewall rule (p8.ttt8)
            excl["firewall"] += 1
            continue
        if not tgt and not p.get("solved") and unsolved == "drop":
            excl["unsolved"] += 1
            continue
        k = (h["prompt"], h["target"])
        if k in seen:
            excl["duplicate"] += 1
            continue
        if per_law_cap and per_law[law] >= per_law_cap:
            excl["cap"] += 1
            continue
        seen.add(k)
        per_law[law] += 1
        row = {"prompt": h["prompt"], "target": h["target"], "law": law, "weight": float(h.get("weight", 1.0))}
        split = "dev" if S.is_dev(law) else "train"
        (dev_new if split == "dev" else train_new).append(row)
        prov.append(dict(p, law=law, split=split, target_law=tgt, sha=row_sha(row), weight=row["weight"]))
    certified = {q["sha"] for q in prov if q["target_law"] and q["lean_ok"] and q["solved"]}
    for row in train_new + dev_new:                                 # the assertion on what will be trained on
        if key(row["law"]) in bad_keys:
            assert allow_certified_targets and row_sha(row) in certified, "firewall: uncertified target row in the merge"
    # weights -> copies (uniform rows with new_repeat n give exactly n copies each; deterministic, seed 0)
    new_flat = TT.materialise(train_new, mult=max(1, new_repeat), seed=0)
    mix_info = None
    if new_frac and new_flat:              # replay mixture (p8.ttt8.mix): the new rows carry new_frac of the sampling mass
        train, mix_info = TT.mix(list(base_train), new_flat, new_frac, seed=0)
    else:
        train = list(base_train) + new_flat
    dev = list(base_dev) + [{"prompt": r["prompt"], "target": r["target"], "law": r["law"]} for r in dev_new]
    by_round = Counter(q["round"] for q in prov)
    info = {"base_train": len(base_train), "base_dev": len(base_dev), "harvested": len(harvested),
            "added_train": len(train_new), "added_dev": len(dev_new), "added_target_rows": sum(q["target_law"] for q in prov),
            "added_by_round": {str(k): v for k, v in sorted(by_round.items())},
            "added_by_kind": dict(Counter(q["kind"] for q in prov)), "excluded": dict(excl),
            "train_rows": len(train), "dev_rows": len(dev), "new_repeat": new_repeat, "new_copies": len(new_flat),
            "new_frac": new_frac, "mix": mix_info,
            "allow_certified_targets": bool(allow_certified_targets),
            "firewall": "asserted: no row of a firewall law in the base rows; harvested firewall-law rows only with a "
                        "Lean certificate and the flag"}
    return train, dev, prov, info


# ------------------------------------------------------------------ the arm stage
def adapter_for(cfg, r):
    if cfg["dry_run"]:
        return None
    return cfg["adapter0"] if r == 0 else f"{cfg['adapter_root']}/{cfg['name']}-r{r}"


def arm_args(cfg, r) -> dict:
    return {"name": f"{cfg['name']}-r{r}", "model": cfg["model"], "adapter": adapter_for(cfg, r),
            "symbolic": "rand" if cfg["dry_run"] else None, "seed": cfg["seed"] * 1000 + r, "k": cfg["k"], "T": cfg["T"],
            "max_new": cfg["max_new"], "max_size": cfg["max_size"], "rounds": cfg["arm_rounds"],
            "sub_legs": cfg["sub_legs"], "patience": cfg["patience"], "b": cfg["b"], "budget": cfg["budget"],
            "chunk": cfg["chunk"], "tok_budget": cfg["tok_budget"], "workers": cfg["workers"]}


def round_laws(cfg, loop: Path, r: int) -> dict:
    """the laws round r runs: the harvest pool without the laws solved in earlier rounds (all of it with
    --resample-solved), plus the whole hold-out pool (measured every round, never harvested)."""
    L = _load(loop / "laws.json")
    hold, solved = set(L["holdout"]), set()
    if not cfg["resample_solved"]:
        for q in range(r):
            st = _load(loop / f"r{q}" / "arm" / "states.json", {})
            solved |= {i for i, s in st.items() if s["solved"] and i not in hold}
    return {i: t for i, t in L["laws"].items() if i not in solved}


def seed_states(cfg, loop: Path, r: int, laws: dict) -> int:
    """--carry-cuts: an unsolved law starts round r with the cuts (and their proofs) it proved in round r-1."""
    prev = _load(loop / f"r{r - 1}" / "arm" / "states.json", {})
    hold = set(_load(loop / "laws.json")["holdout"])
    out, n = {}, 0
    for i, t in laws.items():
        s = CH.new_state(t)
        p = prev.get(i)
        if p and not p["solved"] and p["cuts"] and i not in hold:
            s.update(cuts=p["cuts"], proofs=p["proofs"], carried_cuts=len(p["cuts"]))
            n += 1
        out[i] = s
    _dump(loop / f"r{r}" / "arm" / "states.json", out, indent=None)
    return n


def repair_arm_resume(run_dir: Path) -> list:
    """arm8.run counts texts_r<k>.json files to decide which rounds are done, but it writes that file BEFORE the
    prover runs: a run killed in between would skip the round on resume.  A texts file whose round is not in any
    state's history is set aside (renamed, never deleted), so that arm8 repeats the round."""
    texts = sorted(run_dir.glob("texts_r*.json"))
    if not texts:
        return []
    st = _load(run_dir / "states.json", {})
    done = {h["round"] for s in st.values() for h in s.get("history", [])}
    moved = []
    for f in texts:
        k = int(f.stem.split("_r")[1])
        if k not in done:
            n = len(list(run_dir.glob(f"orphan*_{f.name}")))
            f.rename(run_dir / f"orphan{n}_{f.name}")
            moved.append(f.name)
    return moved


def preflight() -> int:
    """INVARIANTS A8: GPU work only on AC power and after tools.gpu_preflight passes.  Changes no setting."""
    if not K.on_ac():
        K.log("on battery: no GPU work (resumable)")
        return 2
    p = subprocess.run([sys.executable, "-m", "tools.gpu_preflight"], cwd=str(K.LAB))
    if p.returncode != 0:
        K.log(f"tools.gpu_preflight exit {p.returncode}: the GPU is not ready; ask the user (nothing was changed)")
        return 4
    return 0


def stage_sample(cfg, loop: Path, r: int):
    rd = loop / f"r{r}"
    run_dir = rd / "arm"
    job = rd / "arm_job.json"
    if not job.exists():
        _dump(job, {"arm": arm_args(cfg, r), "laws": round_laws(cfg, loop, r), "run_dir": rel(run_dir), "written": K.now()})
    j = _load(job)
    info = {"laws": len(j["laws"])}
    run_dir.mkdir(parents=True, exist_ok=True)
    if not j["laws"]:
        if not (run_dir / "states.json").exists():
            _dump(run_dir / "states.json", {}, indent=None)
        return 0, dict(info, note="no live law")
    fresh = not (run_dir / "states.json").exists() and not list(run_dir.glob("*texts_r*.json"))
    if cfg["carry_cuts"] and r > 0 and fresh:
        info["carried_laws"] = seed_states(cfg, loop, r, j["laws"])
    moved = repair_arm_resume(run_dir)
    if moved:
        info["orphan_texts"] = moved
    if not cfg["dry_run"]:
        rc = preflight()
        if rc:
            return rc, info
    p = subprocess.run([sys.executable, "-u", "-m", "p8.iterate8", "_arm", "--job", str(job)], cwd=str(K.LAB))
    return p.returncode, info


def cmd__arm(a):
    j = json.loads(Path(a.job).read_text())
    K.low_priority()
    return A.run(SimpleNamespace(**j["arm"]), j["laws"], lab_path(j["run_dir"])) or 0


# ------------------------------------------------------------------ certify, harvest, merge, train
def stage_certify(cfg, loop: Path, r: int):
    run_dir = loop / f"r{r}" / "arm"
    t0 = time.time()
    rep = A.certify(run_dir)
    return 0, {"solved": len(rep), "lean_ok": sum(bool(x.get("lean_ok")) for x in rep.values()),
               "lean_seconds": round(time.time() - t0, 1)}


def stage_harvest(cfg, loop: Path, r: int):
    h = harvest_run(loop / f"r{r}" / "arm", r, cfg["per_law_seq"], cfg["proof_lemmas"], cfg["max_factor"],
                    cfg.get("weighting") or "uniform")
    h["written"] = K.now()
    _dump(loop / f"r{r}" / "harvest.json", h)
    return 0, {"rows": len(h["rows"]), **h["stats"]}


def stage_merge(cfg, loop: Path, r: int):
    rd = loop / f"r{r}"
    base_train = json.loads(lab_path(cfg["base_rows"]).read_text())
    base_dev = json.loads(lab_path(cfg["base_dev"]).read_text()) if cfg["base_dev"] else []
    harvested = []
    for q in range(r + 1):
        harvested += _load(loop / f"r{q}" / "harvest.json")["rows"]
    train, dev, prov, info = merge_rows(base_train, base_dev, harvested, K.firewall_keys(), cfg["allow_certified_targets"],
                                        _load(loop / "laws.json")["holdout"], cfg["unsolved"], cfg["per_law_cap"],
                                        cfg["new_repeat"], cfg.get("new_frac") or 0.0)
    (rd / "rows_train.json").write_text(json.dumps(train, indent=0))
    (rd / "rows_dev.json").write_text(json.dumps(dev, indent=0))
    _dump(rd / "rows_prov.json", prov)
    info.update(round=r, written=K.now(), base_rows=cfg["base_rows"], base_rows_sha256=K.sha_file(lab_path(cfg["base_rows"])),
                rows_train_sha256=K.sha_file(rd / "rows_train.json"), rows_dev_sha256=K.sha_file(rd / "rows_dev.json"))
    _dump(rd / "merge_info.json", info)
    return 0, {k: info[k] for k in ("added_train", "added_dev", "train_rows", "dev_rows", "excluded")}


def stage_train(cfg, loop: Path, r: int):
    rd = loop / f"r{r}"
    rows, dev = rd / "rows_train.json", rd / "rows_dev.json"
    if cfg["dry_run"]:
        _dump(rd / "train" / "train_info.json", {"dry_run": True, "noop": True, "rows": rel(rows), "rows_sha256": K.sha_file(rows),
                                               "n_rows": len(json.loads(rows.read_text())), "finished": K.now(),
                                               "seconds_this_run": 0.0, "adapter": None})
        return 0, {"noop": True}
    out = f"{cfg['adapter_root']}/{cfg['name']}-r{r + 1}"
    steps = cfg["steps"]
    prev = adapter_for(cfg, r)
    if cfg["warm_start"] and prev and (lab_path(prev) / "ckpt.pt").exists():
        # lora8 has no --init: copying the previous checkpoint makes it resume from there and train steps_round more
        p_steps = _load(lab_path(prev) / "train_cfg.json", {}).get("steps", 0)
        steps = p_steps + cfg["steps_round"]
        lab_path(out).mkdir(parents=True, exist_ok=True)
        if not (lab_path(out) / "ckpt.pt").exists():
            shutil.copyfile(lab_path(prev) / "ckpt.pt", lab_path(out) / "ckpt.pt")
    rc = preflight()
    if rc:
        return rc, {}
    cmd = [sys.executable, "-u", "-m", "p8.lora8", "--model", cfg["model"], "--rows", rel(rows), "--dev", rel(dev),
           "--steps", str(steps), "--batch", str(cfg["batch"]), "--r", str(cfg["lora_r"]), "--lr", str(cfg["lr"]),
           "--seed", str(cfg["seed"]), "--out", out]
    _dump(rd / "train_cmd.json", {"cmd": cmd, "written": K.now(), "warm_start_from": prev if steps != cfg["steps"] else None})
    p = subprocess.run(cmd, cwd=str(K.LAB))
    if p.returncode == 0 and not (lab_path(out) / "lora.pt").exists():
        return 5, {"error": "trainer returned 0 without lora.pt"}
    return p.returncode, {"adapter": out, "steps": steps}


STAGE_FN = {"sample": stage_sample, "certify": stage_certify, "harvest": stage_harvest, "merge": stage_merge,
            "train": stage_train}


# ------------------------------------------------------------------ ledger (INVARIANTS I6)
def candidate_stats(run_dir: Path) -> dict:
    per, proposed, gen = {}, 0, 0.0
    for f in sorted(run_dir.glob("texts_r*.json")):
        d = json.loads(f.read_text())
        gen += d.get("gen_secs", 0.0)
        for i, txs in d["texts"].items():
            proposed += len(txs)
            st = per.setdefault(i, set())
            for tx in txs:
                e = CH.norm_eq(tx)
                if e is not None:
                    st.add(show_law(e))
    return {"proposed": proposed, "distinct_candidates": sum(len(v) for v in per.values()),
            "distinct_candidates_global": len(set().union(*per.values())) if per else 0, "gen_secs": round(gen, 1)}


def ledger_entry(cfg, loop: Path, r: int) -> dict:
    rd = loop / f"r{r}"
    stg = _load(rd / "stage.json", {})
    wall = {s: round(sum(x["wall_secs"] for x in stg.get(s, {}).get("attempts", [])), 1) for s in STAGES}
    e = {"round": r, "adapter": adapter_for(cfg, r), "proposer": "symbolic:rand" if cfg["dry_run"] else cfg["model"],
         "stages_done": [s for s in STAGES if stg.get(s, {}).get("done")], "wall_seconds": wall}
    st = _load(rd / "arm" / "states.json")
    if st is not None:
        hold = set(_load(loop / "laws.json")["holdout"])
        cs = candidate_stats(rd / "arm")
        e.update(laws_run=len(st), laws_solved=sum(bool(s["solved"]) for i, s in st.items() if i not in hold),
                 holdout_run=sum(1 for i in st if i in hold), holdout_solved=sum(bool(s["solved"]) for i, s in st.items() if i in hold),
                 laws_with_cut=sum(1 for s in st.values() if len(s["cuts"]) > int(s.get("carried_cuts", 0))),
                 cuts_proved=sum(len(s["cuts"]) - int(s.get("carried_cuts", 0)) for s in st.values()),
                 prover_calls=sum(s["legs"] for s in st.values()), prover_seconds=round(sum(s["secs"] for s in st.values()), 1),
                 proposed=cs["proposed"], distinct_candidates=cs["distinct_candidates"],
                 distinct_candidates_global=cs["distinct_candidates_global"],
                 gpu_seconds_sample=0.0 if cfg["dry_run"] else cs["gen_secs"],
                 cpu_seconds_symbolic_proposer=cs["gen_secs"] if cfg["dry_run"] else 0.0)
    if st is not None and st:
        # the ONE ledger: p8.ttt8's per-law view of the same seconds, its distinct-candidate metrics, and the
        # test-time training seconds of this round (r<r>/ttt_secs.json {law id: s}, written by a future GPU runner)
        run = TT.load_run(rd / "arm")
        ttt_secs = _load(rd / "ttt_secs.json", {}) or {}
        shared = 0.0
        if r > 0 and not cfg["dry_run"]:                            # the adapter used here was trained in round r-1
            shared = sum(x["wall_secs"] for x in _load(loop / f"r{r - 1}" / "stage.json", {}).get("train", {}).get("attempts", []))
        view = TT.ledger(run, shared_train_secs=shared, ttt_secs=ttt_secs)
        e.update(gpu_seconds_ttt=round(sum(float(v) for v in ttt_secs.values()), 1),
                 cost_view={"per_law_total": view["total"], "secs_per_solved": view["secs_per_solved"],
                            "note": "the same seconds split per law (train_share = the training that produced this "
                                    "round's adapter, charged in round r-1); never added to the totals"},
                 diversity=TT.diversity(run)["rounds"])
    lr = _load(rd / "arm" / "lean_report.json")
    if lr is not None:
        hold = set(_load(loop / "laws.json")["holdout"])
        e.update(lean_ok=sum(bool(x.get("lean_ok")) for i, x in lr.items() if i not in hold),
                 holdout_lean_ok=sum(bool(x.get("lean_ok")) for i, x in lr.items() if i in hold), lean_seconds=wall["certify"])
    h = _load(rd / "harvest.json")
    if h is not None:
        e.update(rows_harvested=len(h["rows"]), harvest_stats=h["stats"])
    m = _load(rd / "merge_info.json")
    if m is not None:
        e.update(rows_added=m["added_by_round"].get(str(r), 0), rows_added_cumulative=m["added_train"] + m["added_dev"],
                 rows_added_train=m["added_train"], rows_added_dev=m["added_dev"], rows_excluded=m["excluded"],
                 train_rows=m["train_rows"], dev_rows=m["dev_rows"], rows_train_sha256=m["rows_train_sha256"])
    if stg.get("train", {}).get("done"):
        ti = _load(lab_path(f"{cfg['adapter_root']}/{cfg['name']}-r{r + 1}") / "train_info.json", {}) if not cfg["dry_run"] else {}
        e.update(gpu_seconds_train=0.0 if cfg["dry_run"] else wall["train"], trainer="no-op (dry run)" if cfg["dry_run"] else "p8.lora8",
                 adapter_next=None if cfg["dry_run"] else f"{cfg['adapter_root']}/{cfg['name']}-r{r + 1}",
                 adapter_next_sha256=ti.get("lora_sha256"), dev_loss=ti.get("dev_loss"))
    return e


def write_ledger(cfg, loop: Path) -> dict:
    rounds = [ledger_entry(cfg, loop, r) for r in range(cfg["rounds"]) if (loop / f"r{r}").exists()]
    tot = Counter()
    for e in rounds:
        for k in ("gpu_seconds_sample", "gpu_seconds_train", "gpu_seconds_ttt", "prover_seconds", "lean_seconds", "proposed",
                  "distinct_candidates", "laws_solved", "lean_ok", "rows_added", "cuts_proved"):
            tot[k] += e.get(k, 0) or 0
    a0 = {}
    if not cfg["dry_run"] and cfg.get("adapter0"):          # the training that produced adapter 0 (e.g. p8/queue8.ps1)
        ti = _load(lab_path(cfg["adapter0"]) / "train_info.json", {}) or {}
        a0 = {"adapter0": cfg["adapter0"], "adapter0_sha256": ti.get("lora_sha256"),
              "gpu_seconds_train_adapter0": ti.get("seconds_this_run"),
              "note": "charged before round 0 (outside the loop's rounds); seconds_this_run of its last (resumed) run"}
    led = {"name": cfg["name"], "dry_run": cfg["dry_run"], "updated": K.now(), "rounds": rounds,
           "totals": {k: round(v, 1) for k, v in tot.items()}, "before_round_0": a0,
           "note": "recomputed from the stored files after every stage; every cost is charged once, in the round that spent it"}
    _dump(loop / "ledger.json", led)
    return led


# ------------------------------------------------------------------ the loop
def stage_done(loop: Path, r: int, stage: str) -> bool:
    return bool(_load(loop / f"r{r}" / "stage.json", {}).get(stage, {}).get("done"))


def run_stage(cfg, loop: Path, r: int, stage: str) -> int:
    rd = loop / f"r{r}"
    rd.mkdir(parents=True, exist_ok=True)
    t0, started = time.time(), K.now()
    rc, info = STAGE_FN[stage](cfg, loop, r)
    st = _load(rd / "stage.json", {})
    rec = st.setdefault(stage, {"done": False, "attempts": []})
    rec["attempts"].append(dict(info, started=started, ended=K.now(), wall_secs=round(time.time() - t0, 2), rc=rc))
    rec["done"] = rc == 0
    _dump(rd / "stage.json", st)
    write_ledger(cfg, loop)
    return rc


def run_loop(cfg, loop: Path, max_stages=0) -> int:
    n = 0
    for r in range(cfg["rounds"]):
        for stage in STAGES:
            if stage_done(loop, r, stage):
                continue
            if max_stages and n >= max_stages:
                K.log(f"--max-stages {max_stages} reached before round {r} {stage}: stop (resumable)")
                return 3
            K.log(f"round {r}: {stage}")
            rc = run_stage(cfg, loop, r, stage)
            n += 1
            if rc != 0:
                K.log(f"round {r}: {stage} returned {rc}: stop (resumable)")
                return rc
    write_ledger(cfg, loop)
    return 0


def select_laws(a) -> dict:
    laws = A.load_set(a.set)
    ids = list(laws)
    if a.ids_file:
        want = json.loads(lab_path(a.ids_file).read_text())
        missing = [i for i in want if i not in laws]
        assert not missing, f"ids not in set {a.set}: {missing[:5]}"
        ids = list(want)
    if a.max_id:
        ids = [i for i in ids if i < a.max_id]
    if a.limit:
        ids = ids[:a.limit]
    return {i: laws[i] for i in ids}


def cmd_run(a):
    K.low_priority()
    loop = lab_path(a.root) / a.name
    new = {k: getattr(a, k) for k in CFG_KEYS}
    cfg = _load(loop / "config.json")
    if cfg is None:
        laws = select_laws(a)
        assert laws, "no law selected"
        if not a.targets_ok:
            bad = K.firewall_keys()
            hit = [i for i, t in laws.items() if K.key(parse_law(t)) in bad]
            assert not hit, f"firewall: {len(hit)} selected laws are target or calibration laws (ids {hit[:5]}); " \
                            "a run on them needs --targets-ok"
        ids = list(laws)
        hold = ids[len(ids) - a.holdout:] if a.holdout else []
        _dump(loop / "laws.json", {"written": K.now(), "set": a.set, "laws": laws, "holdout": hold})
        cfg = dict(new, created=K.now())
        _dump(loop / "config.json", cfg)
    else:
        diff = [k for k in CFG_KEYS if k != "rounds" and cfg.get(k) != new[k]]
        if diff:
            K.log(f"stored config wins for {diff} (a loop keeps the settings it started with)")
        cfg["rounds"] = a.rounds
        _dump(loop / "config.json", cfg)
    rc = run_loop(cfg, loop, a.max_stages)
    print_table(write_ledger(cfg, loop))
    return rc


def print_table(led: dict):
    cols = [("round", 5), ("laws_run", 8), ("laws_solved", 11), ("lean_ok", 7), ("holdout_solved", 14), ("laws_with_cut", 13),
            ("cuts_proved", 11), ("proposed", 8), ("distinct_candidates", 19), ("prover_seconds", 14), ("gpu_seconds_sample", 18),
            ("gpu_seconds_train", 17), ("rows_harvested", 14), ("rows_added", 10), ("train_rows", 10)]
    print(f"ledger {led['name']} (dry run: {led['dry_run']}; updated {led['updated']})")
    print(" ".join(f"{c:>{w}s}" for c, w in cols) + "  stages done")
    for e in led["rounds"]:
        print(" ".join(f"{str(e.get(c, '-')):>{w}s}" for c, w in cols) + "  " + ",".join(e["stages_done"]))
    print("totals", json.dumps(led["totals"]))


def cmd_status(a):
    loop = lab_path(a.root) / a.name
    cfg = _load(loop / "config.json")
    assert cfg is not None, f"no loop at {loop}"
    print_table(write_ledger(cfg, loop))
    return 0


def cmd_harvest(a):
    h = harvest_run(lab_path(a.run_dir), a.round, a.per_law_seq, a.proof_lemmas, a.max_factor, a.weighting)
    h["written"] = K.now()
    _dump(lab_path(a.out), h)
    print(json.dumps({"rows": len(h["rows"]), **h["stats"]}))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "status", "harvest", "_arm"])
    ap.add_argument("--name", default="it")
    ap.add_argument("--root", default="runs8/iterate")
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--dry-run", dest="dry_run", action="store_true")
    ap.add_argument("--max-stages", dest="max_stages", type=int, default=0, help="stop after this many stages (resume test)")
    # laws
    ap.add_argument("--set", default="dev")
    ap.add_argument("--max-id", dest="max_id", default=None, help="keep only ids below this one (dev: L0300)")
    ap.add_argument("--ids-file", dest="ids_file", default=None)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--holdout", type=int, default=0, help="the last N selected laws are run every round and never harvested")
    ap.add_argument("--targets-ok", dest="targets_ok", action="store_true")
    ap.add_argument("--allow-certified-targets", dest="allow_certified_targets", action="store_true")
    # proposer (p8.arm8)
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter0", default=None)
    ap.add_argument("--adapter-root", dest="adapter_root", default="artifacts/phase8")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--arm-rounds", dest="arm_rounds", type=int, default=6)
    ap.add_argument("--sub-legs", dest="sub_legs", type=int, default=6)
    ap.add_argument("--patience", type=int, default=2)
    ap.add_argument("--b", type=float, default=2)
    ap.add_argument("--budget", type=float, default=120)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=40000)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--carry-cuts", dest="carry_cuts", action="store_true")
    ap.add_argument("--resample-solved", dest="resample_solved", action="store_true")
    # rows
    ap.add_argument("--base-rows", dest="base_rows", default="runs8/data/step_rows.json")
    ap.add_argument("--base-dev", dest="base_dev", default="runs8/data/step_rows_dev.json")
    ap.add_argument("--unsolved", default="keep", choices=["keep", "drop"], help="cuts of chains that did not reach x = y")
    ap.add_argument("--per-law-cap", dest="per_law_cap", type=int, default=32)
    ap.add_argument("--per-law-seq", dest="per_law_seq", type=int, default=8)
    ap.add_argument("--no-proof-lemmas", dest="proof_lemmas", action="store_false")
    ap.add_argument("--max-factor", dest="max_factor", type=float, default=2.0)
    ap.add_argument("--new-repeat", dest="new_repeat", type=int, default=1, help="copies per unit weight of a new row")
    ap.add_argument("--weighting", default="uniform", choices=["uniform", "ttt"],
                    help="cut rows: uniform (weight 1) or p8.ttt8's reward-weighted rows")
    ap.add_argument("--new-frac", dest="new_frac", type=float, default=0.0,
                    help="0: all base rows + the new rows; f > 0: a seeded sample of base rows so that the new rows "
                         "carry the fraction f of the sampling mass (p8.ttt8.mix; meant with --warm-start)")
    # trainer (p8.lora8)
    ap.add_argument("--steps", type=int, default=1500)
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--lora-r", dest="lora_r", type=int, default=32)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--warm-start", dest="warm_start", action="store_true")
    ap.add_argument("--steps-round", dest="steps_round", type=int, default=300)
    # harvest / _arm
    ap.add_argument("--run-dir", dest="run_dir", default=None)
    ap.add_argument("--round", type=int, default=0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--job", default=None)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
