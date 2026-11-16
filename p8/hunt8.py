"""Phase 8: the hunt runner.  Applies ONE proposer arm to a law set (later: the targets of the frozen open list;
during development: runs8/sets/dev.json), keeps a hits ledger and runs the serendipity pass (INVARIANTS A6).

  python -m p8.hunt8 run --set runs8/sets/targets.json --name L1 --model Qwen3-4B --adapter artifacts/phase8/step-4B-r0 --tt
  python -m p8.hunt8 run --set runs8/sets/dev.json --name Srand --symbolic rand --id-below L0300 --limit 30 --workers 2
  python -m p8.hunt8 run ... --stages propose        (stages: propose, ser, closure, cert, ledger; each resumable)
  python -m p8.hunt8 status --out <run directory>    (tables from stored files only; no prover, no Lean, no hooks)
Development use (rule of the 2026-11-16 takeover): runs8/sets/dev.json ids below L0300 only (enforced by
dev_guard); the stages propose / ser / closure / cert start only on AC power; status and ledger run anywhere.

Rules built in (handoff/INVARIANTS.md Part A):
  gate     refuses to start unless research/hunt_open_list.json has the sha256 p8.common.OPEN_LIST_SHA (the file is
           hashed, never parsed here) and the law-set file exists (a JSON with a field "laws": {id: law text}).
  A5       provenance before any prover call: p8.arm8.run writes prov.json and texts_r<k>.json before each round's
           legs; this module writes hunt.json first and ser_offer_p<n>.json before each serendipity leg.
  A2       proposers propose; Vampire decides each leg ("checker-accepted"); a hit is "verified" only with a core-Lean
           certificate of ALPS's Problem.TrivialGoal that p8.arm8.certify compiled here (sha256 and axioms recorded;
           this module also re-hashes the file, scans it for sorry / admit / native_decide and compares its statement
           with the one generated from the law).
  A6       serendipity pass: every cut of every solved chain is offered to every OTHER unsolved law of the set
           (p8.chain.legs, tag ser<n>); a law solved that way records the cuts it took and their source laws.
  A7       labels: "lab checker + ALPS judge accepted" / "lab checker accepted; ALPS judge did not certify" (the judge
           is an OPTIONAL callable slot, --judge module:function, default none; when it is absent the label says
           NOT RUN and the hit is not reportable); the Trace-Tree check (tools.tt_check, only with --tt, only for
           solved laws); novelty is "new to this system"; credit is never assigned here (controls decide it later).
  closure  an OPTIONAL implication-closure slot (--closure module:function, default none; intended filler: a wrapper
           of another bundle's p8.closure8.transfer_trivial): a law that the hook settles with a composed chain is
           certified by the same Lean stage; the hook's offer is written to disk before it is called.
Run directory (default runs8/hunt/<name>_<set>_s<seed>/): hunt.json, prov.json, texts_r<k>.json, legs/, states.json
(the layout of p8.arm8), ser_offer_p<n>.json, serendipity.jsonl, lean/, lean_report.json, judge.jsonl, tt.jsonl,
hits.jsonl (one record per solved law; rewritten atomically by the ledger stage from the files above).
The proposer "oracle" (lemmas of a stored proof of the same law) is a DEVELOPMENT DEVICE that exercises the ledger; it
is refused on a set file named targets.json and is never an arm.
"""
from __future__ import annotations

import argparse
import importlib
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import arm8 as A
from p8 import chain as CH
from p8 import common as K
from p8 import lean_cert as LC
from p8 import tptp as T

HUNTS = K.LAB / "runs8" / "hunt"
STD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
FORBIDDEN = ("sorry", "admit", "native_decide")
LABEL_BOTH = "lab checker + ALPS judge accepted"
LABEL_LAB = "lab checker accepted; ALPS judge did not certify"
LABEL_NOJUDGE = "lab checker accepted; ALPS judge NOT RUN (not reportable yet)"
VERIFIED = "verified (Lean kernel certificate compiled here; standard axioms only)"
CHECKER = "checker-accepted (Vampire refutations; no accepted Lean certificate)"
JUDGE_SLOTS = ()                     # --judge auto tries these 'module:function' names in order; absent -> skipped.
CLOSURE_SLOTS = ()                   # Empty on purpose: the judge (alps_judge8) and closure (closure8) modules belong
                                     # to other bundles and are changing; name a wrapper explicitly when integrating.
STAGES = ("propose", "ser", "closure", "cert", "ledger")
AC_STAGES = ("propose", "ser", "closure", "cert")   # prover or Lean work: AC power only (INVARIANTS A8)
DEV_SET = "dev.json"
DEV_LIMIT = "L0300"                  # development ids below this one only; the others stay untouched


# ------------------------------------------------------------------ gate and law set
def gate(set_path: Path, open_list: Path = None, expect: str = None) -> dict:
    """Refuses (SystemExit) unless the frozen open list has the recorded sha256 and the set file exists.
    The open list is hashed only: its contents are never parsed or printed by this module."""
    open_list = K.OPEN_LIST if open_list is None else Path(open_list)
    expect = K.OPEN_LIST_SHA if expect is None else expect
    if not open_list.is_file():
        raise SystemExit(f"hunt8 refuses to start: the frozen open list {open_list} does not exist")
    sha = K.sha_file(open_list)
    if sha != expect:
        raise SystemExit(f"hunt8 refuses to start: the frozen open list changed (sha256 {sha}, expected {expect})")
    if not Path(set_path).is_file():
        raise SystemExit(f"hunt8 refuses to start: the law-set file {set_path} does not exist")
    return {"open_list_sha256": sha, "set_file": str(set_path), "set_sha256": K.sha_file(set_path)}


def set_path_of(spec: str) -> Path:
    p = Path(spec)
    if p.suffix != ".json" and not p.exists():
        p = A.SETS / f"{spec}.json"
    return p if p.is_absolute() else (K.LAB / p)


def load_laws(set_path: Path, ids=None, id_below=None, limit=0) -> dict:
    """{id: law text} of the set file, in file order, after the selection (--ids, --id-below, --limit)."""
    laws = json.loads(Path(set_path).read_text())["laws"]
    if not isinstance(laws, dict):
        raise SystemExit("the law-set file needs a field 'laws': {id: law text}")
    if ids is not None:
        missing = [i for i in ids if i not in laws]
        if missing:
            raise SystemExit(f"ids not in the set: {missing[:5]}")
        laws = {i: laws[i] for i in ids}
    if id_below:
        laws = {i: t for i, t in laws.items() if i < id_below}
    if limit:
        laws = dict(list(laws.items())[:limit])
    return laws


def dev_guard(set_path: Path, laws: dict) -> None:
    """The development set may be used only below DEV_LIMIT (ids L0300 and up stay untouched for the final
    measurement).  Raises SystemExit otherwise."""
    if Path(set_path).name == DEV_SET:
        late = [i for i in laws if not i < DEV_LIMIT]
        if late:
            raise SystemExit(f"hunt8 refuses: {len(late)} selected ids of {DEV_SET} are not below {DEV_LIMIT} "
                             f"(first {late[0]}); development uses only ids below {DEV_LIMIT}")


def firewall_guard(laws: dict, bad_keys=None) -> None:
    """The oracle proposer is a development device: refused when any selected law is a firewall law (class keys
    compared only; no law text is printed)."""
    bad = K.firewall_keys() if bad_keys is None else bad_keys
    n = sum(1 for t in laws.values() if K.key(parse_law(t)) in bad)
    if n:
        raise SystemExit(f"the oracle proposer is refused: {n} selected laws are firewall laws")


def read_ids(spec):
    if not spec:
        return None
    if spec.startswith("@"):
        d = json.loads(Path(spec[1:]).read_text())
        return list(d["ids"] if isinstance(d, dict) else d)
    return [x for x in spec.split(",") if x]


# ------------------------------------------------------------------ the oracle proposer (development device)
def thin(items: list, k: int) -> list:
    """at most k items, evenly spaced, always with the last one."""
    n = len(items)
    if n <= k:
        return list(items)
    idx = sorted({round((j + 1) * n / k) - 1 for j in range(k)})
    return [items[i] for i in idx]


def oracle_lemmas(oracle_file: Path, ids) -> dict:
    """{id: [lemma texts in proof order]} from a jsonl of stored Vampire proofs ({"id", "status", "proof"})."""
    out = {}
    for line in Path(oracle_file).read_text().splitlines():
        r = json.loads(line)
        i = r["id"].split("|")[0]
        if i in ids and r.get("status") == "Theorem" and r.get("proof") and i not in out:
            out[i] = [show_law(e) for e, _, _ in T.proof_lemmas(r["proof"])]
    return out


def run_oracle(a, laws: dict, run_dir: Path) -> int:
    """Same on-disk layout and the same candidate filter as p8.arm8.run; the proposals of a law are up to k lemmas of
    a stored proof of that law (laws without a stored proof get none: their leg tries x = y alone)."""
    run_dir.mkdir(parents=True, exist_ok=True)
    of = Path(a.oracle_file) if Path(a.oracle_file).is_absolute() else K.LAB / a.oracle_file
    pf = run_dir / "prov.json"
    if not pf.exists():
        pf.write_text(json.dumps({"arm": a.name, "model": None, "adapter": None, "symbolic": "oracle", "adapter_sha256": None,
                                  "oracle_file": str(of), "oracle_file_sha256": K.sha_file(of), "seed": a.seed, "k": a.k,
                                  "prompt": None, "prompt_head_sha256": None, "rounds": a.rounds, "leg_seconds": a.b,
                                  "budget_seconds": a.budget, "started": K.now(), "n_laws": len(laws)}, indent=1))
    lem = oracle_lemmas(of, set(laws))
    sf = run_dir / "states.json"
    states = CH.load_states(sf) if sf.exists() else {i: CH.new_state(t) for i, t in laws.items()}
    for rnd in range(len(list(run_dir.glob("texts_r*.json"))), a.rounds):
        live = [i for i, s in states.items() if not s["solved"] and s["secs"] < a.budget and not s.get("stalled")]
        if not live:
            break
        texts = {}
        for i in live:
            off = set(states[i].get("oracle_offered", []))
            texts[i] = thin([w for w in lem.get(i, []) if w not in off], a.k)
            states[i]["oracle_offered"] = sorted(off | set(texts[i]))
        (run_dir / f"texts_r{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "gen_secs": 0.0, "texts": texts}))
        cands = {}                                                   # provenance is on disk; only now the prover
        for i in live:
            seen, cs = set(), []
            known = {show_law(c) for c in states[i]["cuts"]} | {states[i]["law"]}
            for tx in texts[i]:
                e = CH.norm_eq(tx)
                if e is None or show_law(e) in seen or show_law(e) in known or size(e[0]) + size(e[1]) > a.max_size:
                    continue
                seen.add(show_law(e))
                cs.append(e)
            cands[i] = cs
        before = {i: len(states[i]["cuts"]) for i in live}
        CH.legs(states, cands, a.b, run_dir / "legs", f"r{rnd}", a.workers, max_rounds=a.sub_legs, budget=a.budget)
        for i in live:
            s = states[i]
            s.setdefault("history", []).append({"round": rnd, "proposed": len(texts[i]), "distinct_valid": len(cands[i]),
                                                "new_cuts": len(s["cuts"]) - before[i]})
            if not s["solved"] and len(s["cuts"]) == before[i]:
                s["stalled"] = True
        CH.dump_states(states, sf)
        K.log(f"{a.name} (oracle) round {rnd}: live {len(live)}, solved so far {sum(s['solved'] for s in states.values())}")
    prov = json.loads(pf.read_text())
    prov.update(finished=K.now(), solved=sum(s["solved"] for s in states.values()))
    pf.write_text(json.dumps(prov, indent=1))
    return 0


# ------------------------------------------------------------------ which cuts a chain really uses
_AXF = re.compile(r"fof\((f\d+),\s*axiom,.*,\s*file\([^,]*,\s*'?(\w+)'?\s*\)\s*\)\.\s*$", re.DOTALL)


def link_axioms(proof_text: str) -> list:
    """names of the input axioms ('law', 'lem0', ...) that the final $false of one Vampire refutation depends on."""
    k = proof_text.rfind("SZS output start Proof")
    body = proof_text[k:] if k >= 0 else proof_text
    core = {s[0] for s in T.refutation_core(T.proof_steps(proof_text)) if s[2] == "file"}
    names = {}
    for chunk in re.split(r"(?m)^(?=fof\()", body):
        m = _AXF.match(chunk.strip())
        if m:
            names[m.group(1)] = m.group(2)
    got = sorted(names[n] for n in core if n in names)
    if not got:
        raise ValueError("no input axiom recognised in the refutation")   # unknown, never 'uses nothing'
    return got


def chain_deps(state: dict):
    """(uses, essential): uses[t] = indices of the cuts that link t's refutation takes as axioms; essential = the cuts
    the final proof of x = y depends on, through the links that proved them (None for an unsolved law)."""
    uses = [sorted(int(m.group(1)) for m in (re.fullmatch(r"lem(\d+)", n) for n in link_axioms(p)) if m)
            for _, p in state["proofs"]]
    link_of, c = {}, 0
    for t, (goal, _) in enumerate(state["proofs"]):
        if goal is not None:
            link_of[c] = t
            c += 1
    if not state["solved"] or not state["proofs"] or state["proofs"][-1][0] is not None:
        return uses, None
    need, stack = set(), list(uses[-1])
    while stack:
        i = stack.pop()
        if i in need or i not in link_of:
            continue
        need.add(i)
        stack.extend(uses[link_of[i]])
    return uses, sorted(need)


# ------------------------------------------------------------------ the serendipity pass (A6)
def serendipity(run_dir: Path, b: float, workers: int, ser_legs: int = 6, ser_max: int = 400) -> dict:
    """Every cut of every solved chain is offered to every other unsolved law (cuts a law was already offered are not
    offered again, so the pass is resumable and cheap to repeat).  ser_legs = how many legs a law may chain inside
    the pass: a further leg runs only for a law that has just proved an offered cut (1 = strictly one leg each)."""
    sf = run_dir / "states.json"
    states = CH.load_states(sf)
    own = lambda s: [show_law(c) for c in s["cuts"]]
    pool = {}                                                        # cut text -> source law ids (their proposer's cuts)
    for i, s in states.items():
        if not s["solved"]:
            continue
        got = {t["cut"] for t in s.get("transferred", [])}
        for w in own(s):
            if w not in got:
                pool.setdefault(w, []).append(i)
    n_pass = len(list(run_dir.glob("ser_offer_p*.json")))
    offer = {}
    for j, s in states.items():
        if s["solved"]:
            continue
        skip = set(own(s)) | set(s.get("ser_offered", [])) | {s["law"]}
        ws = [w for w in pool if w not in skip and pool[w] != [j]][:ser_max]
        if ws:
            offer[j] = ws
    summary = {"pass": n_pass, "written": K.now(), "pool_cuts": len(pool), "source_laws": len({i for v in pool.values() for i in v}),
               "unsolved_laws": sum(1 for s in states.values() if not s["solved"]), "laws_offered": len(offer),
               "offers": sum(len(v) for v in offer.values()), "leg_seconds": b, "ser_legs": ser_legs}
    if not offer:
        summary.update(transfers=[], solved_in_pass=[], solved_with_taken_cut=[], note="nothing new to offer")
        return summary
    (run_dir / f"ser_offer_p{n_pass}.json").write_text(json.dumps({"pass": n_pass, "written": K.now(), "pool": pool, "offered": offer}))
    before = {j: (len(states[j]["cuts"]), states[j]["secs"]) for j in offer}
    cands = {j: [parse_law(w) for w in ws] for j, ws in offer.items()}
    CH.legs(states, cands, b, run_dir / "legs", f"ser{n_pass}", workers, max_rounds=ser_legs)
    transfers, solved = [], []
    for j, ws in offer.items():
        s = states[j]
        s["ser_offered"] = sorted(set(s.get("ser_offered", [])) | set(ws))
        s["ser_secs"] = round(s.get("ser_secs", 0.0) + s["secs"] - before[j][1], 2)
        new = own(s)[before[j][0]:]
        for w in new:
            s.setdefault("transferred", []).append({"cut": w, "sources": pool.get(w, []), "pass": n_pass})
            transfers.append({"law": j, "cut": w, "sources": pool.get(w, [])})
        if s["solved"]:
            s["solved_in"] = f"serendipity pass {n_pass}"
            solved.append(j)
    CH.dump_states(states, sf)
    # solved_in_pass: x = y was proved in a leg of this pass (the ledger decides, from the refutations, whether a
    # taken cut is really used: a leg with fewer distractors can also prove x = y from the law alone)
    summary.update(transfers=transfers, solved_in_pass=solved, solved_with_taken_cut=[j for j in solved if states[j].get("transferred")],
                   finished=K.now(), prover_secs=round(sum(states[j]["secs"] - before[j][1] for j in offer), 1))
    with (run_dir / "serendipity.jsonl").open("a") as fh:
        fh.write(json.dumps(summary) + "\n")
    return summary


# ------------------------------------------------------------------ the optional implication-closure slot
def _as_eq(g):
    return None if g is None else parse_law(g) if isinstance(g, str) else g


def closure_pass(run_dir: Path, hook, hook_name: str = None) -> dict:
    """Optional slot (INVARIANTS A6, implication between laws).  hook(solved={law text: chain}, others={id: law
    text}, out_dir=Path, tag=str) -> {id: {"via": law text, "chain": [(equation or None, proof text)] or None, "secs"}}.
    A law is marked solved only when the returned chain ends with a proof of x = y (the cert stage then compiles it;
    the Lean kernel decides).  Laws settled without a chain are recorded in closure.jsonl only.  The offer is written
    to closure_offer_p<n>.json before the hook is called; each law is offered once per number of solved laws."""
    sf = run_dir / "states.json"
    states = CH.load_states(sf)
    n_pass = len(list(run_dir.glob("closure_offer_p*.json")))
    solved_ids = sorted(i for i, s in states.items() if s["solved"])
    others = {i: s["law"] for i, s in states.items() if not s["solved"] and s.get("closure_offered_at", -1) < len(solved_ids)}
    summary = {"pass": n_pass, "hook": hook_name, "solved_laws": len(solved_ids), "offered": len(others), "written": K.now()}
    if not solved_ids or not others:
        summary.update(settled=[], note="nothing to offer")
        return summary
    (run_dir / f"closure_offer_p{n_pass}.json").write_text(json.dumps({**summary, "solved_ids": solved_ids, "offered_ids": sorted(others)}))
    by_law = {}
    for i in solved_ids:
        by_law.setdefault(states[i]["law"], []).append(i)
    t0 = time.time()
    res = hook(solved={states[i]["law"]: list(states[i]["proofs"]) for i in solved_ids}, others=dict(others),
               out_dir=run_dir / "closure", tag=f"cl{n_pass}") or {}
    settled, unchained = [], []
    for j in others:
        states[j]["closure_offered_at"] = len(solved_ids)
        r = res.get(j)
        if not r:
            continue
        chain = [(_as_eq(g), p) for g, p in (r.get("chain") or [])]
        via = r.get("via")
        via_txt = show_law(_as_eq(via)) if via is not None else None
        src = sorted({i for t, ids in by_law.items() if via_txt is not None and show_law(parse_law(t)) == via_txt for i in ids})
        if not chain or chain[-1][0] is not None:
            unchained.append({"law": j, "via": via_txt, "sources": src})
            continue
        s = states[j]
        s.update(solved=True, solved_in=f"closure pass {n_pass}", cuts=[g for g, _ in chain if g is not None], proofs=chain,
                 closure={"via": via_txt, "sources": src, "kind": r.get("kind"), "pass": n_pass, "hook": hook_name})
        s["closure_secs"] = round(float(r.get("secs") or 0.0), 2)
        s["secs"] = round(s["secs"] + s["closure_secs"], 2)
        settled.append({"law": j, "via": via_txt, "sources": src, "links": len(chain)})
    CH.dump_states(states, sf)
    summary.update(settled=settled, settled_without_chain=unchained, wall_secs=round(time.time() - t0, 1), finished=K.now())
    with (run_dir / "closure.jsonl").open("a") as fh:
        fh.write(json.dumps(summary) + "\n")
    return summary


# ------------------------------------------------------------------ certificates, hooks, the hits ledger
def cert_needed(run_dir: Path, states: dict) -> list:
    """solved laws whose entry in lean_report.json is missing or stale (law, number of cuts or file hash differ)."""
    rf = run_dir / "lean_report.json"
    rep = json.loads(rf.read_text()) if rf.exists() else {}
    out = []
    for i, s in states.items():
        if not s["solved"]:
            continue
        r = rep.get(i)
        f = K.LAB / r["file"] if r and r.get("file") else None
        if not r or r.get("law") != s["law"] or r.get("cuts") != len(s["cuts"]) or (f is not None and (not f.exists() or K.sha_file(f) != r.get("sha256"))):
            out.append(i)
    return out


def _cert_one(run_dir: Path, i: str, s: dict) -> dict:
    """one law: the per-law body of p8.arm8.certify (same generator, same Lean command, same acceptance tests)."""
    rec = {"law": s["law"], "cuts": len(s["cuts"])}
    t0 = time.time()
    try:
        src = LC.full_file(parse_law(s["law"]), s["proofs"])
        f = run_dir / "lean" / f"{i}.lean"
        f.write_text(src, encoding="utf-8")
        p = subprocess.run(A.LEAN + [str(f)], capture_output=True, text=True, timeout=600)
        o = p.stdout + p.stderr
        ax = [l for l in o.splitlines() if "axioms" in l]
        bad = p.returncode != 0 or "error" in o or "sorry" in o
        ok_ax = bool(ax) and all(x.strip() in STD_AXIOMS for l in ax if "depends on axioms" in l
                                 for x in l.split("[", 1)[1].rstrip("]").split(","))
        rec.update(lean_ok=(not bad) and ok_ax, axioms=ax, sha256=K.sha_file(f), file=str(f.relative_to(K.LAB)))
        if bad:
            rec["lean_output"] = o[:600]
    except (LC.CertError, subprocess.TimeoutExpired) as e:
        rec.update(lean_ok=False, error=f"{type(e).__name__}: {e}")
    rec.update(lean_secs=round(time.time() - t0, 1), compiled=K.now())
    return rec


def certify(run_dir: Path, max_secs: float = 85.0, workers: int = 2) -> dict:
    """Incremental, time-capped form of p8.arm8.certify (which recompiles every solved law in one go): compiles only
    the solved laws whose report entry is missing or stale, at most two Lean processes at a time, writes
    lean_report.json (arm8's format) after every wave, and starts no new wave after max_secs.  Returns
    {"compiled": n, "pending": [ids still to do]}; run the stage again while pending is not empty."""
    states = CH.load_states(run_dir / "states.json")
    need = cert_needed(run_dir, states)
    rf = run_dir / "lean_report.json"
    rep = json.loads(rf.read_text()) if rf.exists() else {}
    (run_dir / "lean").mkdir(exist_ok=True)
    w = max(1, min(int(workers), 2))
    t0, n = time.time(), 0
    with ThreadPoolExecutor(w) as ex:
        for k in range(0, len(need), w):
            if time.time() - t0 > max_secs:
                break
            wave = need[k:k + w]
            for i, rec in zip(wave, ex.map(lambda i: _cert_one(run_dir, i, states[i]), wave)):
                rep[i] = rec
                n += 1
            tmp = rf.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(rep, indent=1))
            os.replace(tmp, rf)
    return {"compiled": n, "pending": need[n:]}


def cert_view(law_text: str, rep: dict):
    """what the ledger says about one Lean certificate: arm8.certify's record plus this module's own static checks."""
    if not rep:
        return None
    out = {"file": rep.get("file"), "sha256": rep.get("sha256"), "axioms": rep.get("axioms"), "lean_ok": bool(rep.get("lean_ok")),
           "error": rep.get("error")}
    f = K.LAB / rep["file"] if rep.get("file") else None
    if f is None or not f.exists():
        out.update(lean_ok=False, file_present=False)
        return out
    src = f.read_text(encoding="utf-8")
    words = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", src))
    used = sorted({x.strip() for l in (rep.get("axioms") or []) if "depends on axioms" in l for x in l.split("[", 1)[1].rstrip("]").split(",")})
    out.update(file_present=True, sha256_now=K.sha_file(f), forbidden_tokens=[w for w in FORBIDDEN if w in words],
               statement_ok=src.startswith(LC.problem_header(parse_law(law_text))) and src.endswith(LC.FOOTER)
               and "theorem solution : Problem.TrivialGoal" in src and "import" not in words,
               axioms_used=used, axioms_standard=all(x in STD_AXIOMS for x in used))
    out["verified"] = bool(out["lean_ok"] and out["statement_ok"] and not out["forbidden_tokens"] and out["axioms_standard"]
                           and out["sha256_now"] == out["sha256"] and rep.get("axioms"))
    return out


def resolve_hook(spec, slots=(), what="hook"):
    """An optional callable slot.  spec: 'module:function', 'auto' (the names in `slots`, skipped when absent) or
    'none'.  Returns (callable or None, name or None); an explicitly named hook that is missing is an error."""
    if spec in (None, "", "none"):
        return None, None
    for sp in (slots if spec == "auto" else (spec,)):
        mod, _, fn = sp.partition(":")
        try:
            f = getattr(importlib.import_module(mod), fn or "judge")
        except (ImportError, AttributeError):
            if spec != "auto":
                raise SystemExit(f"{what} {sp} not found")
            continue
        return f, sp
    return None, None


def resolve_judge(spec):
    """The ALPS-judge slot: called as f(law_text=..., lean_file=Path, goal='trivial'), returns a dict with
    'accepted' (bool).  p8.alps_judge8.judge_trivial(law_text, body) -> (accepted, reasons) needs a three-line wrapper
    (body = the Lean file minus LC.problem_header and LC.FOOTER); see runs8/agents/hunt/REVIEW.md."""
    return resolve_hook(spec, JUDGE_SLOTS, "judge hook")


def resolve_closure(spec):
    """The implication-closure slot: see closure_pass for the call signature."""
    return resolve_hook(spec, CLOSURE_SLOTS, "closure hook")


def tt_factory():
    """Trace-Tree check (A4: the only allowed access).  Called only with --tt and only for solved laws."""
    cwd = os.getcwd()
    os.chdir(K.LAB)                                                  # tools.tt_check reads its index by a relative path
    try:
        from tools import tt_check
        return tt_check.TT()
    finally:
        os.chdir(cwd)


def _jsonl(path: Path) -> list:
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()] if path.exists() else []


def proposer_kind(prov: dict) -> str:
    if prov.get("symbolic") == "rand":
        return "symbolic control (random small equations)"
    if prov.get("symbolic") == "oracle":
        return "oracle: lemmas of a stored proof of the same law (development device, never an arm)"
    return "LoRA" if prov.get("adapter") else "untrained base model"


def ledger(run_dir: Path, judge=None, judge_name=None, tt=False, tt_make=tt_factory) -> list:
    """Rewrites hits.jsonl: one record per solved law, built from states.json, prov.json, hunt.json and
    lean_report.json; hook results are cached in judge.jsonl / tt.jsonl (keyed by law id and certificate hash)."""
    states = CH.load_states(run_dir / "states.json")
    prov = json.loads((run_dir / "prov.json").read_text())
    hunt = json.loads((run_dir / "hunt.json").read_text()) if (run_dir / "hunt.json").exists() else {}
    rep = json.loads((run_dir / "lean_report.json").read_text()) if (run_dir / "lean_report.json").exists() else {}
    hf = run_dir / "hits.jsonl"
    old = {r["id"]: r for r in _jsonl(hf)}
    judged = {(r["id"], r["cert_sha256"]): r for r in _jsonl(run_dir / "judge.jsonl")}
    tts = {r["id"]: r for r in _jsonl(run_dir / "tt.jsonl")}
    tt_obj = None
    out = []
    for i, s in states.items():
        if not s["solved"]:
            continue
        cuts = [show_law(c) for c in s["cuts"]]
        clo = s.get("closure")
        uses, essential = None, None
        if not clo:
            try:
                uses, essential = chain_deps(s)
            except Exception:                                        # the dependency analysis is information, not a gate
                uses, essential = None, None
        tr = s.get("transferred", [])
        tr_cuts = {t["cut"] for t in tr}
        ess_txt = None if essential is None else [cuts[k] for k in essential]
        tr_used = [t for t in tr if ess_txt is None or t["cut"] in ess_txt]
        if clo:
            how = "closure: the law implies the law of a solved chain (closure hook); the composed chain is certified by the Lean stage"
        elif not cuts or essential == []:
            how = "prover alone: x = y follows from the law within the leg time; no proposed lemma is used"
        elif essential is None:
            how = ("undetermined: the refutations could not be analysed; the chain holds "
                   + ("transferred cuts" if tr else "only this law's own cuts"))
        elif tr_used and all(w in tr_cuts for w in ess_txt):
            how = "transfer: every lemma the proof uses came from other laws' chains (serendipity pass)"
        elif tr_used:
            how = "proposer + transfer: the proof uses lemmas of this law's proposer and of other laws' chains"
        else:
            how = "proposer: the proof uses lemmas proposed for this law"
        cert = cert_view(s["law"], rep.get(i))
        verified = bool(cert and cert.get("verified"))
        rec = {"id": i, "law": s["law"], "set_file": hunt.get("set_file"), "set_sha256": hunt.get("set_sha256"),
               "open_list_sha256": hunt.get("open_list_sha256"), "solved_by": how, "solved_in": s.get("solved_in", "proposer rounds"),
               "chain": cuts, "essential_cuts": ess_txt, "link_uses": uses, "transferred": tr,
               "source_laws": sorted(set(clo["sources"]) if clo else {x for t in tr_used for x in t["sources"]}),
               "closure": clo,
               "prover_secs": s["secs"], "serendipity_secs": s.get("ser_secs", 0.0), "legs": s["legs"], "candidates_tried": s["tried"],
               "leg_seconds": prov.get("leg_seconds"), "prover": "Vampire 5.1.0 (WSL), strategies D10 and LRS of p8.tptp.CLEAN",
               "proposer": {"arm": prov.get("arm"), "kind": proposer_kind(prov), "model": prov.get("model"), "adapter": prov.get("adapter"),
                            "adapter_sha256": prov.get("adapter_sha256"), "symbolic": prov.get("symbolic"), "seed": prov.get("seed"),
                            "k": prov.get("k"), "T": prov.get("T"), "prompt": prov.get("prompt"),
                            "prompt_head_sha256": prov.get("prompt_head_sha256")},
               "lean": cert, "acceptance": VERIFIED if verified else CHECKER}
        j = judged.get((i, cert["sha256"])) if cert and cert.get("sha256") else None
        if j is None and judge is not None and verified:
            try:
                res = dict(judge(law_text=s["law"], lean_file=K.LAB / cert["file"], goal="trivial"))
            except Exception as e:
                res = {"accepted": False, "error": f"{type(e).__name__}: {e}"}
            j = {"id": i, "cert_sha256": cert["sha256"], "judge": judge_name, "checked_at": K.now(), "result": res,
                 "accepted": bool(res.get("accepted"))}
            with (run_dir / "judge.jsonl").open("a") as fh:
                fh.write(json.dumps(j, default=str) + "\n")
        rec["judge"] = j
        rec["label"] = LABEL_NOJUDGE if j is None else LABEL_BOTH if j["accepted"] else LABEL_LAB
        t = tts.get(i)
        if t is None and tt:
            tt_obj = tt_obj or tt_make()
            t = {"id": i, "trace_tree": tt_obj.verdict(s["law"]), "checked_at": K.now()}
            with (run_dir / "tt.jsonl").open("a") as fh:
                fh.write(json.dumps(t) + "\n")
        rec["trace_tree"] = t["trace_tree"] if t else "not run"
        rec["reportable"] = bool(verified and j is not None and t is not None)
        rec["novelty"] = "new to this system (no public-record check has been run by this script)"
        rec["credit"] = "not assigned: INVARIANTS A7 needs the matched controls and the 10x symbolic arm first"
        rec["first_recorded"] = old.get(i, {}).get("first_recorded") or K.now()
        rec["updated"] = K.now()
        out.append(rec)
    tmp = hf.with_suffix(".jsonl.tmp")
    tmp.write_text("".join(json.dumps(r) + "\n" for r in out))
    os.replace(tmp, hf)
    return out


# ------------------------------------------------------------------ commands
def run_dir_of(a) -> Path:
    if a.out:
        p = Path(a.out)
        return p if p.is_absolute() else K.LAB / p
    return HUNTS / f"{a.name}_{set_path_of(a.set).stem}_s{a.seed}"


def cmd_run(a) -> int:
    if not a.set:
        raise SystemExit("hunt8 run needs --set (development: runs8/sets/dev.json with --id-below L0300)")
    sp = set_path_of(a.set)
    g = gate(sp)
    stages = [x for x in a.stages.split(",") if x]
    assert all(x in STAGES for x in stages), f"stages are {STAGES}"
    if a.symbolic == "oracle" and (sp.name == "targets.json" or not a.oracle_file):
        raise SystemExit("the oracle proposer is a development device: it needs --oracle-file and is refused on targets.json")
    if a.tt and (sp.name == DEV_SET or a.symbolic == "oracle"):
        raise SystemExit("--tt (the Trace-Tree check) is for hits of a real hunt only, never for a development run")
    if any(x in stages for x in AC_STAGES) and not K.on_ac():
        K.log(f"on battery: not starting (stages {[x for x in stages if x in AC_STAGES]} need AC power; status and ledger do not)")
        return 2
    laws = load_laws(sp, read_ids("@" + a.ids_file if a.ids_file else a.ids), a.id_below, a.limit)
    if not laws:
        raise SystemExit("the selection is empty")
    dev_guard(sp, laws)
    if a.symbolic == "oracle":
        firewall_guard(laws)
    run_dir = run_dir_of(a)
    run_dir.mkdir(parents=True, exist_ok=True)
    hf = run_dir / "hunt.json"
    if hf.exists():
        h = json.loads(hf.read_text())
        if h["set_sha256"] != g["set_sha256"] or h["ids"] != list(laws) or h["open_list_sha256"] != g["open_list_sha256"]:
            raise SystemExit(f"{run_dir} belongs to another law set or selection; use another --out or --name")
    else:
        hf.write_text(json.dumps({**g, "hunt": a.name, "started": K.now(), "n_laws": len(laws), "ids": list(laws),
                                  "selection": {"ids": a.ids, "id_below": a.id_below, "limit": a.limit},
                                  "args": {k: v for k, v in vars(a).items() if k != "cmd"}}, indent=1))
    if "propose" in stages:
        # p8.arm8 (and run_oracle) count texts_r<k>.json files as done rounds, but write them BEFORE the legs: a run
        # killed in between would skip that round on resume.  Such a file is set aside (renamed, kept as evidence).
        from p8.iterate8 import repair_arm_resume
        moved = repair_arm_resume(run_dir)
        if moved:
            K.log(f"set aside proposals of unfinished rounds (kept, renamed orphan*): {moved}")
        rc = run_oracle(a, laws, run_dir) if a.symbolic == "oracle" else A.run(a, laws, run_dir)
        if rc:
            return rc
    if not (run_dir / "states.json").exists():
        K.log("no states yet: nothing to do for the later stages")
        return 0
    if "ser" in stages:
        s = serendipity(run_dir, a.b, a.workers, a.ser_legs, a.ser_max)
        K.log(f"serendipity pass {s['pass']}: {s['pool_cuts']} cuts of {s['source_laws']} solved laws offered to {s['laws_offered']} unsolved laws; "
              f"cuts taken {len(s['transfers'])}; solved in the pass {len(s['solved_in_pass'])} (with a taken cut: {len(s['solved_with_taken_cut'])})")
    if "closure" in stages:
        hook, hname = resolve_closure(a.closure)
        if hook is None:
            K.log("closure hook: absent, skipped")
        else:
            c = closure_pass(run_dir, hook, hname)
            K.log(f"closure pass {c['pass']} ({hname}): offered {c['offered']} laws; settled {len(c.get('settled', []))}")
    if "cert" in stages:
        c = certify(run_dir, a.cert_secs, a.workers)
        K.log(f"Lean certificates: compiled {c['compiled']} now; still pending {len(c['pending'])} (run the cert stage again while pending)")
    if "ledger" in stages:
        judge, jname = resolve_judge(a.judge)
        hits = ledger(run_dir, judge, jname, a.tt)
        K.log(f"hits ledger: {len(hits)} records in {run_dir / 'hits.jsonl'} (judge hook: {jname or 'absent, skipped'}; Trace-Tree: {'on' if a.tt else 'off'})")
    cmd_status(a)
    return 0


def status_tables(run_dir: Path) -> dict:
    """Everything `status` prints, computed from stored files only."""
    rd = lambda n: json.loads((run_dir / n).read_text()) if (run_dir / n).exists() else {}
    hunt, prov, rep = rd("hunt.json"), rd("prov.json"), rd("lean_report.json")
    states = CH.load_states(run_dir / "states.json") if (run_dir / "states.json").exists() else {}
    hits = _jsonl(run_dir / "hits.jsonl")
    ser = _jsonl(run_dir / "serendipity.jsonl")
    count = lambda xs: {k: sum(1 for x in xs if x == k) for k in sorted(set(xs))}
    solved = [i for i, s in states.items() if s["solved"]]
    tab = {"run": str(run_dir), "arm": prov.get("arm"), "proposer": proposer_kind(prov) if prov else None, "model": prov.get("model"),
           "adapter_sha256": prov.get("adapter_sha256"), "set_file": hunt.get("set_file"), "set_sha256": hunt.get("set_sha256"),
           "open_list_sha256": hunt.get("open_list_sha256"), "started": hunt.get("started"), "proposer_finished": prov.get("finished"),
           "laws": len(states), "rounds_on_disk": len(list(run_dir.glob("texts_r*.json"))), "solved": len(solved),
           "laws_with_a_cut": sum(1 for s in states.values() if s["cuts"]), "cuts": sum(len(s["cuts"]) for s in states.values()),
           "prover_secs": round(sum(s["secs"] for s in states.values()), 1),
           "prover_secs_per_law": round(sum(s["secs"] for s in states.values()) / max(len(states), 1), 2),
           "lean_report": len(rep), "lean_ok": sum(bool(r.get("lean_ok")) for r in rep.values()),
           "hit_records": len(hits), "solved_without_record": sorted(set(solved) - {h["id"] for h in hits}),
           "by_solved_by": count([h["solved_by"].split(":")[0] for h in hits]), "by_acceptance": count([h["acceptance"].split(" (")[0] for h in hits]),
           "by_label": count([h["label"] for h in hits]), "by_trace_tree": count([h["trace_tree"] for h in hits]),
           "reportable": sum(bool(h["reportable"]) for h in hits),
           "serendipity_passes": len(ser), "ser_offers": sum(s["offers"] for s in ser), "ser_cuts_taken": sum(len(s["transfers"]) for s in ser),
           "ser_solved_in_pass": sorted({j for s in ser for j in _sip(s)}),
           "ser_solved_with_taken_cut": sorted({j for s in ser for j in s.get("solved_with_taken_cut", [])}),
           "ser_prover_secs": round(sum(s.get("prover_secs", 0) for s in ser), 1)}
    clo = _jsonl(run_dir / "closure.jsonl")
    tab.update(closure_passes=len(clo), closure_settled=sorted({x["law"] for c in clo for x in c.get("settled", [])}),
               closure_settled_without_chain=sorted({x["law"] for c in clo for x in c.get("settled_without_chain", [])}))
    return {"summary": tab, "hits": hits, "serendipity": ser}


def _sip(rec: dict) -> list:
    """laws solved in a serendipity pass (records written before 22:19 on 2026-11-13 used the key solved_by_transfer)."""
    return rec.get("solved_in_pass", rec.get("solved_by_transfer", []))


def cmd_status(a) -> int:
    dirs = [run_dir_of(a)] if (a.out or a.cmd == "run") else sorted(d for d in Path(a.root or HUNTS).glob("*") if (d / "hunt.json").exists())
    if not dirs:
        print("no hunt run found")
    for d in dirs:
        t = status_tables(d)
        s = t["summary"]
        print(f"== {s['run']}")
        for k, v in s.items():
            if k != "run":
                print(f"   {k:24s} {v}")
        if t["hits"]:
            print(f"   {'id':8s} {'cuts':>4s} {'used':>4s} {'secs':>7s} {'solved by':22s} {'Lean':8s} {'TT':10s} label")
        for h in t["hits"]:
            ess = "?" if h["essential_cuts"] is None else len(h["essential_cuts"])
            lean = "-" if not h["lean"] else "verified" if h["lean"].get("verified") else "FAILED"
            print(f"   {h['id']:8s} {len(h['chain']):4d} {ess:>4} {h['prover_secs']:7.2f} {h['solved_by'].split(':')[0]:22s} {lean:8s} "
                  f"{h['trace_tree']:10s} {h['label']}" + (f" | sources {h['source_laws']}" if h["source_laws"] else ""))
        for r in t["serendipity"]:
            print(f"   serendipity pass {r['pass']}: pool {r['pool_cuts']} cuts from {r['source_laws']} laws; offered to {r['laws_offered']} laws; "
                  f"cuts taken {len(r['transfers'])}; solved in the pass {_sip(r)}; prover {r.get('prover_secs', 0)} s")
            for x in r["transfers"]:
                print(f"      {x['law']} took '{x['cut']}' from {x['sources']}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "status"])
    ap.add_argument("--set", default=None, help="REQUIRED for run (no default, so that a development command can never "
                    "fall through to the targets): law-set file (JSON with 'laws': {id: text}) or a name in runs8/sets/")
    ap.add_argument("--name", default="L1")
    ap.add_argument("--out", default=None, help="run directory (default runs8/hunt/<name>_<set>_s<seed>)")
    ap.add_argument("--root", default=None, help="status: list every run under this directory")
    ap.add_argument("--ids", default=None, help="comma-separated ids, or @file.json holding a list (or {'ids': [...]})")
    ap.add_argument("--id-below", dest="id_below", default=None)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--stages", default=",".join(STAGES))
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--symbolic", default=None, choices=[None, "rand", "oracle"])
    ap.add_argument("--oracle-file", dest="oracle_file", default=None)
    ap.add_argument("--judge", default="none", help="ALPS-judge slot: module:function, auto or none (default)")
    ap.add_argument("--closure", default="none", help="implication-closure slot: module:function, auto or none (default)")
    ap.add_argument("--tt", action="store_true", help="Trace-Tree check of every solved law (never in a dry run)")
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--sub-legs", dest="sub_legs", type=int, default=6)
    ap.add_argument("--ser-legs", dest="ser_legs", type=int, default=6)
    ap.add_argument("--ser-max", dest="ser_max", type=int, default=400)
    ap.add_argument("--cert-secs", dest="cert_secs", type=float, default=85.0, help="no new Lean compile wave starts after this many seconds")
    ap.add_argument("--ids-file", dest="ids_file", default=None, help="JSON file holding a list of ids (or {'ids': [...]})")
    ap.add_argument("--patience", type=int, default=2)
    ap.add_argument("--b", type=float, default=2)
    ap.add_argument("--budget", type=float, default=120)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=40000)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    if a.cmd == "status":
        return cmd_status(a)
    K.low_priority()
    return cmd_run(a)


if __name__ == "__main__":
    sys.exit(main() or 0)
