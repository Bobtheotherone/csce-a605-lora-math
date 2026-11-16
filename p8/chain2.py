"""Phase 8: lemma chains, second leg runner.  p8/chain.py is unchanged and its state format is kept:
    {"law", "cuts": [eq], "proofs": [(eq or None, proof text)], "secs", "legs", "solved", "tried"}
legs2 only ADDS keys: "ledger" (one entry per prover run), "secs0" (seconds charged before the ledger existed) and
"cut_info" (per cut: round, strategy, seconds of the run that proved it).  chain.dump_states / load_states work
unchanged on these states (re-exported here).

What is different from chain.legs
  * three modes.  mode="multi": one call per law and strategy with the conjecture W1 | ... | Wk | x = y (as
    chain.legs).  mode="single": one call per candidate and one for x = y, all laws in one driver call, every
    candidate proved in the round becomes a cut at once.  mode="multi_c" (reviewer, 2026-11-16): "multi" plus one
    call of x = y alone per law and round (see legs2).
  * every proof a round paid for is used: if two strategies prove two different disjuncts, both become cuts
    (chain.legs keeps the first strategy's proof only and drops the law when proved_goal cannot tell).
  * an exact ledger (INVARIANTS I6): one entry per prover run, keyed by result file and job id, so a run is charged
    exactly once, also when a call is repeated over a resumed result file.  state["secs"] == secs0 + sum(ledger).
    The seconds are the wall-clock seconds of the Vampire process as the WSL driver measured them (process start
    included), not CPU seconds.
  * job ids contain a hash of the problem text and the timeout: a result file that is reused with other candidates
    can never hand back a stale record (chain.legs reuses "<tag>_r<round>.jsonl" by law id alone).
  * prune(): drops the cuts the final proof does not depend on (closure over the axioms each refutation used).

Measured 2026-11-13 (runs8/agents/chain2/, script exp_chain2.py; REPORT.md has the tables) on 15 non-target
development laws: the 15 slowest tier-1 theorems with an id below L0300; candidates = a 30 % random sample (seed
20261113) of the Skolem-free lemmas of the law's own clean proof, 134 candidates in all; strategy D10 only,
2 workers, one run of each arm, on a machine shared with about 30 other jobs.
  (a) multi,  b = 2 s:   15 driver calls, 108 runs,  8.95 prover s, 11.47 s wall, 13 of 15 solved (info_multi.json)
      single, b = 0.5 s:  4 driver calls, 182 runs, 41.90 prover s, 23.16 s wall, 14 of 15 solved (info_single.json)
      multi with D10 AND LRS, b = 2 s: 13 driver calls, 184 runs, 40.66 prover s, 43.33 s wall, 13 of 15 solved
      (info_multi2.json; recomputed by the reviewer: runs8/agents/chain2/review_recompute.json): the second
      strategy multiplied the prover seconds by 4.5 and solved nothing more.
      Multi costs 4.7 times fewer prover seconds: a candidate the prover cannot reach costs single mode b in every
      round, and single mode pays for every candidate even when x = y is provable at once (12 of the 15 laws).
      Neither arm dominates.  L0158 is solved only by multi (0.47 s; each cut is proved from the earlier cuts);
      L0286 and L0248 only by single (9.06 s and 19.41 s; 9 and 13 cuts proved from the law alone, then x = y
      within 0.5 s, although D10 needs 2.2 s for L0248 without cuts and did not prove L0286 first in 5 s).
      Continuing the multi run with a single-goal harvest and more multi legs (info_hybrid.json) cost 25.12 more
      prover seconds and solved neither: with multi's cuts as axioms, L0286 proved no further candidate in 0.5 s.
  (b) overhead.json: a driver call with nothing to run (WSL + python3 start) takes 0.32 to 0.42 s; one Vampire
      run of a trivial problem takes 0.01 to 0.02 s.  The first leg of the 15 laws: one driver call per law
      6.07 s wall for 0.39 prover s; all in one driver call 0.49 s wall (2 workers), 0.75 s (1 worker).  So per-law
      calls are about 94 % WSL start-up, and one call per round removes it; what remains is one start-up per
      round, which is why multi's 15 rounds took 11.47 s wall for 8.95 prover s.
  (c) the ledger: in all three stored runs state["secs"] equals the ledger sum for every law (tests8).
  (d) prune: multi run, 13 solved chains, 81 cuts, 10 dropped (each cut builds on the earlier ones); single run,
      the 2 chains with cuts: 22 cuts, 11 dropped.  All 27 pruned chains compile with Lean 4.35 and use only
      propext, Classical.choice, Quot.sound (prune_multi.json, prune_single.json).  The UNPRUNED chain of L0248
      does not compile: a `grind` step of the last link hits the heartbeat limit with all 13 cuts in context
      (full_failure_L0248.json); pruned to 7 cuts it compiles in 14.51 s.  Prune before certifying.
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from p8 import lean_cert as LC
from p8 import tptp as T
from p8.chain import dump_states, load_states, new_state, norm_eq   # noqa: F401  (same state format)

LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROVED = ("Theorem", "Unsatisfiable", "ContradictoryAxioms")


# ------------------------------------------------------------------ the ledger
def ledger_total(state: dict) -> float:
    return round(float(state.get("secs0", 0.0)) + sum(e["secs"] for e in state.get("ledger", [])), 2)


def charge_many(state: dict, entries) -> float:
    """entries: [(key, seconds, info dict)], one per prover run.  Appends those whose key is not in the ledger yet
    and returns the seconds newly charged.  state["secs"] is kept equal to secs0 + the sum of the ledger, where
    secs0 is what the state had been charged before its first ledger entry (for example by p8.chain.legs).
    Linear in the ledger length per call (legs2 calls it once per law and round)."""
    if "ledger" not in state:
        state["ledger"] = []
        state["secs0"] = float(state.get("secs", 0.0))
    seen = {e["key"] for e in state["ledger"]}
    new = 0.0
    for key, secs, info in entries:
        if key in seen:
            continue
        seen.add(key)
        state["ledger"].append({"key": key, "secs": float(secs), **info})
        new += float(secs)
    state["secs"] = ledger_total(state)
    return new


def charge(state: dict, key: str, secs: float, **info) -> bool:
    """One ledger entry per prover run.  Returns False (and charges nothing) if `key` is already in the ledger."""
    n = len(state.get("ledger", ()))
    charge_many(state, [(key, secs, info)])
    return len(state["ledger"]) > n


def _h(text: str, b) -> str:
    return hashlib.sha1(f"{b}|{text}".encode()).hexdigest()[:10]


def _batch(jobs, path, workers, log):
    try:
        return T.run_batch(jobs, path, workers, log)
    except FileNotFoundError:                                       # the driver wrote nothing at all
        log("no result file:", path)
        return {}


# ------------------------------------------------------------------ legs
def legs2(states: dict, cands: dict, b: float, out_dir: Path, tag: str, workers: int = 2, max_rounds: int = 8,
          budget: float = 1e9, strategies=("D10", "LRS"), mode: str = "multi", max_jobs: int | None = None,
          log=print, collapse_strategies=None) -> dict:
    """states: {id: state}; cands: {id: [canonical equations]}; b: prover timeout per run in seconds.
    Repeats rounds while some law proves a new lemma.  In a round, ALL laws' runs go into one driver call (or into
    chunks of max_jobs runs).  A law stops when x = y is proved, when a round proves nothing new for it, or when
    its ledger reaches `budget`.  Returns a dict of timings: per round the number of runs, the wall seconds of the
    driver call(s) and the prover seconds charged; states are updated in place.

    mode="multi"  one run per law and strategy, conjecture W1 | ... | Wk | x = y; the prover stops at the first
                  disjunct it proves, so a round yields at most one cut per strategy.
    mode="multi_c" (added by the reviewer, 2026-11-16) as "multi", plus one run of x = y ALONE from the law and the
                  current cuts, with the strategies in `collapse_strategies` (default: the first strategy).  The
                  multi-goal run proves the EASIEST provable disjunct, which is often a useless lemma: in the stored
                  multi run x = y was proved in round 0 for none of the 15 laws although D10 proves 12 of them
                  without any cut within 0.5 s (info_multi.json, info_single.json), and in the oracle-headroom runs
                  with all proof lemmas as candidates 16 of 21 laws hit the 10-leg cap (one cut per leg).
                  With no candidate the extra run is skipped (the multi-goal run is then x = y alone).
    mode="single" one run per candidate and strategy plus one for x = y; use a small b.  Every candidate proved in
                  the round becomes a cut.  If x = y is proved the round's other proofs are charged but not kept.

    Measured (15 non-target laws, 134 oracle candidates, D10, 2 workers; module docstring and
    runs8/agents/chain2/REPORT.md): multi at b = 2 s used 8.95 prover s in 15 driver calls and solved 13;
    single at b = 0.5 s used 41.90 prover s in 4 driver calls and solved 14 (two laws multi missed, and it missed
    one multi solved).  A driver call costs 0.32 to 0.42 s of WSL start-up, a Vampire start 0.01 to 0.02 s; one
    driver call per law would have been about 94 % start-up.  (The builder's default: multi.)
    Reviewer's runs, 2026-11-16, same 15 laws and candidates (info_multic.json, info_multic_L10W0.json):
      multi_c, D10 (+ x = y alone with D10), b = 2 s:      3 rounds, 36 runs, 10.49 prover s, 15 of 15 solved
      multi_c, L10 + W0 (+ x = y alone with L10), b = 1 s: 1 round,  45 runs,  3.35 prover s, 15 of 15 solved
    On the 21 oracle-headroom laws with ALL the lemmas of their own proofs as candidates (b = 1 s, D10 + LRS):
    multi solves 10 (10 stopped by the 10-leg cap), multi_c 20 (runs8/agents/oracle-headroom/cfg2/).
    On 20 development laws the prover does not solve alone, with 32 random candidates (one round, 6 legs at most;
    runs8/agents/chain2/round_cost_*.json): multi_c with L10 + W0 at b = 1 s costs 3.05 prover s per law, multi with
    D10 + LRS at b = 2 s 4.07; neither proves a cut or solves a law there.
    Recommended: mode="multi_c", strategies=("L10", "W0") (register them with p8.strategies8.install()), b = 1 s;
    prune() before lean_cert.
    """
    assert mode in ("multi", "multi_c", "single"), mode
    cstrats = tuple(strategies[:1] if collapse_strategies is None else collapse_strategies)
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    info = {"mode": mode, "b": b, "strategies": list(strategies), "workers": workers, "rounds": [],
            "wall": 0.0, "prover_secs": 0.0, "driver_calls": 0, "runs": 0}
    if mode == "multi_c":
        info["collapse_strategies"] = list(cstrats)
    live = {}
    for i, cs in cands.items():
        s = states[i]
        if s["solved"]:
            continue
        seen, out = {show_law(x) for x in s["cuts"]}, []
        for c in cs:
            k = show_law(c)
            if k not in seen:
                seen.add(k)
                out.append(c)
        live[i] = out
    for rnd in range(max_rounds):
        jobs, meta = [], {}
        for i, cs in live.items():
            s = states[i]
            if s["solved"] or s["secs"] >= budget:
                continue
            law = parse_law(s["law"])
            if mode in ("multi", "multi_c"):
                plist = [("M", T.multi_problem(law, s["cuts"], cs), strategies)]
                ctext = T.problem(law, s["cuts"], None)
                # a run of x = y alone that already failed with the same axioms and the same b is not repeated
                # (state["c_failed"]: hashes of failed collapse problems); in an arm it would otherwise rerun in the
                # first leg of every round that starts from unchanged cuts
                if mode == "multi_c" and cs and _h(ctext, b) not in s.get("c_failed", ()):
                    plist.append(("C", ctext, cstrats))
            else:
                plist = [("C", T.problem(law, s["cuts"], None), strategies)]
                plist += [(f"G{k}", T.problem(law, s["cuts"], c), strategies) for k, c in enumerate(cs)]
            for kind, text, sts in plist:
                for st in sts:
                    jid = f"{i}|{kind}|{st}|{_h(text, b)}"
                    jobs.append({"id": jid, "tptp": text, "args": T.CLEAN[st], "timeout": b})
                    meta[jid] = (i, kind, st)
        if not jobs:
            break
        chunks = [jobs] if not max_jobs else [jobs[k:k + max_jobs] for k in range(0, len(jobs), max_jobs)]
        t0 = time.time()
        res, where = {}, {}
        for ci, chunk in enumerate(chunks):
            path = out_dir / (f"{tag}_r{rnd}.jsonl" if len(chunks) == 1 else f"{tag}_r{rnd}_c{ci}.jsonl")
            r = _batch(chunk, path, workers, log)
            for j in chunk:
                # the ledger key names the result file by its full path (reviewer's fix, 2026-11-16): keyed by the
                # file NAME alone, the same tag used in two output folders ran the prover twice but charged once
                where[j["id"]] = path.resolve().as_posix()
                if j["id"] in r:
                    res[j["id"]] = r[j["id"]]
        wall = time.time() - t0
        per, charged = {}, 0.0
        for jid, (i, kind, st) in meta.items():
            rec = res.get(jid)
            secs, status = (b, "Missing") if rec is None else (rec.get("secs", b), rec.get("status", "Unknown"))
            if charge(states[i], f"{where[jid]}|{jid}", secs, round=rnd, kind=kind, strategy=st, status=status,
                      mode=mode):
                charged += secs
            per.setdefault(i, {}).setdefault(kind, []).append((st, rec or {}))
        nxt, n_cut, n_sol, n_unk, n_trunc = {}, 0, 0, 0, 0
        for i, kinds in per.items():
            s, cs = states[i], live[i]
            s["legs"] += 1
            s["tried"] = s.get("tried", 0) + len(cs)
            new = []                                                # (goal index or -1, proof, strategy, seconds)
            for kind, runs in kinds.items():
                if mode == "multi_c" and kind == "C" and not any(r.get("status") in PROVED for _, r in runs):
                    h = _h(T.problem(parse_law(s["law"]), s["cuts"], None), b)
                    if h not in s.setdefault("c_failed", []):
                        s["c_failed"].append(h)
                for st, rec in runs:
                    if rec.get("status") not in PROVED or "proof" not in rec:
                        continue
                    n_trunc += is_truncated(rec["proof"])
                    if kind == "M":
                        g = T.proved_goal(rec["proof"], cs)
                        if g is None:
                            n_unk += 1
                            continue
                    else:
                        g = -1 if kind == "C" else int(kind[1:])
                    new.append((g, rec["proof"], st, rec.get("secs")))
            col = next((x for x in new if x[0] == -1), None)
            if col is not None:
                s["solved"] = True
                s["proofs"].append((None, col[1]))
                n_sol += 1
                continue
            done = set()
            for g, proof, st, secs in new:
                if g in done:
                    continue
                done.add(g)
                s["cuts"].append(cs[g])
                s["proofs"].append((cs[g], proof))
                s.setdefault("cut_info", []).append({"round": rnd, "strategy": st, "secs": secs, "mode": mode})
            n_cut += len(done)
            if done:
                nxt[i] = [c for k, c in enumerate(cs) if k not in done]
        info["rounds"].append({"round": rnd, "laws": len(per), "runs": len(jobs), "driver_calls": len(chunks),
                               "wall": round(wall, 2), "prover_secs": round(charged, 2), "new_cuts": n_cut,
                               "solved": n_sol, "unreadable": n_unk, "truncated_proofs": n_trunc})
        info["wall"] = round(info["wall"] + wall, 2)
        info["prover_secs"] = round(info["prover_secs"] + charged, 2)
        info["driver_calls"] += len(chunks)
        info["runs"] += len(jobs)
        live = nxt
        if not live:
            break
    return info


# ------------------------------------------------------------------ pruning
_AX = re.compile(r"^fof\((f\d+)\s*,\s*axiom\s*,.*\bfile\(.*,\s*'?(\w+)'?\s*\)\s*\)\s*\.\s*$", re.DOTALL)


def used_axioms(proof_text: str) -> set:
    """names of the input axioms ('law', 'lem0', 'lem1', ...) that the final $false of the refutation depends on."""
    k = proof_text.rfind("SZS output start Proof")
    body = proof_text[k:] if k >= 0 else proof_text
    names = {}
    for chunk in re.split(r"(?m)^(?=fof\()", body):
        c = chunk.strip()
        e = c.find("\n%")                                           # comment lines after the last formula
        if e >= 0:
            c = c[:e].strip()
        m = _AX.match(c)
        if m:
            names[m.group(1)] = m.group(2)
    core = T.refutation_core(T.proof_steps(proof_text))
    return {names[s[0]] for s in core if s[0] in names}


def is_truncated(proof_text: str) -> bool:
    """True when the start of the proof is missing.  p8/wsl_vampire.py keeps only the LAST 60,000 characters of
    Vampire's output, so a long proof loses its first steps (the input axioms and the negated conjecture).  Found by
    the reviewer on 2026-11-16: 63 of 4,163 stored proofs of the oracle-headroom legs, 1 of 478 of the strategy
    runs and 1 of 6,252 of runs8/data/prove_clean_t5.jsonl (runs8/agents/strategies/review_truncation.json)."""
    return "SZS output start Proof" not in proof_text


def deps(state: dict) -> list:
    """for each proof of the state, the sorted indices of the cuts its refutation used.  Relies on the encoding of
    T.problem / T.multi_problem: axiom lem<i> is state["cuts"][i] (cuts are only ever appended).  A truncated proof
    (is_truncated) is taken to use EVERY cut that was an axiom when it ran, so pruning never drops a cut on the
    evidence of a proof whose axiom lines were cut away."""
    out = []
    for k, (goal, proof) in enumerate(state["proofs"]):
        lim = len(state["cuts"]) if goal is None else k
        if is_truncated(proof):
            out.append(list(range(lim)))
            continue
        d = sorted(int(n[3:]) for n in used_axioms(proof) if n.startswith("lem"))
        if any(j >= lim for j in d):
            raise ValueError(f"proof {k} uses lem{max(d)}, which was not an axiom then (not well-founded)")
        out.append(d)
    return out


def prune(state: dict) -> dict:
    """Drops the cuts the final proof of x = y does not depend on.  Returns {"kept": indices of the cuts kept,
    "dropped": the others, "deps": deps(state), "chain": [(eq or None, proof)] for p8.lean_cert}."""
    proofs, cuts = state["proofs"], state["cuts"]
    if not proofs or proofs[-1][0] is not None:
        raise ValueError("the state has no finished chain (the last proof must be the one of x = y)")
    if len(proofs) != len(cuts) + 1 or any(show_law(proofs[k][0]) != show_law(cuts[k]) for k in range(len(cuts))):
        raise ValueError("proofs and cuts are not aligned")
    d = deps(state)
    need, stack = set(), list(d[-1])
    while stack:
        k = stack.pop()
        if k not in need:
            need.add(k)
            stack.extend(d[k])
    kept = sorted(need)
    return {"kept": kept, "dropped": [k for k in range(len(cuts)) if k not in need], "deps": d,
            "chain": [proofs[k] for k in kept] + [proofs[-1]]}


def lean_file(state: dict, pruned: bool = True) -> str:
    """complete Lean 4 file (ALPS statement, proof of Problem.TrivialGoal, #print axioms) for a solved state."""
    chain = prune(state)["chain"] if pruned else list(state["proofs"])
    return LC.full_file(parse_law(state["law"]), chain)


def compile_lean(path, timeout: float = 100.0) -> dict:
    """runs Lean on a file; ok only if it compiles without error or sorry and uses standard axioms only."""
    t0 = time.time()
    try:
        r = subprocess.run(LEAN + [str(path)], capture_output=True, text=True, timeout=timeout, encoding="utf-8",
                           errors="replace")
        out, rc = (r.stdout or "") + (r.stderr or ""), r.returncode
    except subprocess.TimeoutExpired:
        out, rc = "timeout", -1
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    axioms = None
    if m:
        axioms = sorted(a.strip() for a in m.group(1).split(",") if a.strip())
    elif "does not depend on any axioms" in out:
        axioms = []
    ok = rc == 0 and "error" not in out and "sorry" not in out and axioms is not None and set(axioms) <= STD_AXIOMS
    return {"ok": ok, "rc": rc, "secs": round(time.time() - t0, 2), "axioms": axioms, "tail": out[-300:]}
