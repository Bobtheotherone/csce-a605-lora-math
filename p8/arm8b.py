"""Phase 8: proposer arms for the collapse channel (AUDITED COPY of p8/arm8.py, agent arm-audit, 2026-11-13).
Proposers only propose; Vampire decides each leg and the Lean kernel accepts the final chain (p8.lean_cert).
Provenance is on disk before any prover call.

  python -m p8.arm8b run --set dev --name L1 --model Qwen3-4B --adapter artifacts/phase8/step-4B-r0 --k 32 --rounds 6
  python -m p8.arm8b run --set dev --name L0 --model Qwen3-4B                      (untrained base model, same prompt)
  python -m p8.arm8b run --set dev --name Srand --symbolic rand                    (no model: random small equations)
  python -m p8.arm8b cert --run <run name>                                         (Lean certificates for solved laws)
  python -m p8.arm8b table
A run directory runs8/arms/<name>_<set>_s<seed>/ holds prov.json (settings, hashes), texts_r<k>.json (prompts, seeds
and raw proposals of round k, written before the prover sees them), legs/ (prover outputs) and states.json.

Changes against p8/arm8.py (each marked "# FIX n" below; reasons in runs8/agents/arm-audit/REPORT.md):
  1 resume counts the rounds that states.json contains, not the texts files; the texts of an interrupted round are
    reused (never sampled twice) when they belong to the stored state, otherwise set aside and sampled again
  2 texts, states and prov are written atomically (temporary file, then os.replace)
  3 prov.json: more settings and hashes; a resume with different frozen settings is refused; resumes are recorded
  4 texts_r<k>.json also holds the prompts, the generator seeds, the state hash and the tag of the leg files
  5 every generate call of a round gets its own seed (the chunks of a round shared one seed)
  6 the symbolic control draws from a generator seeded by (seed, round, law), so a resume does not replay round 0
  7 deduplication also modulo swapping the two sides, and the law is compared in canonical form
  8 certify: one failing law no longer aborts the others; Lean output decoded as UTF-8; axioms parsed strictly;
    the generated source is refused if it contains sorry / admit / native_decide
  9 the generation time is summed into prov.json when the run ends (the variable gpu_secs was never stored)
 10 (takeover 2026-11-16) --root: the directory that holds the run directories is a parameter (default runs8/arms),
    for run, cert and table, so that tests and dry runs write only under their own scratch directories
 11 (takeover) --id-below N: only the laws whose numeric id is below N (e.g. 300: the development ids; the queue as
    written runs all 438 laws of dev.json, including the ids from L0300 on that are meant to stay untouched)
 12 (takeover) the generation seconds of set-aside (orphaned) proposals are counted too (cost ledger, I6)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import subprocess
import time
from pathlib import Path

from protected.phase5.terms5 import canon, parse_law, show_law, size
from p8 import chain as CH
from p8 import chain2 as C2
from p8 import common as K
from p8 import lean_cert as LC
from p8 import steps8 as S

ARMS = K.LAB / "runs8" / "arms"
SETS = K.LAB / "runs8" / "sets"
LEAN = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0"]
TOP_P = 0.95
STD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
FORBIDDEN = ("sorry", "admit", "native_decide")
# settings that define what is sampled and what the prover is asked: a resume must not change them (FIX 3)
FROZEN = ("arm", "model", "adapter", "adapter_sha256", "symbolic", "seed", "k", "T", "top_p", "max_new", "prompt",
          "prompt_head_sha256", "leg_seconds", "chunk", "tok_budget", "max_size", "sub_legs", "laws_sha256", "legs")
CODE = ("p8/arm8b.py", "p8/chain.py", "p8/chain2.py", "p8/steps8.py", "p8/tptp.py", "p8/lean_cert.py", "src/qwen5.py")


def load_set(name) -> dict:
    """{id: law text} in the notation of the training rows (protected.phase5.terms5.show_law: '*', first-seen variable
    names).  Set files that keep ALPS's own notation (the diamond) are converted here: on 2026-11-16 23:24 a run on
    such a set put the diamond into the prompts, which the proposer had never seen (run kept as *_badprompt)."""
    laws = json.loads((SETS / f"{name}.json").read_text())["laws"]
    return {i: show_law(parse_law(t)) for i, t in laws.items()}


def write_atomic(path: Path, text: str):
    """FIX 2: a crash during a write must not leave a truncated file (states.json holds the whole run)."""
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text)
    os.replace(tmp, path)


def eq_key(e) -> str:
    """FIX 7: deduplication key, invariant under renaming the variables and under swapping the two sides."""
    return min(show_law(canon(e[0], e[1])), show_law(canon(e[1], e[0])))


def rounds_done(states: dict) -> int:
    """FIX 1: number of rounds whose prover results are in the states (every finished round appends a history
    entry to each law that was live in it)."""
    return 1 + max((h["round"] for s in states.values() for h in s.get("history", [])), default=-1)


def state_tag(states: dict, live: list) -> str:
    """hash of everything a round's prompts and candidates depend on: the live laws, in order, with their cuts."""
    body = [[i, states[i]["law"], [show_law(c) for c in states[i]["cuts"]]] for i in live]
    return hashlib.sha256(json.dumps(body).encode()).hexdigest()


def gen_seed(seed: int, rnd: int, chunk_index: int) -> int:
    """FIX 5: one seed per generate call; distinct for distinct (seed, round, chunk) while round, chunk < 1000."""
    return (seed * 1000 + rnd) * 1000 + chunk_index


def rand_equations(rng, n, max_ops=3, nvars=3):
    """symbolic control: uniformly random small equations (at most max_ops operations per side)."""
    def term(ops):
        if ops == 0:
            return rng.randrange(nvars)
        k = rng.randrange(ops)
        return (term(k), term(ops - 1 - k))
    out = []
    while len(out) < n:
        a, b = term(rng.randint(0, max_ops)), term(rng.randint(0, max_ops))
        if a != b:
            out.append(show_law(parse_law(show_law((a, b)))))
    return out


def legs_multi_c(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
    """the arms' leg engine (integration 2026-11-16): p8.chain2.legs2 in mode multi_c, with the signature of
    p8.chain.legs.  Each round runs the multi-goal leg W1 | ... | Wk | x = y AND x = y alone from the law and the current
    cuts: a multi-goal leg proves the EASIEST provable disjunct, so a proposer offering many provable lemmas used up the
    leg cap before x = y was tried (prover-engine review, runs8/agents/_bundles/prover-engine.md)."""
    C2.legs2(states, cands, b, out_dir, tag, workers, max_rounds=max_rounds, budget=budget, strategies=strategies,
             mode="multi_c", log=K.log)


B_SINGLE = 0.3          # seconds for one candidate alone in the first phase of legs_single_c
SINGLE_PASSES = 2       # passes of that phase: a pass that proved a cut is followed by one over the rest (on the 39
                        # slowest stored proofs: 1 pass 20 solved, 3 passes 21 at 1.8 times the prover time)


def legs_single_c(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
    """leg engine for the night run of 2026-11-16 (the GPU, not the prover, is the bottleneck there, so every sampled
    candidate should be tested).  Phase 1: every candidate alone, B_SINGLE seconds, first strategy; each proved one
    becomes a cut at once (legs2 mode single, one pass; x = y from the old cuts is tried too).  Phase 2: the
    candidates still unproved go through legs_multi_c at b seconds (the easiest harder lemma per leg, and x = y alone
    from all cuts).  A multi-goal leg alone adopts at most max_rounds candidates per round, the easiest ones."""
    before = {i: len(states[i]["cuts"]) for i in cands}
    C2.legs2(states, cands, B_SINGLE, out_dir, tag + "s", workers, max_rounds=SINGLE_PASSES, budget=budget,
             strategies=tuple(strategies[:1]), mode="single", log=K.log)
    rest = {}
    for i, cs in cands.items():
        if states[i]["solved"]:
            continue
        got = {eq_key(c) for c in states[i]["cuts"][before[i]:]}
        rest[i] = [c for c in cs if eq_key(c) not in got]
    if rest:
        legs_multi_c(states, rest, b, out_dir, tag, workers, max_rounds=max_rounds, budget=budget, strategies=strategies)


def certify_chain(states, eqs: dict, out_dir, tag, workers=6):
    """the equations of a foreign proof (Prover9, Twee) as candidates for the Vampire chain: single passes while new
    cuts appear, then x = y from the cuts.  Only a chain that Vampire completes sets solved (and can compile to Lean)."""
    C2.legs2(states, eqs, 0.5, out_dir, tag + "i", workers, max_rounds=15, budget=1e9, strategies=("D10",),
             mode="single", log=K.log)
    rest = {i: [] for i in eqs if not states[i]["solved"]}
    for i in rest:
        states[i].pop("c_failed", None)
    if rest:
        legs_multi_c(states, {i: [c for c in eqs[i] if eq_key(c) not in {eq_key(x) for x in states[i]["cuts"]}][:8] for i in rest},
                     5.0, out_dir, tag + "j", workers, max_rounds=4, budget=1e9)


def legs_single_t(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
    """leg engine 'single_t' (2026-11-17 00:00): every candidate alone with Vampire (B_SINGLE seconds, as in single_c);
    the proved ones become cuts; then ONE Twee run of b seconds proves x = y from the law and all cuts.  Twee 2.6.1 is
    the strongest prover here for these laws (benchmark `known`: Twee alone at 60 s proves far more than Vampire or
    Prover9).  A Twee proof is stored (tw_proof); its lemmas go to the Vampire chain (certify_chain), and only that
    chain sets solved.  A candidate that is not a consequence of the law is never used: cuts are proved first."""
    from p8 import prov8
    from p8 import tptp as T
    out_dir = Path(out_dir)
    C2.legs2(states, cands, B_SINGLE, out_dir, tag + "s", workers, max_rounds=SINGLE_PASSES, budget=budget,
             strategies=("D10",), mode="single", log=K.log)
    jobs, live = [], {}
    for i in cands:
        s = states[i]
        if s["solved"] or s["secs"] >= budget or s.get("tw_proof"):
            continue
        job = prov8.twee_job("", parse_law(s["law"]), cuts=s["cuts"], timeout=b)
        job["id"] = f"{i}|TW{b}|{hashlib.sha256(job['tptp'].encode()).hexdigest()[:12]}"
        if job["id"] in s.get("tw_failed", []):                 # the same axioms already failed at this time limit
            continue
        jobs.append(job)
        live[job["id"]] = i
    new = {}
    if jobs:
        res = T.run_batch(jobs, out_dir / f"{tag}_tw.jsonl", workers, K.log)
        for jid, i in live.items():
            s, r = states[i], res.get(jid, {})
            s["secs"] = round(s["secs"] + r.get("secs", b), 2)
            s["legs"] += 1
            if r.get("status") == "Theorem" and r.get("proof"):
                s["tw_proof"], s["tw_secs"], s["tw_cuts"] = r["proof"], r.get("secs"), len(s["cuts"])
                new[i] = [e for e in prov8.twee_lemmas(r["proof"]) if CH.norm_eq(show_law(e)) is not None]
            else:
                s.setdefault("tw_failed", []).append(jid)
    if new:
        certify_chain(states, new, out_dir, tag, workers)


def legs_hints9f(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS")):
    """hints9 with feedback: the hint-matched equations that Prover9 derived are stored in state["known"]; the arm
    shows the latest of them in the next prompt (as the proved cuts are shown for the other engines)."""
    return legs_hints9(states, cands, b, out_dir, tag, workers, max_rounds, budget, strategies, feedback=True)


def legs_hints9(states, cands, b, out_dir, tag, workers=6, max_rounds=8, budget=1e9, strategies=("D10", "LRS"),
                feedback=False):
    """leg engine 'hints9' (night of 2026-11-16): the candidates of all rounds are HINTS of one Prover9 run per law and
    round (b seconds, conjecture x = y).  A hint only steers the search (Veroff's proof sketches); it is never assumed.
    A Prover9 proof is stored (p9_proof) and its equations go to the Vampire chain (certify_chain); solved is set only
    by that chain, so certificates and tables work as for the other engines."""
    from p8 import prov8
    from p8 import tptp as T
    out_dir = Path(out_dir)
    jobs, live = [], {}
    for i, cs in cands.items():
        s = states[i]
        if s["solved"] or s["secs"] >= budget:
            continue
        pool = s.setdefault("hints", [])
        have = {eq_key(parse_law(t)) for t in pool}
        for c in cs:
            if eq_key(c) not in have:
                have.add(eq_key(c))
                pool.append(show_law(c))
        if s.get("p9_proof"):
            continue
        job = prov8.p9_job("", parse_law(s["law"]), hints=[parse_law(t) for t in pool], timeout=b, feedback=feedback)
        job["id"] = f"{i}|P9H|{hashlib.sha256(job['tptp'].encode()).hexdigest()[:12]}"
        jobs.append(job)
        live[job["id"]] = (i, len(cs))
    new = {}
    if jobs:
        res = T.run_batch(jobs, out_dir / f"{tag}_p9.jsonl", workers, K.log)
        for jid, (i, n) in live.items():
            s, r = states[i], res.get(jid, {})
            s["secs"] = round(s["secs"] + r.get("secs", b), 2)
            s["legs"] += 1
            s["tried"] = s.get("tried", 0) + n
            if feedback:                            # equations Prover9 derived and selected through a hint, in order
                kn = s.setdefault("known", [])
                have_k = set(kn)
                for e in prov8.confirmed(r):
                    t = show_law(e)
                    if t not in have_k and CH.norm_eq(t) is not None:
                        have_k.add(t)
                        kn.append(t)
                s["given"] = r.get("given")
            if r.get("status") == "Theorem" and r.get("proof"):
                s["p9_proof"], s["p9_secs"], s["p9_hints"] = r["proof"], r.get("secs"), len(s["hints"])
                new[i] = [e for e in prov8.p9_equations(r["proof"]) if CH.norm_eq(show_law(e)) is not None]
    if new:
        certify_chain(states, new, out_dir, tag, workers)


def provenance(a, laws: dict) -> dict:
    code = {}
    for rel in CODE:
        f = K.LAB / rel
        code[rel] = K.sha_file(f) if f.exists() else None
    return {"arm": a.name, "model": a.model if not a.symbolic else None, "adapter": a.adapter, "symbolic": a.symbolic,
            "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.adapter else None, "seed": a.seed, "k": a.k,
            "T": a.T, "top_p": TOP_P, "max_new": a.max_new, "prompt": S.PROMPT_ID,
            "prompt_head_sha256": hashlib.sha256(S.HEAD.encode()).hexdigest(), "alphabet": "".join(sorted(S.ALPHABET)),
            "rounds": a.rounds, "leg_seconds": a.b, "budget_seconds": a.budget, "chunk": a.chunk, "tok_budget": a.tok_budget,
            "max_size": a.max_size, "sub_legs": a.sub_legs, "patience": a.patience, "workers": a.workers,
            "strategies": ["D10", "LRS"], "legs": getattr(a, "legs", "multi_c"), "seed_rule": "generate seed = (seed*1000 + round)*1000 + chunk index",
            "laws_sha256": hashlib.sha256(json.dumps(laws, sort_keys=True).encode()).hexdigest(), "code_sha256": code,
            "id_below": getattr(a, "id_below", 0), "started": K.now(), "n_laws": len(laws)}


def candidates(state: dict, texts: list, max_size: int) -> list:
    """distinct, new, small enough canonical equations among a law's raw proposals, in proposal order."""
    seen, cs = set(), []
    known = {eq_key(c) for c in state["cuts"]} | {eq_key(parse_law(state["law"]))}
    for tx in texts:
        e = CH.norm_eq(tx)
        if e is None:
            continue
        k = eq_key(e)
        if k in seen or k in known or size(e[0]) + size(e[1]) > max_size:
            continue
        seen.add(k)
        cs.append(e)
    return cs


def run(a, laws: dict, run_dir: Path):
    run_dir.mkdir(parents=True, exist_ok=True)
    pf = run_dir / "prov.json"
    prov = provenance(a, laws)
    if not pf.exists():
        write_atomic(pf, json.dumps(prov, indent=1))
    else:                                                                    # FIX 3
        old = json.loads(pf.read_text())
        diff = {k: [old[k], prov[k]] for k in FROZEN if k in old and old[k] != prov[k]}
        if diff:
            raise ValueError(f"{run_dir.name}: settings differ from the run's prov.json (old, new): {json.dumps(diff)}; "
                             "use another --name or the original settings")
        old.setdefault("resumes", []).append({"at": K.now(), "rounds": a.rounds, "budget_seconds": a.budget,
                                              "patience": a.patience, "workers": a.workers,
                                              "code_sha256": prov["code_sha256"]})
        old.pop("finished", None)
        write_atomic(pf, json.dumps(old, indent=1))
    sf = run_dir / "states.json"
    states = CH.load_states(sf) if sf.exists() else {i: CH.new_state(t) for i, t in laws.items()}
    done = rounds_done(states)                                               # FIX 1 (was: number of texts files)
    m = None
    for rnd in range(done, a.rounds):
        live = [i for i, s in states.items() if not s["solved"] and s["secs"] < a.budget and not s.get("stalled")]
        if not live:
            break
        t0 = time.time()
        stag = state_tag(states, live)
        tf = run_dir / f"texts_r{rnd}.json"
        tag, texts = f"r{rnd}", None
        if tf.exists():                                                      # FIX 1: an interrupted round
            try:
                old = json.loads(tf.read_text())
            except ValueError:
                old = None
            if old is not None and old.get("state_tag") == stag and set(old.get("texts", {})) == set(live):
                texts, tag = old["texts"], old.get("legs_tag", tag)
                K.log(f"{a.name} round {rnd}: proposals of the interrupted round reused ({tf.name})")
            else:
                n = len(list(run_dir.glob(f"orphan_texts_r{rnd}_*.json")))
                os.replace(tf, run_dir / f"orphan_texts_r{rnd}_{n}.json")
                tag = f"r{rnd}v{n + 1}"                                      # never resume the leg files of other texts
                K.log(f"{a.name} round {rnd}: stored proposals do not belong to the stored state; set aside, sampling again")
        if texts is None:
            prompts, seeds = {}, []
            if a.symbolic == "rand":
                texts = {i: rand_equations(random.Random(f"{a.seed}|{rnd}|{i}"), a.k) for i in live}   # FIX 6
            elif a.symbolic:                    # enum, retrieval, cutlib, none: the matched controls of p8.controls8
                from p8 import controls8        # (hook P7 of research/PHASE8_DESIGN.md; cursors live in the states)
                texts = controls8.control_texts(a.symbolic, states, live, a.k)
            else:
                if not K.on_ac():
                    K.log("on battery: stop (resumable)")
                    return 2
                from src import qwen5
                if m is None:
                    K.high_priority()
                    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
                # shown as 'Derived:' lines: the proved cuts, or (engine hints9f) the hint-matched equations that
                # Prover9 derived so far; S.prompt keeps the last three
                prompts = {i: S.prompt(states[i]["law"], [show_law(c) for c in states[i]["cuts"]] + states[i].get("known", []))
                           for i in live}
                texts = {}
                for ci, s0 in enumerate(range(0, len(live), a.chunk)):
                    part = live[s0:s0 + a.chunk]
                    seeds.append(gen_seed(a.seed, rnd, ci))                  # FIX 5
                    outs = qwen5.generate(m, [prompts[i] for i in part], a.k, T=a.T, top_p=TOP_P, max_new=a.max_new,
                                          seed=seeds[-1], alphabet=S.ALPHABET, budget=a.tok_budget)
                    for i, o in zip(part, outs):
                        texts[i] = [x.strip().split("\n")[0] for x in o]
            # provenance before any prover call (INVARIANTS A5): prompts, seeds and raw proposals (FIX 2, 4)
            write_atomic(tf, json.dumps({"round": rnd, "written": K.now(), "gen_secs": round(time.time() - t0, 1),
                                         "state_tag": stag, "legs_tag": tag, "live": live, "seeds": seeds,
                                         "chunk": a.chunk, "prompts": prompts, "texts": texts}))
        if getattr(a, "sample_only", False):     # GPU pass only: the proposals are on disk; a later start runs the legs
            K.log(f"{a.name} round {rnd}: proposals written ({tf.name}); --sample-only, no legs")
            return 0
        cands = {i: candidates(states[i], texts[i], a.max_size) for i in live}
        before = {i: len(states[i]["cuts"]) for i in live}
        legs_fn = {"multi_c": legs_multi_c, "single_c": legs_single_c, "single_t": legs_single_t, "hints9": legs_hints9,
                   "hints9f": legs_hints9f, "chain": CH.legs}[getattr(a, "legs", "multi_c")]
        legs_fn(states, cands, a.b, run_dir / "legs", tag, a.workers, max_rounds=a.sub_legs, budget=a.budget)
        for i in live:
            s = states[i]
            s.setdefault("history", []).append({"round": rnd, "proposed": len(texts[i]), "distinct_valid": len(cands[i]),
                                                "new_cuts": len(s["cuts"]) - before[i]})
            if not s["solved"] and len(s["cuts"]) == before[i]:
                s["idle"] = s.get("idle", 0) + 1
                if s["idle"] >= a.patience:
                    s["stalled"] = True
            else:
                s["idle"] = 0
        tmp = sf.with_name(sf.name + ".tmp")                                 # FIX 2
        CH.dump_states(states, tmp)
        os.replace(tmp, sf)
        K.log(f"{a.name} round {rnd}: live {len(live)}, solved so far {sum(s['solved'] for s in states.values())}, "
              f"laws with a new cut {sum(1 for i in live if len(states[i]['cuts']) > before[i])}, "
              f"proved by Prover9 {sum(1 for s in states.values() if s.get('p9_proof'))}, "
              f"by Twee {sum(1 for s in states.values() if s.get('tw_proof'))}, round {time.time() - t0:.0f}s")
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return 2
    prov = json.loads(pf.read_text())
    gen, gen_orphan = 0.0, 0.0                                               # FIX 9: from the files, so resumes count
    for f in list(run_dir.glob("texts_r*.json")) + list(run_dir.glob("orphan_texts_r*.json")):   # FIX 12
        try:
            g = float(json.loads(f.read_text()).get("gen_secs", 0.0))
        except ValueError:
            continue
        if f.name.startswith("orphan_"):
            gen_orphan += g
        else:
            gen += g
    prov.update(finished=K.now(), solved=sum(s["solved"] for s in states.values()), gen_secs_total=round(gen, 1),
                gen_secs_orphaned=round(gen_orphan, 1),
                prover_secs_total=round(sum(s["secs"] for s in states.values()), 1), rounds_done=rounds_done(states))
    write_atomic(pf, json.dumps(prov, indent=1))
    return 0


def lean_verdict(returncode: int, output: str):
    """FIX 8: (accepted, axiom list or None).  Accepted only if Lean exits 0, prints no error and no sorry, and
    '#print axioms' answered explicitly with nothing but the three standard axioms."""
    axioms = None
    if "does not depend on any axioms" in output:
        axioms = []
    mt = re.search(r"depends on axioms:\s*\[(.*?)\]", output, re.S)
    if mt:
        axioms = [x.strip() for x in mt.group(1).split(",") if x.strip()]
    bad = returncode != 0 or "error" in output or "sorry" in output
    return (not bad) and axioms is not None and all(x in STD_AXIOMS for x in axioms), axioms


def certify(run_dir: Path, limit=None) -> dict:
    """Lean certificate for every solved law of a run: generated, compiled by core Lean 4.35, axioms recorded."""
    states = CH.load_states(run_dir / "states.json")
    cd = run_dir / "lean"
    cd.mkdir(exist_ok=True)
    out = {}
    for i, s in states.items():
        if not s["solved"]:
            continue
        rec = {"law": s["law"], "cuts": len(s["cuts"]), "checked": K.now()}
        try:
            law = parse_law(s["law"])
            src = LC.full_file(law, s["proofs"])
            f = cd / f"{i}.lean"
            f.write_text(src, encoding="utf-8")
            words = [w for w in FORBIDDEN if re.search(rf"\b{w}\b", src)]
            p = subprocess.run(LEAN + [str(f)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                               timeout=600)
            o = (p.stdout or "") + (p.stderr or "")
            ok, axioms = lean_verdict(p.returncode, o)
            rec.update(lean_ok=ok and not words, axioms=axioms, sha256=K.sha_file(f), returncode=p.returncode,
                       file=str(f.relative_to(K.LAB)) if K.LAB in f.parents else str(f))
            if words:
                rec["forbidden_words"] = words
            if not rec["lean_ok"]:
                rec["lean_output"] = o[:1200]
        except Exception as e:                                               # FIX 8: was (CertError, TimeoutExpired)
            rec.update(lean_ok=False, error=f"{type(e).__name__}: {e}"[:600])
        out[i] = rec
        if limit and len(out) >= limit:
            break
    write_atomic(run_dir / "lean_report.json", json.dumps(out, indent=1))
    return out


def root_dir(a) -> Path:
    """FIX 10: the directory of the run directories (default runs8/arms)."""
    r = getattr(a, "root", None)
    return Path(r) if r else ARMS


def select_laws(laws: dict, id_below: int = 0, limit: int = 0) -> dict:
    """FIX 11: ids are 'L' + digits; id_below > 0 keeps the ids whose number is below it; then the first `limit`."""
    if id_below:
        laws = {i: t for i, t in laws.items() if int(i[1:]) < id_below}
    if limit:
        laws = dict(list(laws.items())[:limit])
    return laws


def cmd_run(a):
    laws = select_laws(load_set(a.set), getattr(a, "id_below", 0), a.limit)
    return run(a, laws, root_dir(a) / f"{a.name}_{a.set}_s{a.seed}")


def cmd_cert(a):
    rep = certify(root_dir(a) / a.run)
    print(json.dumps({"solved": len(rep), "lean_ok": sum(r["lean_ok"] for r in rep.values())}))


def cmd_table(a):
    print(f"{'run':34s} {'laws':>5s} {'solved':>6s} {'with cut':>8s} {'prover s/law':>12s} {'Lean ok':>8s}")
    for d in sorted(root_dir(a).glob("*")):
        if not (d / "states.json").exists():
            continue
        st = CH.load_states(d / "states.json")
        lr = json.loads((d / "lean_report.json").read_text()) if (d / "lean_report.json").exists() else {}
        n = len(st)
        print(f"{d.name:34s} {n:5d} {sum(s['solved'] for s in st.values()):6d} {sum(1 for s in st.values() if s['cuts']):8d} "
              f"{sum(s['secs'] for s in st.values()) / max(n, 1):12.1f} {sum(r['lean_ok'] for r in lr.values()) if lr else '-':>8}")


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "cert", "table"])
    ap.add_argument("--set", default="dev")
    ap.add_argument("--name", default="L1")
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--symbolic", default=None, choices=[None, "rand", "enum", "retrieval", "cutlib", "none"])
    ap.add_argument("--run", default=None)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--sub-legs", dest="sub_legs", type=int, default=6)
    ap.add_argument("--patience", type=int, default=2)
    ap.add_argument("--b", type=float, default=2)
    ap.add_argument("--budget", type=float, default=120)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=40000)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--id-below", dest="id_below", type=int, default=0)                  # FIX 11
    ap.add_argument("--sample-only", dest="sample_only", action="store_true",
                    help="write the proposals of the next round and stop (GPU pass); a later start runs the legs")
    ap.add_argument("--legs", default="multi_c", choices=["multi_c", "single_c", "single_t", "hints9", "hints9f", "chain"],
                    help="multi_c: p8.chain2.legs2 mode multi_c (default); single_c: every candidate alone first, then "
                         "multi_c on the rest; chain: the original p8.chain.legs")
    ap.add_argument("--root", default=None, help="directory of the run directories (default runs8/arms)")   # FIX 10
    a = ap.parse_args(argv)
    K.low_priority()
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    import sys
    sys.exit(main() or 0)
