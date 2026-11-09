# Session report — phase 6 (open order-5 laws as declared targets; the LoRA as the intended discoverer)

Status: **CLOSED, INCONCLUSIVE**, 2026-11-09 ~13:15, by the user's decision: "It's okay for Phase 6 to be inconclusive
because we should assume it would have had similar results without a major paradigm shift and we haven't shifted to a
genuinely open problem that isn't solved."  Numbers below are copied from `NOTEBOOK.md` (phase-6 block, 09:00-13:15),
`runs6/` and `protected/phase6/record6.py`.

**Bottom line.**
- **Verified models, all symbolic.** Six duality classes (12 of the 84 target laws) received nontrivial infinite
  models. Each was independently verified with a complete Lean 4 proof. Every one was found by the symbolic arms, not
  by the LoRA.
- **Not new.** A same-day record check found that all six were already claimed (Sep 2026) in an unrefereed public
  repository. That repository claims nearly all of the 84. They are independent re-derivations, not new mathematics.
- **No LoRA result.** Every LLM/LoRA arm that finished scored 0. The clause-channel LoRA arms never finished: a PC
  reboot at 12:55 killed them, and by the user's decision they were not re-run.

## 1. Request and permissions
- **Request (09:00):** "push harshly for solving at least one of the 84 open order 5 magma laws".
  - Combine our method with the strongest model we can reasonably use.
  - "Be careful not to solve it yourself ... the LoRA implementation ... was able to make the discovery and not you."
  - Add a research phase if failing.
- **Environment:** Smart App Control was turned off by the user, so z3, scipy, transformers, peft and Lean load again.
- **Downloads approved:** only Qwen3-8B. The Trace-Tree code and the ALPS corpus were not approved.
- **Plan:** `PHASE6_PLAN.md`, written at 09:05.
  - §2 firewall: the agent writes no construction, hint or example for an open law.
  - §3 attribution: credit to L2 only if L0 and the symbolic arms at matched budget, and the symbolic arms at 10× budget,
    all fail.

## 2. What was built
- **C2 hint channel** (phase-5 acceptor) aimed at the 42 class representatives. Arms: S0, S1, L0 and L2 at 4B and 8B.
  The 8B hint LoRA L2h-8B was trained on the same 141 certified rows as the 4B L2.
- **C3 integer-model channel:** dropped, because no Presburger map Z² → Z is injective.
- **C5 clause-model channel** (Trace-Tree family, our own checker):
  - Code: `protected/phase6/clause6.py` (436 lines, sha256 95ffd059…) and `clausedsl6.py` (sha256 d03d1750…).
  - Model: a least-fixed-point clause model on free binary trees. The checker uses symbolic case analysis with
    unification, functionality proved by premise inversion, back-links (induction on derivation-rank multisets), and
    joint re-checking of premise obligations.
- **Symbolic arms:**
  - S-mask: all single-clause masks of the law and of its dual.
  - S-gen: masks of up to 40 generalisations.
  - S-patch: greedy patching with up to 2 extra clauses.
- **LLM clause arms:** `src/clausearm6.py`, prompt p6clause-v1 with 3 in-context programs from Table-20.1 laws.
  Training data (non-open laws only, firewall asserted at training):
  - 402 single-clause rows (225/593 laws certified).
  - 49 multi-clause rows (28/469 laws).
- **Runtime:** `src/qwen5.py` work units, which fixed the CUDA out-of-memory on 1,024-sample prompts.

## 3. Results
| arm / step | result | file |
|---|---|---|
| Stage A hint channel, k 256, 42 classes: S0, S1, L0-4B, L2-4B, L0-8B, L2-8B | **0/42 each**. Distinct hints per law: L2-4B 21, L0-8B 207, L2-8B 14.3 (parse 0.997) | `runs6/stageA/*.json` |
| Deep completion of the 42 classes alone (10–30× limits) | 168/168 LIMIT | `runs6/deep6.json` |
| S-mask v1 on the 84 laws | E5833/E40070 (61 s) | `runs6/maskbase6.json` |
| Checker induction (back-links + joint premise obligations) | calibration 10/32 → **22/32** laws (11/14 classes); negative controls still rejected | NOTEBOOK 10:31 |
| S-mask v2 on the 84 laws | 10 laws = 5 classes: E5833, E36514, E11205, E11280, E21714 (+ duals), 49 s | `runs6/maskbase6_v2.json` |
| S-gen + S-patch on the remaining 72 laws | S-patch: **E5837/E40221** (2 clauses); S-gen 0; 67 s | `runs6/symbase6.json` |
| L2h-8B training | 300 steps, 2,051 s, loss 0.90 → 0.11, peak 17.0 GB | `runs6/logs/chain6b.log` |
| L0c-8B / L2c-8B clause arms | **never finished**: PC rebooted at 12:55:13 during L0c-8B (running since 11:01; no output). Not re-run (user) | `runs6/logs/chain6c.log` (empty) |

### Independent verification (one agent per class; own code; did not read the lab; complete core-Lean-4.35.0 proofs, no sorry or native_decide; every Lean file re-compiled by the lab agent, exit 0, axioms propext / Classical.choice / Quot.sound)
| class | arm | program | Lean file (sha256 prefix) | tests |
|---|---|---|---|---|
| E5833 / E40070 | S-mask | S(z,x,w) & S(w,y,u) ⇒ C(y,⟨x,⟨y,u⟩⟩,x) | E5833Trace.lean 8deb127f | 415,541,159 law tests, 0 failures |
| E36514 / E9603 | S-mask | S(y,x,w) & S(x,z,u) ⇒ C(⟨⟨w,y⟩,u⟩,y,x) | E36514.lean 1e9c7b46 | exhaustive + mixed sizes + adversarial, 0 |
| E11205 / E35100 | S-mask | S(x,y,w) & S(z,y,u) ⇒ C(y,⟨⟨y,w⟩,u⟩,x) | E11205_TraceTree.lean e2c6814d | exhaustive + adversarial + Lean case file, 0 |
| E11280 / E34778 | S-mask | S(z,y,w) & S(x,y,u) ⇒ C(y,⟨⟨y,w⟩,u⟩,x) | E11280.lean 77f81d4c | lfp / exhaustive / adversarial, 0 |
| E21714 / E24200 (Table 20.3) | S-mask | S(y,x,w) & S(x,z,u) ⇒ C(⟨y,w⟩,⟨x,u⟩,x) | E21714.lean 97173d40 | exhaustive + adversarial + mutation check, 0 |
| E5837 / E40221 | S-patch | main mask clause + 1 patch clause | E5837.lean 2532adea | 166,375,000 exhaustive + 271,432 adversarial, 0; control without clause 2 fails 3,749 |

Files are in `proofs/phase6/<law>/`.

### Record check (11:25–11:30)
The check used two web agents, public Markdown pages only, and reported **status only**; no construction was read.
- **The Order5 repository.** The unrefereed github.com/YanbiaoLab/Order5-Austin-Law-Proofs was archived 2026-09-09 to
  09-17. It claims, for the 130 order-5 laws:
  - 122 nontrivial infinite models;
  - 4 proved impossible;
  - 4 awaiting certificates;
  - 10 laws open on the finite side.
- **All six of our classes are among its claims.**
- **E21714/E24200 is claimed fully Austin** there, including a Lean proof of finite triviality.
- **The 10:05 check had missed this repository.** That check said "E5833 open in every source"; the statement is
  superseded.
- **Still open in every public record found:**
  - Infinite side: **E9663/E36487** and **E23357/E23653**.
  - Finite side, Table 20.3: E13102/E33273, E20911/E25087, E23337/E23354 and E23357/E23653. E17260/E28740 is open per
    Trace-Tree v3; its Order5 status was not checked.
- See `protected/phase6/record6.py` (`OPEN_EVERYWHERE_INFINITE`, `OPEN_EVERYWHERE_FINITE`).

## 4. Attribution
- **All six classes: symbolic** (S-mask / S-patch, Trace-Tree's published mask method re-implemented with our checker).
- **LoRA: 0.** No LLM arm certified any target class.

## 5. Lessons carried into phase 7
1. **Verify openness first.** Check the official record, arXiv, GitHub (including unrefereed repositories), forums and
   the web on the day. A blueprint table can be months stale.
2. **Don't train the LoRA to imitate the symbolic arms.** SFT on artifacts made by the same symbolic methods it competes
   with teaches nothing new. Tiny SFT sets (141–402 rows) collapse diversity: 207 distinct hints per law for base 8B vs
   14.3 for the 8B LoRA.
3. **Small spaces belong to enumeration.** Single-clause masks are swept in under a minute, so an LLM proposer cannot
   win there.
4. **Checker soundness is fragile.** One normalisation bug certified bogus full-mask programs before it was fixed.
   Independent code plus Lean is mandatory before any claim.
5. **Long chains need checkpoints and resume.** A reboot erased about two hours of the L0c-8B run.

## 6. Files
- Plans and records: `PHASE6_PLAN.md`, `NOTEBOOK.md` (09:00–13:15), `protected/phase6/` (clause6, clausedsl6,
  intmodel6, record6).
- Source: `src/{qwen5,clausearm6,search6}.py`.
- Tools: `tools/{mk6a,maskbase6,symbase6,deep6,clausedata6,clausedata6p,train6h,train6c,clauserun6}.py`,
  `tools/chain6{a,b,c}.ps1`.
- Runs: `runs6/` (stageA, maskbase6*, symbase6, deep6, sft, logs).
- Specs: `specs6/`.
- Adapter: `artifacts/phase6/L2h-8B/` (git-ignored).
- Proofs: `proofs/phase6/`.
