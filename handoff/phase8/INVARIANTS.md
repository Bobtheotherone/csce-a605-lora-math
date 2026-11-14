# Invariants: what holds whatever you build

Packed 2026-11-13 16:01:09 (system clock) by the previous agent, at the user's request.

- **Part A: the rules.** There are few on purpose, and each says why it exists. Everything not listed here is your
  decision.
- **Part B: verified facts.** These come from machine-checked proofs, stored measurements and dated public records.
  They are not rules. They are things you should not have to rediscover, and any plan has to be consistent with them.

Labels in Part B:
- **[K]** checked by the Lean kernel.
- **[M]** measured; the stored file is named (paths are inside this package).
- **[R]** public-record status on the stated date.
- **[J]** judgement.

`lab/tools/check_invariants.py` checks mechanically the parts that can be checked from files: the frozen list, the
training-data firewall, the answer-file quarantine, adapter provenance and the Lean hashes. Its output when the
package was built is in `INVARIANT_CHECKS.txt`.

---

## Part A. Rules

### A1. The LoRA makes the discovery, not you

The user's words (2026-11-09): "Be careful not to solve it yourself, we need to be able to demonstrate that the LoRA
implementation we are pushing for is the thing that was able to make the discovery and not you."

- Write no construction, program, hint, seed, table or in-context example for any target instance.
- Do not study target instances to tailor a DSL, prompt, decoding rule or solver. Build general machinery, and fix it
  before it touches targets.
- If you recognise a known construction for a target from memory, do not use it, and log that you recognised it.
- Credit human-written machinery (DSL, solver, prompt) explicitly next to any result, as FunSearch credited its
  program skeleton.

*Why:* otherwise a result says something about you, not about LoRA.

### A2. Proposers propose; exact checkers accept (David's I1, I2, I5)

- Nothing counts until an exact machine checker accepts it.
- **"Verified"** requires a Lean 4 kernel certificate that you recompile yourself and record with its sha256 and
  axioms:
  - no `sorry`, `admit` or `native_decide`;
  - standard axioms only: `propext`, `Classical.choice`, `Quot.sound`.

  For finite objects too large for Lean, use two independent checkers written in different code.
- Until then, an acceptance is labelled **"checker-accepted"**.
- Bounded checks (finite model sizes, SMT domain bounds, random tests) are recorded as bounded, never as entailment.

*Why:* the lab's own clause checker once certified bogus programs because of a normalisation bug (phase 6, fixed).
Six of its later certifications were confirmed by independent Lean proofs.

### A3. Train only on certified artifacts (David's I7)

- Training targets are objects that an exact checker certified.
- This includes the system's own outputs once they are certified. Learning from its own verified successes is allowed,
  and it is the core of David's design (D12.1). Expert iteration, test-time training and RL with a verifier reward all
  fall under this.
- Never train on uncertified model output.
- Never train on solutions of target instances taken from outside sources.

### A4. Never read files that contain answers

- **Trace-Tree** (github.com/YanbiaoLab/trace-tree-magmas). It is quarantined on this machine in
  `lab/external/_quarantine_trace_tree`.
  - Never list, open, search or train on it.
  - The only access is `lab/tools/tt_check.py`. For a law the system has already hit, it reports whether that law is
    settled in Trace-Tree's results: settled, listed, not found, or undetermined.
  - This is the user's rule of 2026-11-12. It is not in this package.
- **ALPS** (github.com/EricX22/ALPS).
  - Read only law texts and class ids, through `lab/tools/alps_extract.py`.
  - Never read the fields `model_witness`, `witness`, `cert`, `cert_id`, `baseline_resolution` or `gold`.
  - Never read the folders `certs/`, `llm_runs/` or `baseline/`; they contain or reveal answers.
- **YanbiaoLab/Order5-Austin-Law-Proofs**: status only, never constructions.
- **The lab's sealed data sets** are for the human only (`make_sealed*` refuses without `--i-am-the-human`). Gated
  pools are read only through their gate scripts.
- Any other source that turns out to contain answers for your targets is treated the same way.

### A5. Provenance before checking

- Before any checker sees a proposal, write the following to disk:
  - the prompt, or its hash and the frozen prompt file;
  - the model and the adapter sha256;
  - the seed and the sampling settings;
  - the raw proposals.
- Times come from the system clock or a git commit, never typed. The previous agent typed times ahead of the clock
  four times.

*Why:* attribution is done afterwards, from these files. Without them a hit cannot be credited.

### A6. The serendipity channel

- Check every certified structure automatically against the whole frozen list of open entries, not only the entry it
  was proposed for.
- Freeze that list before searching it: entry texts, status, date and hash.
- The paper's definition of a serendipitous discovery (D6.9, level L3): certified, nontrivial, useful (it strictly
  improves a public record), and not specified in advance.

### A7. Claims

These rules decide how a result is labelled. They are not gates on exploring.

- **Open.** An entry counts as open only if it is open in every public record checked on the day of the claim:
  - the official record (table, blueprint or survey);
  - arXiv full text, last 12 months;
  - GitHub, including unrefereed repositories;
  - the community forum (for example Lean Zulip);
  - a general web search.

  Phase 6 learned this the hard way: its six "open" laws had been claimed in an unrefereed repository two months
  earlier.
- **Before reporting a hit** (the user's rules of 2026-11-12):
  - run the Trace-Tree check (A4);
  - for laws in the ALPS format, run the ALPS automated judge as an independent acceptor;
  - label the hit "lab checker + ALPS judge accepted" or "lab checker accepted; ALPS judge did not certify".
- **LoRA-made.** Credit goes to the LoRA arm only if all three hold:
  1. it produced the result;
  2. no matched control at the same budget produces an equal or better result, counting the LoRA's training cost.
     The controls are at least the untrained base model, the best symbolic or enumerative search, and retrieval of
     the training programs;
  3. symbolic or classical search at 10 times the budget does not produce it.

  Otherwise the credit is "shared" or goes to the control, reported with equal prominence. Run the controls once a
  candidate exists, and fix their specification before they run.
- **Breakthrough.** The charter's "meaningful LoRA breakthrough" requires both:
  - **Q1:** a measured LoRA advantage on held-out instances with known answers, against every matched control and
    the 10-times classical arm, by a margin stated in advance;
  - **Q2:** at least one LoRA-made discovery on a genuinely open question.

  Bars are not lowered after the fact. David's I8 applies: every reported advantage is a lower confidence bound from
  a frozen collection on untouched data.
- **Wording.**
  - Nothing is called "new to mathematics" before that day's record check; the default label is "new to this
    system".
  - Negative results and control discoveries get equal prominence.
  - Every reported number is computed by a script from a stored file, never taken from memory or from the tail of a
    log. A false statement once reached the user from a log tail.

### A8. The machine and the user

- **Hardware.** A laptop with an RTX 5090 Laptop GPU (24 GB, 175 W on AC).
- **Power.**
  - GPU work, model loading and any CPU job longer than about 30 s run only on AC power.
  - Before GPU work, `python -m tools.gpu_preflight` (from `lab/`) must pass. Exit 1 means the GPU is capped: ask
    the user, and never change a setting yourself.
  - Run `lab/tools/power_watchdog.ps1` next to long jobs; it stops your jobs if the laptop goes on battery. A
    training run once kept going on battery because a guard only ran between steps.
- **Sharing.** The machine is shared with another LLM. When the user says they need the GPU or the CPU, stop your jobs
  at once, and start nothing until they say so.
- **Long jobs** run in the background and must resume from checkpoints. A reboot once erased two hours of an
  uncheckpointed run.
- **Processes and settings.** Never kill or touch processes you did not start (for example `D:\envs\audiogen`).
  Never change system, security, GPU or power settings.
- **Downloads and installs** need the user's explicit OK, stated with name, source and size. Public submissions to
  tables, repositories or forums are the user's decision.
- **Protected files.** Never delete or overwrite `mathematical_discovery_final.pdf` or `latex/`.
- **Git in `lab/`.** Commit with `-c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com"`. Never
  force-push.
- **Privacy.** The user's email address is private; never send it to an outside service.

### A9. David's design invariants, verbatim

From `framework/lora_discovery_specification.md` §0.

| # | Invariant | Mathematical basis |
|---|-----------|--------------------|
| I1 | The language model and its adapters **propose**; only the kernel `K` (Lean 4) or the finite model checker `MC` **accept**. | `T12.2`, `T8.6`, `T14.2` |
| I2 | A ledger entry becomes `VERIFIED` only through an operation that supplies a kernel-accepted certificate. Budget expiry, beliefs, scores, four-valued evidence labels never promote. | `T5.5`, `R5.9` |
| I3 | Conditional proofs are promoted only along a **well-founded** (acyclic) discharge graph. | `T5.6` (and its cyclic counterexample) |
| I4 | Source failures (countermodels/obstructions) and target theorems are stored in **separate typed theories**; a target proof never imports a source assumption. | `D3.1`, `P3.2` |
| I5 | Bounded checks (finite models of size ≤ n, SMT within a domain bound) are recorded as `⊨_n` facts, never as entailment. | `T2.5` |
| I6 | One budget, one cost ledger: every unit of exploration, translation, routing, matching, checking and amortized learning is charged once; nothing is subtracted from `B` again. | `D9.1`, §1 resource model |
| I7 | Training data for adapters consist **only** of certified artifacts (kernel-accepted steps, checked countermodels, checked repairs). Uncertified model outputs are never training targets. | `D12.1`, `P12.9` |
| I8 | Every reported advantage is an LCB from a frozen, pre-registered collection evaluated on untouched data. | `T10.1`, `C10.2`, `P10.6` |

I6 and I8 apply when you claim an advantage, not while you explore.

---

## Part B. Verified facts

### B1. Machine-checked mathematics you can build on

**Results of the paper.** The status is taken from `framework/theorem_verification.json`: K = Lean-checked part,
P = proved on paper, H = hypothesis, E = exact computation, C = conjecture.

| result | what it says | status |
|---|---|---|
| T12.3 | Probability mass on valid candidates bounds search effort. Sampling needs 1/q(V) draws on average. Decreasing-probability enumeration finds a valid candidate by rank ⌊1/max_V q⌋. E ln rank ≤ E cross-entropy. So training on certified answers lowers verifier effort. | K+P |
| T9.3 | Break-even: amortised training pays off once N > D/(μ₀ − μ) problems. | K+P+H |
| T11.7 | An adapter whose A annihilates the old activations leaves the old outputs exactly unchanged; it has no plasticity if those activations have full rank. | K+P+H |
| T11.9 | A top-1 margin above twice the logit change keeps the greedy choice. | K+P |
| T12.4 | On counterfactual pairs, PairAcc ≤ ½ + ½·Sens. | K+P |
| T13.2 | Projected updates change the retained losses only at second order. | K+P |
| P13.5 | A lower mean cross-entropy on old tasks does not mean their verified success is kept. | K+E+P |
| C14.1–C14.4 | Obstruction-guided discovery, transfer, consolidation, retention under consolidation. | conjectures |

**Results of the lab.** The paths are under `proofs/`. Each file was compiled with `lake env lean` from
`C:\Users\dimen\mdtools\lean\MDProofs` and uses only the standard axioms.

| file | what it proves | sha256 prefix |
|---|---|---|
| `phase7/RetentionDuality.lean` | Oscillation certificate: if all logit shifts at a prompt lie in an interval of width ε, every event keeps its probability within a factor e^{±ε}. Also the odds–effort law, and weak duality with rank-one attainment of the retention–plasticity gauge. | B1B2C63BDC4C2423 |
| `phase7/CertifiedSet.lean` | Lemmas for protecting only the certified set: tilted mass, cross-indicator, odds bound. | BEA44BA8D4B70222 |
| `phase7/FreeRetention.lean` | Weak duality of the certified-set frontier; the budgeted bound; the population (Mahalanobis) law. | 7229C91083BBB224 |
| `phase7/CertifiedProjection.lean` | One-sided form of T13.2. If the certified odds fall by at most e^{−ε}, one-draw success falls by at most tanh(ε/4). | D571A69212395465 |
| `EffortSharp.lean` | Sharpened T12.3: rank ≤ 1 + (1 − q(V))/max_V q. | 62903507AD15E5C0 |
| `phase6/<law>/*.lean` | Complete proofs that six clause models satisfy order-five laws (E5833, E36514, E11205, E11280, E21714, E5837 and duals). These are the template for certifying a clause-model hit. | see `MANIFEST.sha256` |

**Derived, not machine-checked [D].** If certified log-odds fall by at most ε, success with any budget B falls by less
than (e^ε − 1)/e. It is checked numerically in `data/v7/r4_bounds.json`.

### B2. The equational-magma domain (phases 5–7)

- **[R, 2026-11-09, status only] Order-five laws** (`lab/protected/phase6/record6.py`).
  - The ETP blueprint lists 130 order-five laws as open.
  - The unrefereed repository YanbiaoLab/Order5-Austin-Law-Proofs (September 2026) claims nontrivial infinite
    models for 122 of them, impossibility for 4, and 4 more awaiting certificates; 10 are open on the finite side.
  - Open on the infinite side in every record found: E9663/E36487 (Table 20.2) and E23357/E23653 (Table 20.3).
  - Open on the finite side: E13102/E33273, E20911/E25087, E23337/E23354, E23357/E23653.
- **[R] Trace-Tree v3** classified 32 order-five laws (28 new, 4 already known to ALPS) and left 68 of its candidates
  unresolved.
- **[R] ALPS** (commit e831af76, 2026-08-16).
  - 10,474 laws screened; 262 proven Austin, in 195 classes.
  - 4,141 laws certified to have no nontrivial finite model.
  - 4,027 of these form the hard tier: ALPS's prover portfolio did not resolve them.
- **[M] What a clause model settles.** A clause model accepted by the lab's checker is a nontrivial infinite model (a
  free magma with exceptional products). For a law with no nontrivial finite model, which is every ALPS hard-tier law,
  such a model settles the law as Austin.
- **[M] The clause checker** is `lab/protected/phase6/clause6.py`, function `check_law`, with branch limit 20,000. A
  lower limit can only miss a certificate; it never accepts a wrong one.
- **[M] Symbolic mask enumeration** (Trace-Tree's published method, re-implemented by the lab) is strong here.
  - It settles 11 of the 16 calibration classes, each within 2–6 checker calls. Ten times the budget plus greedy
    patching adds none (`data/ladder/stage0_ladder_symbolic_only.json`).
  - On the ALPS proven-Austin ladder laws it certified 231 of 255 laws at 128 calls per law
    (`data/ladder/sym_x1_alps.log`; one law was still running when it was stopped).
  - The cost varies: one eight-operation law took 539 s.
  - Five calibration classes resist the clause channel: E11081/E35036, E38303/E7701, E41253/E5012, E19966/E26105,
    E22619/E22634.
- **[M] Completion of the law alone** (phase 5) settles all 10 known Austin laws of the ETP's Table 20.1 and the pairs
  ALPS already knew, but none of the 28 laws that are new to Trace-Tree.
- **[M] ALPS's automated judge** (`judge/llm_construct.py`, run with Vampire 5.1.0 for Linux under WSL2) accepts a set
  of equations E when two conditions hold:
  - Vampire proves the law from E;
  - Vampire saturates E together with "two elements differ".

  A clause model is not such a set. E = [the law itself] is the bare saturation, which ALPS reports diverges on its
  hard tier. The Windows build of Vampire 5.1.0 lacks two Cygwin DLLs and does not start.
- **[M] Already settled by the lab's symbolic generator:** 10 ALPS hard-tier laws (9 duality classes). These are in the
  LoRA's training rows and are symbolic results.
- **[M] Public before Qwen3-8B** (`data/ladder/stage0_unit_flags.json`; Qwen3-8B's repository was created
  2025-04-27; the revision in use dates from 2025-07-26).
  - All 32 calibration laws were already listed in the ETP's order-five chapter as open candidates. Their answers
    were not public; Trace-Tree's results are from 2026.
  - 7 of the 128 ALPS ladder units are substitution instances of a public pre-release Austin law.

### B3. What LoRA did in this lab

- **[M] The only clear success: phases 1–2** (`history/SESSION_REPORT.md`).
  - On benchmark repair tasks, learned proposers trained on certified labels cut verifier effort massively: mean
    log-rank of the first certified repair 0.033, against 1.19–1.29 without learning, on fresh and replicated data.
  - The LoRA transfer recipe D1 held on held-out families.
  - The mechanism was the paper's T12.3: learning, across many related instances, which candidates to try first.
- **[M] Phases 3–7: no LoRA arm beat a matched symbolic or enumerative control on anything open.**
  - Phase 5: every arm settled the same 2 of 16 calibration classes.
  - Phase 6: every LLM and LoRA arm scored 0. The six Lean-verified models came from symbolic arms and had already
    been claimed publicly.
  - Phase 7 ladder (provisional, from the checks cache): the clause LoRA certifies 16 of 32 calibration laws, none
    that the symbolic arm misses, and it misses 6 that the symbolic arm settles. It certifies 210 of 256 ALPS ladder
    laws.
- **[M] Fine-tuning on the symbolic generator's outputs collapses diversity.**
  - Distinct hints per law: 207 for base Qwen3-8B, 14.3 after LoRA (phase 6).
  - Distinct programs per order-five law in the phase-7 hunt: 4.2 out of 256 samples (`data/hunt/`).
  - The training sets were small: 141–402 rows. The phase-7 clause LoRA used 374 rows on 250 laws; its loss went from
    0.535 to 0.022 in 300 steps.
- **[M] Retention machinery did not help.** Sources: `history/phase7/PHASE7_R3_FREE_RETENTION.md` and
  `PHASE7_R4_CERTIFIED_PROJECTION.md`.
  - On Qwen3-0.6B, the paper's null-space adapter (T11.7) learns only through layer-0 token types that never occur in
    the protected prompts. It has 791 free input dimensions in layer 0 (1,024 minus 233 token types) and almost none
    elsewhere. Once a family's prompts are protected, it has nothing left to learn with.
  - The per-prompt certified methods of analysis V7 kept at most 0.0045 nats at a strict per-prompt floor: a null
    result.
  - At the readout layer alone, a certified-set penalty in whitened coordinates kept the full gain on dev (0.99
    nats, one seed).

### B4. Machine numbers (measured here)

- **Qwen3-8B clause LoRA** (r 32, all seven projections, 300 steps): 1,989 s, peak 17.6 GB. The adapter is
  `lab/artifacts/phase7/L2c-8B/lora.pt` (333 MB, sha256 249B388D…; not in this package).
- **Qwen3-8B masked sampling** (`lab/src/qwen5.py`): about 12.6 samples/s at 256 samples per prompt, and 5.7
  samples/s at 32 per prompt.
- **Clause checker:** about 4–20 programs/s on 5–6 CPU workers, depending on the branch limit and the law.
- **Lean:** a Mathlib-importing file compiles in 40–400 s, slower while the GPU is busy.

Tool versions, paths and shell quirks are in `HANDOFF.md` §6.
