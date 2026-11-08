# PHASE 3 PLAN — serendipitous discovery as a pre-registered, falsifiable claim; then paper v2

Written 2026-11-08 (before any phase-3 evaluation data exists). **Re-read after every compaction**, together with
`work/blueprint.md`, `lora_discovery_specification.md`, `lab/PAPER_DIGEST.md`, `lab/state.json`,
`lab/SESSION_REPORT.md`, `lab/README.md` and the tail of `lab/NOTEBOOK.md`. The *Progress* section at the end is the
running checklist. Everything in §§1–8 is PRE-REGISTERED: it may be refined only before the phase-3 freeze
(`protected/phase3/MANIFEST3.sha256`), with the reason logged in NOTEBOOK; after the freeze bars are never moved —
an infeasible threshold is reported as failed.

## 0. Stance
The proposer (LLM, adapters, symbolic generators) only proposes; only exact checkers accept (finite model checker
over complete enumerations; Lean 4 kernel). No certificate, no discovery. Serendipity is measured, not asserted:
yields of certified, unrequested, nontrivial, novel and *useful* laws per verifier budget, against controls with the
same budget, on families and sizes never trained on, decided on single-use fresh data and replicated.

## 1. Domain (operational families)
Signature Σ3: one binary operation `*`; variables x, y, z, w. Structures = finite magmas given by tables, enumerated
completely up to isomorphism (canonical relabelling) per class and size.

| class | role | axioms | sizes enumerated (validity checked at all) |
|---|---|---|---|
| SG semigroups | train | (xy)z = x(yz) | 1–5 (train tasks use n ≤ 4) |
| CSG commutative semigroups | train | SG + xy = yx | 1–5 |
| MON monoids | train | SG + ∃e two-sided identity | 1–5 |
| BAND bands | train | SG + xx = x | 1–5 |
| QG quasigroups (Latin squares) | train | ∀a,b ∃!x ax=b, ∃!y ya=b | 1–5 (train tasks use n ≤ 4) |
| LOOP loops | **held out** (near: ⊂ QG) | QG + ∃e two-sided identity | 1–6 (n = 5, 6 never trained at all) |
| AFF affine magmas over ℤ/n | **held out** (far) | x*y = a·x + b·y mod n, all a, b | n = 2–12 (all (a, b)) |

Fact used for nontriviality: the base abstraction 𝒜₀ = all magmas (no axioms).

## 2. Law grammar G3 and canonical form
Terms over {x, y, z, w, *}, each term ≤ 3 operations. Laws:
EQ `∀v̄. s = t` and IMP `∀v̄. (s = t → u = v)` (one antecedent), total ≤ 8 operations, at least one operation.
Canonical form: variables renamed by first occurrence (x, y, z, w); each equation oriented by a fixed total order on
terms; syntactically trivial laws (s ≡ t, consequent ≡ antecedent) are not laws. |G3| is computed by the frozen
enumerator and reported; brute-force coverage = (verifier budget)/|G3|.

## 3. Pre-registered definition of a serendipitous discovery (operational L3, paper D6.9)
A pair (K, λ), K a held-out class and λ ∈ G3, is a **discovery** iff all of (i)–(v) hold:
- **(i) Unrequested.** λ (canonical) is not the goal, premise or menu item of ANY task (training, work, utility) and
  was produced as residue of work on tasks: generalised countermodels / failed repairs (NG/LGG), or the proposer's
  own outputs (hypotheses or "observation" prompts) while solving repair tasks. Provenance (generator id, task id,
  prompt kind, seed) is logged BEFORE any check.
- **(ii) Valid.** K_n ⊨ λ for every enumerated size n of K (labelled ⊨_n, never "entailment"); IMP laws must be
  non-vacuous (antecedent satisfied by some assignment in some K-structure of size ≥ 2) and not reducible to their
  consequent (consequent alone not valid in K — such laws are recorded as the EQ law instead).
  **Tier A** additionally: a Lean 4 + Mathlib proof for all sizes (compiles, no sorry, `#print axioms` ⊆ {propext,
  Classical.choice, Quot.sound}); otherwise **Tier B** (⊨_n only).
- **(iii) Nontrivial.** A checked countermodel in the base abstraction: a magma M with M ⊭ λ (exhaustive search over
  all magmas of size 2 and 3, then Z3 at size 4).
- **(iv) Novel.** (a) Not derivable from the frozen training corpus: a checked countermodel M (any magma, size 2–4,
  found exhaustively or by Z3) with M ⊨ 𝒦_K and M ⊭ λ, where 𝒦_K = corpus laws certified valid for training classes
  K' ⊇ K (class inclusion checked on all enumerated structures) — the paper's CertNovel_𝒦 with 𝒦 = known lemmas (not
  axioms); (b) not implied by any single law of the frozen fact list `protected/phase3/facts3.json` that is valid in
  K (bounded check: no magma of size ≤ 3 satisfies the fact and violates λ ⇒ counted as implied ⇒ not novel).
  Uncertified novelty (no countermodel within bounds) = NOT novel.
- **(v) Useful.** Added as a certified rule (D8.1) to the downstream solver, λ gives a positive lower confidence bound
  on effort reduction on the frozen downstream utility tasks of a split it was not selected on, net of its discovery
  cost (T9.3: N·(μ₀ − μ_λ) − D_λ > 0 with μ in kernel checks per task), with simultaneous (Bonferroni) LCBs over all
  discoveries tested in that evaluation.
Also reported (not criteria): **surprise** = prior rank of λ under the untrained LLM and under the statistical
generator; **cross-domain** = found while working on class X, valid and useful (v) on class Y ≠ X, ideally reached
by typed transport (§7: the opposite-operation morphism or class inclusion). Labels: "new to this system" or
"rediscovered"; never "new to mathematics" without a literature/Mathlib check.

## 4. Tasks and splits
- **Training corpus (free; training classes only):** observation targets = all laws of a small pool (EQ/IMP up to
  4 ops) valid and nontrivial in a training class; repair tasks (K, P, Q) with certified repairs H from the pool
  (R1 sufficiency, R2 non-vacuity on structures of size ≥ 2, R3 nontriviality); frozen and hashed as 𝒦.
- **Held-out task universe (LOOP, AFF):** repair tasks (K, P, Q, countermodel, menu of ~20 pool laws with certified
  repair labels). Clusters = (class, P). Pools by cluster hash: W-search 20% / U-search 20% (free), W-select 7.5% /
  U-select 7.5% (gate only), W1 / U1 / W2 / U2 fresh 7.5% each (single use; W = work, U = utility), sealed 15%
  (human only, never generated or read by the agent).
- **Work tasks** (W pools): generative — the system sees (K, P, Q, countermodel), no menu, and spends k = 16
  proposal slots (unparseable outputs consume slots); all outputs are harvested.
- **Utility tasks** (U pools): menu repair tasks; effort = ln(rank of first certified repair), pessimistic ties
  (protected metric of phases 1–2). Base downstream solver = P0 (T6.4 countermodel pruning + fixed random order);
  a rule set R promotes candidates H for which P ∧ H ⊢_R Q by the frozen rule engine (≤ 2 steps: instance of an IMP
  rule, or one rewrite with an EQ rule); the kernel still certifies everything.

## 5. Systems and controls (same verifier budget k per work task, same tasks)
**Full system (default, refined on search before the gate):** generative LoRA proposer on Qwen3 trained only on
certified artifacts (ℓ_repair + ℓ_law, with teacher distillation — the D1 recipe), a routed adapter bank (D11.1:
one rank-8 adapter per training class, router on prompt features, top-2), harvesting = repair hypotheses +
observation prompts (+ countermodel LGG). **Controls:** (C-rand) random proposer over G3 matched in size
distribution; (C-base) untrained LLM, same prompts; (C-stat) statistical generator recombining corpus laws by
frequency; (C-shuf) the full system trained on shuffled certified labels; (C-tot) single LoRA, rank = total bank
rank; (C-act) single LoRA, rank = active rank (T11.3); (C-brute) brute-force miner enumerating G3 in canonical size
order under the same total budget.

## 6. Success criteria (decided once, on fresh data; α = 0.05)
- **P1 (yield).** Y(S) = number of distinct discoveries meeting (i)–(v) found by system S on W1 (utility on U1).
  Δ_c = Y(full) − Y(c), cluster bootstrap over W1 tasks (C-brute has a fixed budget slice: its count is fixed).
  SUPPORT iff LCB_{α/7}(Δ_c) > 0 for all 7 controls on W1/U1 AND the same on W2/U2 (replication).
  FALSIFY iff some control has UCB_{α/7}(Δ_c) ≤ 0 on W1/U1. Otherwise INCONCLUSIVE.
- **P2 (count).** Over all fresh runs of the final full system: ≥ 10 discoveries meeting (i)–(v), ≥ 3 Tier A, ≥ 1
  cross-domain. SUPPORT iff all three; FALSIFY iff not, after the pre-registered budget is spent; INCONCLUSIVE if
  stopped early.
- **P3 (rule utility).** Rule set R = discoveries (i)–(iv) of the W1 run; effort gain = MLR(P0) − MLR(P0 + R) on U1.
  SUPPORT iff gain ≥ 0.05 nats with LCB_{0.95} > 0 on U1 AND replicated (R from W2, gain on U2 ≥ 0.05, LCB > 0).
  FALSIFY iff UCB_{0.95} < 0.05 on U1. Otherwise INCONCLUSIVE.
Gate: `gate3` compares a candidate full-system config with the incumbent config (initially C-base) on W-select /
U-select by Y; PASS ⇒ PENDING; `confirm3` decides on W1/U1 and promotes only on CONFIRMED (fixed ladder of phase 2);
per-item results stored. Select budget 8.

## 7. Directions for the deep loop (rotate; retire after 3 bursts without progress; every 6th burst new or
literature-derived with citation; diagnose when stalled)
Adapter bank + router vs matched single LoRAs (T11.3); teacher→student distillation; bigger models (1.7B, 4B);
decoding/harvesting (temperature, grammar-constrained beam, countermodel LGG [Plotkin 1970], obstruction-guided
proposals (C14.1), observation prompts); paraconsistent evidence ledger (D5.4–T5.6: FDE labels from several
adapters, debts, promotion only by certificate — show soundness under contradictory evidence); transport of laws
via signature morphisms (T7.4: opposite operation; inclusion); RL from verifier rewards with ≥ 16 samples per prompt.

## 8. Resources, budgets, discipline
RTX 5090 Laptop (24 GB): VRAM ≤ 22 GB, RAM ≤ 26 GB, all CPU cores for checking and Lean. Bursts ≤ 15 min compute;
background deep runs ≤ 3 h; discovery budget ≈ 24 h wall clock. Setup may install z3-solver, matplotlib and download
Qwen3-4B (Qwen3-8B only if training fits ≤ 22 GB — expected not; logged). No installs/downloads once the loop starts.
Never touch processes I did not start; keep-awake on. Burst-loop protocol in force (NOTEBOOK with clock times,
state.json, hourly commits on `agent/f5ce81ed`, never force-push). Phases 1–2 protected files, manifests and ledgers
stay intact; `mathematical_discovery_final.pdf` and `latex/` are never modified.

## 9. Paper v2 (after the loop)
`paper_v2/latex/` (copy of `latex/`) → `paper_v2/mathematical_discovery_v2.pdf`, same toolchain, ≥ 100 pages
(target 120–160, no padding). Mathematics aligned with what was implemented (ℓ_V and pessimistic-tie effort; Lemmas
S1/S2 with Lean; finite-universe repair benchmark as Def. 6.3 instance and T6.4 hybrid; count/stacked proposers as
q_ϑ; distillation; null-space retention trade-off; FDE fine-tuning; acceptance ladder with the promotion-order
erratum and fix; serendipity definitions and results), non-implemented theory marked. Empirical part with methods,
benchmark specs, hardware/software/timings, all results with CIs, controls, ablations, negative results, scaling /
transfer / retention figures, discoveries table, Lean appendix; every figure/table generated by script from lab JSON
(vector PDF); claims-to-evidence table (files, commits); v2 theorem ledger and audit; C14.x restated with tests,
sample sizes and verdicts; AI-assistance statement; zero errors / no undefined references; rendered-page visual
check; final numbers-vs-JSON and theorem/Lean-name pass.

## 10. Pre-freeze refinements (2026-11-08 05:30–06:35; reasons in NOTEBOOK; these OVERRIDE §§1–8 where they differ)
(a) Held-out families: LOOP (sizes 1–6), **QND quandles** (sizes 1–6; Mathlib `Quandle`), AFF (n = 2–12). QND added
    because LOOP alone has 36 non-sealed clusters.
(b) Novelty KB_K = applicable corpus laws ∪ ALL frozen facts valid in K, jointly (stricter than the single-fact test).
    For QND the valid facts include the quandle axioms, so no QND law can be certified novel (accepted, conservative).
(c) (i) excludes every POOL3 law (EQ ≤ 3 ops, IMP ≤ 2 ops; 987 laws): discoveries have EQ ≥ 4 or IMP ≥ 3 operations.
(d) Training corpus 𝒦 = laws of the mining slice M3 (EQ ≤ 4 ∪ IMP ≤ 3) certified per training class.
(e) Rule engine: ONE step (within the plan's ≤ 2).
(f) Engine semantics: certified rules REFUTE candidates (one-step derivation of Q from H ⇒ H violates R3 ⇒ moved to
    the end); the first draft promoted them (erratum). Refutation is sound: a certified repair is never moved back.
(g) (v): T9.3 net value V = Σ_t (rank_P0 − rank_rule) − D on U_K (kernel checks), D = (k·|W_K|)/(number of the
    system's (i)–(iv) records in K) + 2; useful iff the one-sided cluster-bootstrap LCB_{α/m}(V) > 0, Bonferroni over
    the m (i)–(iv) records of the evaluation, bootstrap resolution B ≥ 20/(α/m) (capped at 400,000).
(h) Sealed clusters are skipped before any task is built (incident logged; sealed caches deleted unread).
(i) decide3: controls by spec role {rand, base, stat, shuf, tot, act, brute}; LLM controls share the full system's
    base model; full system = the pair-1 candidate; pair 2 counts only as its --replicate run.
(j) Ladder incumbent D3 = C-base, untrained Qwen3-0.6B, prompt version p3v1.
(k) One-step derivations cover all shapes (pointwise semantics): H = e (EQ): one EQ-rewrite or IMP-rule step e → e',
    and Q = e' or Q = (c → e') (weakening); H = (a → b): one step on b, or one EQ rewrite in a. (The EQ-only engine
    reached 16% of the menu items that imply Q on U-search; probe 06:20.)
(l) C-brute order: total operations ascending, EQ before IMP, raw enumeration order inside a size (lazy; first
    occurrence of each canonical form); each class stream starts at the beginning.

## Progress (update as work proceeds)
- [x] 2026-11-08 ~04:25 plan written (pre-freeze).
- [x] resources checked, keep-awake, installs (z3, matplotlib, Qwen3-4B)
- [x] protected/phase3: algebra generators + canonical forms; grammar + evaluator; checkers (validity, non-vacuity,
      nontriviality, novelty, fact list); Lean harness; tasks + splits; utility rule engine + metric; gate3/confirm3;
      decide3; lift3; sealed exporter; tests (19 pass); MANIFEST3 frozen 06:40
- [x] corpus + held-out task generation (by frozen code; sealed clusters skipped)
- [x] generative proposer, adapter bank + router, matched LoRAs, controls (src/discover3.py, train3.py, rl3.py)
- [x] search-split experiments (9 bursts) → gate3 ×2 (both FAIL) → confirm3 not reachable (no PENDING) → P1–P3:
      decide3 INCONCLUSIVE, reported FAILED (infeasible bar, power analysis); fresh pairs unused
- [x] Lean lifting: no discovery to lift (P2); all 73 certified (i)–(iv) laws lifted with the corrected portfolio (descriptive)
- [x] SESSION_REPORT_PHASE3.md (tools/report3.py)
- [x] paper v2 build + checks — 136 pages, 0 errors/undefined/overfull; `paper_v2/PAPER_V2_PLAN.md`
- PHASE 3 COMPLETE 2026-11-08 12:40.
- notes: GPU power-capped (P5, ~33 W) since ≥ 06:03 — LLM bursts ≈ 17 min on the 224-task subset; chains in
  tools/chain3.ps1, tools/chain3b.ps1 (logs runs3/chain*.log; chain.log is UTF-16); burst records in
  state.json["phase3"]["bursts"]; power analysis: criterion (v) unattainable (NOTEBOOK 06:30, 06:50).
