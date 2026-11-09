# Session report — phase 4 (one useful serendipitous discovery by the LoRA proposer)

Status: CLOSED for this session at 17:20 (numbers copied from the files named; every claim below is script-computed
from stored results). Bottom line: the LoRA proposer makes useful, unrequested LOOP discoveries on the free split, but
all of them are elementary rediscoveries, and the pre-registered fresh-data test was not reached (gate 0/2 PASS), so
D4 and Y4 are INCONCLUSIVE. No law is claimed new to mathematics.

## 1. Question and pre-registration
- Goal (user, 12:45): push hard for at least one useful, serendipitous discovery by the LLM/LoRA; vet legitimacy and
  novelty; report usefulness; strongest model and fastest inference; scale the experiment.
- Pre-registration: PHASE4_PLAN.md (12:50), frozen with the protected layer in protected/phase4/MANIFEST4.sha256 (13:14).
- Discovery = (i) unrequested, reserved half, not a task law; (ii) valid in the class (all enumerated sizes),
  non-vacuous, irreducible; (iii) nontrivial (magma countermodel); (iv) novel w.r.t. KB_K (countermodel satisfying KB);
  (v4) useful as a lemma: Clopper–Pearson LCB (alpha/m) of the fraction of FRESH class theorems it newly lets the frozen
  sound engine prove >= 0.02, and break-even horizon <= 10,000 theorems.

## 2. Set-up facts (free data)
- Target pools: runs in NOTEBOOK 12:49–13:10; LOOP 600/298/273/276, AFF 79/35/25/35 (T-search/T-select/T1/T2).
- KB sizes: LOOP 6 (cancellation), AFF 3 (mediality + 2), QND 11.
- Pilot (runs4/analysis/pilot4.json): LOOP 10/68 phase-3 laws useful on T-search; AFF 0/5.
- Controls on the free split (state.json phase4.bursts 1–3): C-stat4 Y = 6, C-rand4 Y = 0, C-brute4 Y = 8.
- Structural limit (computed before any gate query): LOOP discoveries come from LOOP work tasks; W-select/W1/W2 hold
  7.5 % of clusters each (≈ 3 LOOP clusters expected), so the cluster-bootstrap rule Pr[ΔY > 0] >= 0.90 needs
  discoveries in >= 3 distinct LOOP clusters of the pool (2 clusters cap Pr at ≈ 0.87 for ≈ 45 clusters).

## 3. Systems and bursts (free split)
Model: Qwen3-4B (strongest local model; Qwen3-8B would need a ~16 GB download, not requested). LoRA adapters trained on
the phase-3 SFT data of the TRAINING classes only (S-4B-r32: single, r 32, 400 steps, 952 s; B-4B: one r-16 adapter per
training class + router). Inference: fp16 weights with fp16 accumulation, shared-prefill sampler (3x HF generate; same
warpers Temperature 0.9 -> Top-p 0.95, verified on 1,024 samples, chi-square p >= 0.996). k = 64 slots per work task.
"-L" systems propose only on LOOP tasks (the pilot shows (v4) is attainable only in LOOP).

Bursts (state.json phase4.bursts; `python -m tools.table4`):

| # | system | work tasks | proposals | parse | Y_iv (LOOP) | Y | best discovery (explained/600, finder clusters) |
|---|---|---|---|---|---|---|---|
| 1 | C-stat4 | 304 | 19456 | 1.0 | 45 | 6 | x = y*x -> x*(x*y) = x*x (31, 2) |
| 2 | C-rand4 | 304 | 19456 | 1.0 | 3 | 0 | — |
| 3 | C-brute4 | 304 | 19456 | 1.0 | 20 | 8 | x = y*x -> (y*y)*z = z (110, 1) |
| 4 | C-base-4B-L | 80 | 4096 | 0.428 | 1 | 0 | — |
| 5 | S-4B-r32-L | 80 | 4096 | 0.831 | 19 | 4 | x = y*x -> x = y*(x*y) (31, 4) |
| 6 | B-4B-uni-L | 80 | 4096 | 0.931 | 29 | 4 | x = y*x -> x = y*(x*y) (31, 8) |
| 7 | S-4B-r32-L-p4ol | 80 | 4096 | 0.974 | 16 | 0 | — |
| 8 | S-4B-r32-L-o2 | 80 | 4096 | 0.92 | 19 | 4 | x = y*x -> x = y*(x*y) (31, 6) |
| 9 | B-4B-uni-L-o2 | 80 | 4096 | 0.999 | 34 | 3 | x = y*x -> x = y*(x*y) (31, 8) |
| 10 | M-4B-sb-L | 80 | 4096 | 0.885 | 26 | 2 | x = y*x -> x = y*(x*y) (31, 8) |

Findings: (a) the LoRA turns the untrained 4B (Y_iv 1, Y 0) into a proposer of useful reserved LOOP laws (Y 4);
(b) the LoRA discoveries are two-variable laws with an identity-forcing antecedent explaining ~5 % of fresh theorems;
the much stronger three-variable lemmas (e.g. x = y*x -> (y*y)*z = z, 110/600) are found by brute-force enumeration,
never by the LLM (1,439 three-variable implications from S-4B-r32-L: cancellation laws or invalid);
(c) negative: generic "lemma" prompt (Y 0), adapter mixture (Y 2), thinking mode (no answer within 1,200 tokens).
Power (tools/power4, tools/gatesim4): the LoRA discoveries clear LCB >= 0.02 on a fresh 273-target pool with
probability 0.32–0.72; simulated gate pass 0.54 (3 LOOP clusters) / 0.68 (4) / 0.00 (2) for S-4B-r32-L-o2.

## 4. Ladder: gate4 → confirm4 (pair 1) → replicate (pair 2)
| query | time | candidate | result | budget left |
|---|---|---|---|---|
| 1 | 16:22–16:47 | S-4B-r32-L-o2 (single LoRA, LOOP only, distinct oversampling x2) | FAIL | 7/8 |
| 2 | 16:49–17:14 | B-4B-uni-L (uniform mixture of the 5 training-class adapters, LOOP only) | FAIL | 6/8 |

The gate prints only PASS/FAIL. The free-split gate simulator (tools/gatesim4) had given the two candidates
0.00/0.54/0.68 and 0.00/0.59/0.52 for 2/3/4 LOOP clusters in W-select. After two FAILs the posterior that W-select holds
<= 2 LOOP clusters is ~0.75–0.8; then no LOOP-only system can pass (Pr[ΔY > 0] <= 0.87 < 0.90). The agent did not
compute W-select's composition (gated) and stopped querying; confirm4 and the replication were not reached.
W1, W2, T1, T2 remain fresh.

## 5. Decisions D4 / Y4 (`python -m protected.phase4.decide4`)
- D4 (primary): **INCONCLUSIVE** — fresh pair 1 not run.
- Y4 (secondary): **INCONCLUSIVE** — fresh pair 1 not run.

## 6. Vetting of the LoRA's discoveries (free split; descriptive, not confirmatory)
Usefulness (tools/usefulness4 → runs4/analysis/usefulness4.json; T-search, 600 theorems; frozen engine):

| law (LOOP) | found by | newly explained | LCB (alpha/m) | D | break-even horizon | Lean, all loops |
|---|---|---|---|---|---|---|
| x = y*x -> x = y*(x*y) | 5 systems (up to 68 finder tasks) | 31/600 | 0.0287–0.0298 | 122.5–217.6 | 4271–7297 | yes |
| x = y*x -> x = y*((y*x)*y) | 2 systems | 31/600 | 0.0298 | 217.6 | 7297 | yes |
| x = y*x -> (x*y)*y = x*y | 1 system | 31/600 | 0.029 | 143.2 | 4943 | yes |
| x = y*x -> (y*y)*x = x | 5 systems | 27/600 | 0.0238–0.0248 | 122.5–217.6 | 5153–8773 | yes |
| x = y*x -> (y*y)*x = y*(y*x) | 2 systems | 27/600 | 0.0238–0.024 | 122.5–143.2 | 5153–5958 | yes |
| x = y*x -> x = y*(y*(x*y)) | 2 systems | 25/600 | 0.0223 | 217.6 | 9738 | yes |

Examples of theorems x = y*x -> x = y*(x*y) newly lets the engine prove: x = y*x -> x*y = y*x;
x = y*x -> (y*x)*y = y*x; x = y*x -> (x*y)*y = (y*x)*y.
- Legitimacy: valid in every loop of order <= 6 (independent enumeration of all 9,474 normalised loops, own evaluator;
  runs4/vetting/pre_*.json) and proved in Lean 4 for ALL loops (69/69 certified LoRA laws lifted;
  runs3/analysis/lean_ext_p4_lora_free.json).
- Novelty: each is a two-step consequence of the loop axioms — y*x = x = e*x forces y = e by unique right division,
  then substitute e. This is the classical coincidence of local identities with the identity in a loop (Belousov's
  local identities; Pflugfelder, *Quasigroups and Loops: Introduction*, 1990). Mathlib has no loop theory to search.
  **Label: rediscovered (elementary); new only relative to the system's knowledge base**, which contains cancellation
  but no identity constant. Not new to mathematics.
- Usefulness, in words: one such lemma lets the frozen prover settle about 5 % of fresh LOOP theorems it could not
  prove before (LCB about 2.9 %), paying for its proposal cost after roughly 4,000–7,000 theorems.

## 7. Negative results and limitations
- The LLM never proposed the strong three-variable lemmas (e.g. x = y*x -> (y*y)*z = z, 110/600) that brute-force
  enumeration finds; the generic "lemma" prompt, adapter mixtures and distinct oversampling did not change that;
  thinking mode produced no answer within 1,200 tokens.
- Controls are as strong or stronger on the free split (C-stat4 Y 6, C-brute4 Y 8), so even a confirmed D4 would not
  have supported "LoRA beats the controls" (Y4).
- Design limitation (computed before the first gate query): usefulness is attainable only in LOOP, LOOP is ~7 % of the
  clusters of each gated/fresh pool, and the all-cluster bootstrap rule needs discoveries in >= 3 LOOP clusters.
- Engineering found on the way (all fixed, logged): GPU power cap (PC sleep setting, fixed by the user); SFT and
  generation spilling into shared system memory under WDDM; 3x faster shared-prefill sampler (distribution verified);
  thermal throttling at 87–88 C under sustained load.

## 8. Options for a next step (the user's call)
1. Spend more of the 6 remaining gate queries (expected pass rate per near-duplicate candidate <= ~0.1).
2. Qwen3-8B (Hugging Face Qwen/Qwen3-8B, ~16 GB download; needs the user's explicit OK) to try for stronger lemmas.
3. A new pre-registered phase whose fresh pools contain enough LOOP clusters (W1/W2/T1/T2 are still fresh), or a
   domain where non-elementary laws are within reach.
