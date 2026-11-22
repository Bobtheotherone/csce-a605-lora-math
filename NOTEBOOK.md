# NOTEBOOK — burst-loop research session (agent/f5ce81ed)

Times are local wall-clock (UTC−9). Errata are dated and appended, never edited in place.

## Setup (before the loop)

**2026-11-08 ~00:00–00:30. Environment.** RTX 5090 Laptop (24 GB, sm_120); venv-lab with torch 2.14.1+cu130,
transformers 5.22.2, peft 0.21.2, pytest. Models: Qwen3-0.6B (primary; LoRA r=16 trains at ~2.1 steps/s at
B=8×~291 tokens), Qwen3-1.7B (needs gradient checkpointing; not used yet).

**Benchmark (protected, exact).** 12,629 certified-repair tasks over complete finite universes (REL3, FUN4,
GRAPH5, ENDO24; WORD8 held out for transfer), generated in 3 s. Each task: theory (universe, optional axiom),
premises P (1–2 literals), conclusion Q with a countermodel; candidates = 20–22 literals; certified repairs =
literals satisfying R1–R3 of Def. 6.3 by exhaustive model checking (1–4 per task). Pools by cluster hash:
search 4052 (folds A 2073 / B 1979), select 1735, sealed 2016, fresh 2042; WORD8: t-search 1006, etc.
Counterfactual pairs (same P, Q; different axiom; disjoint certified sets): 42 pairs inside fold B.
FDE stream: 50k items (eval: value in {T,F,B,N}; entail: yes/no under ⊨₄, 20% explosion probes), split by id.
Labels re-verified by an independent brute-force checker (0 mismatches on 300 + 120 sampled tasks); T6.4
(every repair is false at the countermodel) verified on every 7th task; FDE T5.2 (i)–(iv) verified.

**Baselines on search fold B (1979 tasks), MLR = mean ln(rank of first certified repair), pessimistic ties.**

| scorer | MLR | p@1 |
|---|---|---|
| random order | 1.766 | 0.094 |
| zero-shot Qwen3-0.6B (prompt v1) | 1.795 | 0.102 |
| zero-shot + countermodel property list | 1.839 | 0.068 |
| zero-shot + T6.4 hard pruning | 1.228 | 0.209 |
| **P0 = T6.4 pruning + random tie-break (no learning)** | **1.171** | 0.209 |

Zero-shot LLM is at chance; the paper's countermodel-pruning theorem alone removes half of the candidates and is
the incumbent for tracks R and T. Transfer (WORD8, t-search 1006): zero-shot 1.964. FDE zero-shot (eval items):
accuracy 0.304 (chance 0.25).

**00:20 B001 (smoke test, R:lora-validset).** LoRA r=16 on all linear layers, ℓ = −ln q(V), lr 2e-4, B=8, fold A,
stopped by the 38 s cap after 79 steps (0.3 epoch). R:B MLR 1.795 → **1.180**, p@1 0.102 → **0.290**;
mean −ln q(V) 3.49 → 2.22; T12.3 bound violations 0/1979. vs P0: gain −0.009 (P>0 0.41) → burst bar fail.
Transfer T: 1.964 → 1.638 (vs P0 −0.376). Counterfactual (42 pairs): Sens 0.05, PairAcc 0.33, BothCorrect 0.05.
Eval took 40 s (unmerged LoRA) → fixed: adapters are merged for scoring (merge=False kept for exact-retention runs);
batch token budget 24k → 48k.

## Loop

**00:21 loop started.** Budget: 80 bursts or 10 h; select queries 8; fresh sets 4 per pool.

**00:22 B002 (R:t64-hybrid, eval-only on B001's adapter).** Hard T6.4 pruning (β = 100) on top of the learned
scores: R:B MLR **0.743**, p@1 0.418; vs P0 +0.428 (P>0 1.00) → burst bar PASS. The learned q orders the T6.4
survivors far better than random. Hybrid scoring adopted for all R candidates (theorem-backed, zero cost).

**00:23 B003 (chain C1 seg 2).** +84 steps (optimizer state restored): plain LoRA (no pruning) 0.962, p@1 0.355,
vs P0 +0.209 → PASS. The LoRA alone now beats the symbolic pruning baseline.

**00:25–00:27 B004–B006 (chain C1).** B004 = B003 + hybrid: 0.596. B005 (seg 3, 100 steps, hybrid): 0.502.
B006 (seg 4, 100 steps, hybrid): **0.468**, p@1 0.580, vs P0 **+0.703** (P>0 1.00). Training loss
2.73 → 1.19 over 363 steps (≈1.4 epochs of fold A). Per family: ENDO24 0.361, FUN4 0.306, GRAPH5 0.534,
REL3 0.542. T12.3 violations 0/1979; mean −ln q(V) 1.274. Counterfactual (42 disjoint pairs): Sens 0.64
(zero-shot 0.26), PairAcc 0.56, BothCorrect 0.24; T12.4 holds. Chain closed (4 segments); diminishing returns.

**00:28–00:33 Cross-fit C1 (B006x0–x3: same 4 segments on fold B, eval fold A; B006f0–f3: folds A+B).**
Fold A→B gain +0.703 (q10 +0.667); fold B→A gain **+0.717** (q10 +0.683), R:A MLR 0.465 → screen PASS
(bar 0.04 / 0.85). Full-data adapter B006f3 on the held-out family WORD8 (never trained): T MLR **1.151** vs P0
1.262: gain +0.111 (P>0 1.00): positive transfer (C2 direction).

**00:34 SELECT QUERY 1/8, track R, candidate B006f3 → PASS.** (7 left.) Incumbent R := C1 = B006 recipe.

**Erratum 2026-11-08 00:35 (protected-code limitation, not fixed in the loop).** `protected.gate` promotes the
select incumbent on PASS *before* fresh confirmation, so `protected.confirm` would compare a just-promoted
candidate with itself. Conservative handling (no protected edits during the loop): every confirmation passes
the previous incumbent as an explicit control arm; the candidate is confirmed iff that arm's gain vs the
(new) incumbent is ≤ −bar with Pr[arm better] ≤ 0.10 (the gate criterion, mirrored) and no negative control
beats the previous incumbent. The script's own verdict line is not used for such runs.

**S track (CPU, during the cross-fit).**
- S001 (00:29, effort-bound GP seeded with the paper bound 1/max_V q; 20k adversarial samples): best valid
  expression ≡ min(K+1−|V|, 1 + (1 − q_max)/max_V q + 1/K); 0 violations on 50k fresh samples. GP pointed at
  the invalid-mass argument.
- S002 (00:31, log space, features q(V), |V|, K only): GP best ln(1 + min(K−|V|, K(1−q(V)))) was *invalid*
  (3 fresh violations) — overfitting caught by the fresh check. The analytic bound it suggested is valid:
  **Lemma S1 (sharpened T12.3).** With pessimistic ties, rank ≤ 1 + min(K − |V|, ⌊(1 − q(V) − q_max + max_V q)/max_V q⌋)
  ≤ 1 + (1 − q(V))/max_V q ≤ 1/max_V q.  *Proof:* rank − 1 = #J, J = {invalid j : q_j ≥ m}, m = max_V q;
  Σ_J q_j ≤ 1 − q(V); if the global argmax is invalid it lies in J with mass q_max, all others ≥ m. ∎
  **Corollary S2 (effort vs the trained loss ℓ_V = −ln q(V)).** Since m ≥ q(V)/|V|:
  ln rank ≤ ln(1 + min(K − |V|, |V|(e^{ℓ_V} − 1))) ≤ ℓ_V + ln|V|; the bound → 0 as ℓ_V → 0, unlike −ln max_V q.
  Exact check on 300k adversarial distributions (3 seeds, ties, peaked, adversarial orderings): 0 violations for
  both; S1 is attained exactly on 51% of samples, S2 on 32% (paper bound: 0.3%). First run of S1 showed 152
  "violations" per 100k: catastrophic cancellation in 1 − q_max (q_max = 1.0 in float64); fixed by summing the
  invalid mass directly.

**00:36 B007/B008 (T-track cross-fit, eval-only).** C1 recipe trained on fold A → WORD8 t-search MLR 1.119
(gain vs P0 +0.143, P>0 1.00); trained on fold B → 1.129 (+0.133, P>0 1.00) → T screen PASS.

**00:37–00:39 N1s0–N1s3 (negative control N1).** Exact C1 recipe on folds A+B (79/84/100/100 steps) with every
certified repair set replaced by a fixed random candidate set of the same size (`label_shuffle`).

**00:39 SELECT QUERY 2/8, track T, candidate B006f3 → PASS.** (6 left.) T incumbent := C1.

**00:40–00:41 FRESH CONFIRMATIONS (set 0; burned; ledgered).** Arms scored together on unseen clusters.

| arm | R fresh (450 tasks, 51 clusters) MLR / p@1 | T fresh (188 tasks, 14 clusters) MLR / p@1 |
|---|---|---|
| **C1 = B006f3 (LoRA, certified labels, + T6.4)** | **0.550 / 0.540** | **0.995 / 0.277** |
| P0 = T6.4 + random (previous incumbent) | 1.193 / 0.182 | 1.167 / 0.213 |
| Z0H = zero-shot LLM + T6.4 (no training) | 1.214 / 0.209 | 1.394 / 0.059 |
| N1 = same recipe, shuffled labels | 1.167 / 0.198 | 1.252 / 0.181 |

Mirrored rule (erratum 00:35): P0 arm vs C1: R gain −0.643 (Pr[P0 better] 0.00, q10 −0.724); T −0.172
(Pr 0.06, q10 −0.314) → **C1 CONFIRMED on R and on T** (bar 0.03, Pr ≤ 0.10). Negative controls vs P0: Z0H
does not beat P0 on either track; N1 is +0.026 on R (below the 0.03 bar) and −0.085 on T. So the gain needs
BOTH training and kernel-certified labels: the learning mechanism of Sec. 12 is what produces it.
Fresh counterfactual pairs are few (R 6, T 11): C1 Sens 1.00 / PairAcc 0.67 on R (P0 0.25).
Effect size: e^0.643 ≈ 1.9× fewer kernel checks (geometric mean) on fresh R clusters.

**00:42–00:47 Chain C2 = B009–B012 (R:t64-hybrid, NEW: T6.4-masked training).** Training softmax over T6.4
survivors only. MLR by segment (C1 in brackets): 0.735 (0.743), 0.552 (0.596), 0.541 (0.502), 0.501 (0.468).
Ahead early, behind at equal compute; final vs C1 −0.033 → fail. Tabu: masked training. (B009 overran
to 73 s compute: incumbent-loss cache name mismatch `None` vs `""`; fixed.)

**00:49 B013 (R:prompt-aug, paper T12.5 symmetrisation, eval-only on C1).** Averaging log q over 3 option orders:
0.518 vs 0.468 → hurts a proposer trained on one order (permuted prompts are off-distribution). 67 s (overrun).

**00:50–00:54 Chain C3 = B014–B017 (R:prompt-aug, option-order augmentation in training).** 0.813, 0.682,
0.606, 0.574 vs C1 0.743/0.596/0.502/0.468: equivariant training is slower at fixed compute.
**00:58 B018** (C3 adapter, 2-order symmetrisation): 0.574 → 0.544. T12.5 symmetrisation helps (+0.030) only
when the proposer was trained equivariantly; still −0.075 vs C1. Family R:prompt-aug retired (3 tries).

**00:55–01:00 S track: Lean.** `lab/proofs/EffortSharp.lean` (namespace MDLab.Effort) compiles against
Mathlib with no errors or sorries (lake env lean; exit 0): `card_J_le` (S1), `card_J_le_compl`,
`sharp_le_paper` (S1 never worse than the paper's 1/q), `card_J_le_loss` (S2), `checks_before_first_valid_le`
(in any duplicate-free enumeration sorted by non-increasing q, every check before the first valid candidate is
an invalid candidate of mass ≥ q a0), `first_valid_rank_sharp`:
rank ≤ 1 + min(|Vᶜ|, (1 − q(V))/q a0). Status of S1/S2: [K] (lab module; paper files untouched).

**00:59–01:03 Chain C4 = B019–B022 (R:approx-rank, literature: Qin, Liu & Li 2010 smooth-rank surrogate of
ln rank over T6.4 survivors, weight 1, τ 1, added to ℓ_V).** 0.701, 0.623, 0.551, 0.503 vs C1
0.743/0.596/0.502/0.468: faster at segment 1, slower after → −0.035 at equal compute; fail.
B021/B022 compute 60.4/61.8 s (overrun ~2 s: per-row surrogate loop).

**01:02 S003/S004 (S:scorer-count, NEW, CPU 1.3 s).** Non-neural verification-conditioned proposer: smoothed
log-odds of certification over literal co-occurrence keys learned from certified labels of fold A —
(family, axiom, Q, H), (family, Q, H), (family, axiom, H), (family, axiom, P_i, Q, H), (family, P_i, Q, H),
(family, axiom, P_i, H), (family, axiom, P, Q, H) — summed, + T6.4 pruning. R:B **MLR 0.165, p@1 0.836**
(α = 0.5; α = 2: 0.193) vs LoRA C1 0.468. Per family: ENDO 0.112, FUN 0.088, GRAPH 0.174, REL 0.217.
**This is the most important finding so far:** in-family, the structure the proposer must learn is captured
by literal co-occurrence statistics of certified repairs, and a tabular learner extracts it far more
efficiently than 363 LoRA steps. On WORD8 the count model has no keys (all-zero scores; pessimistic ties
→ 2.225, i.e. P0-level with random tie-break): transfer is the LLM's unique contribution.

**01:03–01:05 K1 up the ladder.** K001 (fit A → R:B) 0.165, gain vs C1 +0.303 (P>0 1.00); K001x (fit B → R:A)
0.157, +0.308 (P>0 1.00) → cross-fit PASS. **SELECT QUERY 3/8, track R, K001f (fit A+B) → PASS** (5 left).
**FRESH CONFIRMATION R set 1 (472 tasks, 51 clusters):** K1 0.106 / p@1 0.890; C1 (previous incumbent, as
control) 0.455 / 0.587 → gain 0.349 (Pr[C1 better] 0.00, q10 −0.411 for the C1 arm); negative control
(count model on shuffled labels) 1.303 vs P0 1.292 → no gain without certified labels. **K1 CONFIRMED.**
K1 needs e^(1.292−0.106) ≈ 3.3× fewer kernel checks than P0 (geometric mean). Fresh counterfactual pairs (10):
K1 Sens 0.90 / PairAcc 0.90 vs C1 0.50 / 0.45 — axiom-sensitivity (T12.4, C3) also best with K1.

**01:06–01:08 B027/B028 (R:hybrid-count-llm, product of experts count + λ log q_LLM, eval-only).**
λ = 1: R:B 0.174; λ = 0.3: 0.167 (K1 0.165); T 1.119 (= C1). The LLM adds no in-family evidence beyond the
counts; the mixture is best-of-both for deployment but beats neither incumbent on its own track.

**01:09–01:13 Chain F1 = F001, F002, F006, F007 (F:fde-sft; trained on depth ≤ 2 items of FDE fold A only).**
LoRA r16, B=16, 80 steps per segment. F:B accuracy (2000 held-out items, all depths): zero-shot 0.337 →
0.666 → 0.818 → 0.838 → **0.889**. F007 slices: explosion probes (P, ¬P ⊨₄ Q? — answer "no") **1.000** (45);
entailments whose classical and FDE answers differ **1.000** (98); eval items by depth 1/2/3/4:
0.982 / 0.896 / **0.782 / 0.743** (depths 3–4 never trained: compositional generalisation); entail depth 3
0.857. Classical-input eval items 0.890 (T5.2(iv) restriction learned too).

**01:13–01:20 F1 cross-fit (F007x0–x3 fold B → F:A; F007f0–f3 folds A+B).** Error reduction vs zero-shot
+0.552 (A→B, q10 +0.536) and +0.535 (B→A, q10 +0.519) → PASS.
**SELECT QUERY 4/8, track F, F007f3 → PASS** (4 left). F incumbent := F1.
**01:21–01:25 N2s0–N2s3:** F1 recipe on A+B with random labels (negative control).
**FRESH CONFIRMATION F set 0 (1937 items):** F1 error **0.123** (accuracy 0.877); Z0 (previous incumbent, as
control) 0.649 → gain 0.526 (Pr[Z0 better] 0.00, q10 −0.544 for the Z0 arm); N2 (shuffled labels) 0.740 —
worse than zero-shot. **F1 CONFIRMED.** The paraconsistent competence comes from the FDE labels.

**01:14–01:19 S005/S006 (S:scorer-gp: GP over count-evidence features L_g = group log-odds, N_g = log1p
support; seeded with K1 = Σ L_g; fitness = MLR).** S005 (selected on fold B, counts from A):
f = max(L_FQH + min(N_FPQH, log1p|L_FH|, 1.102), L_FH − 0.470) + L_FPQH·min(N_FH, N_FPH) − N_FH —
selection fold 0.120 vs K1 0.165; held-out fold A (counts from B) **0.1045 vs 0.157, gain +0.053
(P>0 1.00, q10 +0.041)**. Reverse direction S006 (selected on A): selection 0.089 but held-out B only +0.027
→ the GP *procedure* fails the cross-fit screen (0.04) in one direction → fail (conservative). Insight it
gave: weight premise-specific evidence by its support.
**01:16–01:19 K002–K004 (R:count-statistical, stacked linear proposer).** q_w ∝ exp(w·x) over T6.4
survivors, x = [L_g, N_g, L_g·N_g], trained with the paper's ℓ_V = −ln q(V) on out-of-fold features (5/10
cluster folds). Held-out gains vs K1: K002 +0.035 (B) / +0.044 (A); K003 (reg 1e-4, k 10) +0.032 / +0.047;
K004 (per-family weights) +0.035 / +0.047 — all P>0 1.00, q10 > 0, but below the 0.05 burst bar on R:B →
fail (bar never lowered). Logged as positive sub-bar evidence: MLR ≈ 0.11–0.13 is reachable in-family.

**Erratum 2026-11-08 01:32 (budget).** Burst budget raised 80 → 200: the 10-h wall-clock budget is the binding
one and the user asked for full GPU use; 80 bursts were spent in 70 min because every cross-fit (8 bursts) and
negative control (4 bursts) counts. Select-query (8) and fresh-set (4 per pool) budgets are unchanged.

**01:26–01:30 F003/F004 (F:fde-nullspace, bf16; θ₀ = base + C1 fold-A adapter B006 merged; new LoRA learns
FDE; retention probe = exact before/after letter logits on 64 repair prompts of fold B, one prompt per
forward).**

| arm | X_old (protected prompts) max\|Δlogit\| / argmax kept / T11.9 certified | 62–64 other repair prompts: max / mean-max \|Δ\| / argmax kept / certified | FDE acc (F:B) |
|---|---|---|---|
| F003 plain LoRA (70 steps) | — | 2.86 / 1.21 / 81.3% / 20.3% | 0.664 |
| F004 null-space, n_old = 2 (57 steps; free dims ≥ 390, mean free 49%) | **0.104 / 100% / 100%** | **0.318 / 0.161 / 100% / 88.7%** | 0.623 |

The activation-null-space adapter (T11.7) protects the two protected prompts up to bf16 rounding, and —
the C4-type finding — the protection *generalises*: drift on 62 unprotected repair prompts drops 7.5× (mean)
and every top-1 choice is kept, while FDE is still learned (explosion 1.0 and non-classical entailments 1.0 in
both arms). Zero-shot reference: explosion 0/45 and non-classical 0/98 correct (the base model reasons
classically: ex falso quodlibet).
F003 compute 91.7 s and F004 59.0 s (overrun: unmerged eval + 128 single-prompt probe forwards).
**01:30–01:36 F005 (null-space n_old = 8, all modules, bf16) stopped:** 23.96 GB VRAM — fp32 projection
intermediates saved for backward on 196 modules → WDDM paging; resource overrun, no result.
**01:40–01:47 F008 (fp32 plain arm, 40 steps):** retention on 64 prompts: max 1.93 / mean-max 0.88 / argmax
90.6% / certified 32.8%; FDE 0.602. Compute 383 s (eval 363 s: fp32 scoring in 48k-token batches + a second
model for the incumbent → memory paging); fixed for later runs (fp32 batches ≤ 8k tokens, cache emptied
before eval). Overrun logged.

**01:51 S track — sharpened bounds on a real proposer (K1 count model, q = softmax of its T6.4-hybrid scores,
fold B, 1979 tasks).** All bounds valid (0 violations). Mean log-gap (bound vs actual ln rank) / fraction exact:
paper 1/max_V q 0.866 / 19.5%; **S1 0.091 / 92.4%**; S2 (via ℓ_V) 0.290 / 40.9%. Mean ln rank 0.165;
mean ℓ_V 0.925. On a real proposer S1 nearly *predicts* the kernel effort, while the paper bound is loose by
e^0.87 ≈ 2.4×.

**01:47–01:54 F009 (fp32, null-space n_old = 2, SVD tol 1e-6, 40 FDE steps; free dims ≥ 423, mean 52%).**
**Exact retention, paper T11.7, in a real LLM:** on the two protected repair prompts max |Δlogit| =
**2.3e-4** (mean 1.4e-4) vs **1.93** for the plain fp32 arm F008 (≈ 8,400× smaller; residual = fp32 rounding +
the 1e-6 rank cut); argmax and T11.9 margin certificate 100%. On 62 unprotected repair prompts (C4): max 0.206,
mean-max 0.084 (plain: 1.93 / 0.88), argmax kept 100%, T11.9 certified 95.2% (plain 32.8%). Plasticity cost
≈ none: FDE accuracy 0.589 vs 0.602 (plain) after 40 steps; explosion probes 1.0. In bf16 (F004) the
protected-prompt drift was 0.104 — the gap between 1e-1 and 1e-4 is exactly the rounding T11.7's proof abstracts
from. F009 compute 410 s (overrun; started before the fp32 scoring fix).

**01:55 F010 (fp32, null-space n_old = 8, adapters on o_proj/down_proj only, B = 8, 40 steps; mean free input
dims 14.5%, some modules fully constrained).** Protected prompts: max |Δlogit| 1.1e-3; 56 unprotected repair
prompts: max 0.032, mean-max **0.013**, argmax 100%, T11.9 certified **100%**. FDE accuracy 0.501 (zero-shot
0.337; plain 0.602; n_old = 2: 0.589); explosion probes 1.0. Eval 10 s after the fp32 fix.
**Retention–plasticity trade-off (T11.7: admissible row space has dimension n − rank U):**

| arm (fp32, 40 steps) | protected max\|Δ\| | unprotected mean-max\|Δ\| | unprotected T11.9 certified | FDE acc |
|---|---|---|---|---|
| plain LoRA | — | 0.881 | 32.8% | 0.602 |
| null-space, 2 prompts | 2.3e-4 | 0.084 | 95.2% | 0.589 |
| null-space, 8 prompts, o/down only | 1.1e-3 | 0.013 | 100% | 0.501 |

**01:57 B029 (T:scale, eval-only).** Zero-shot Qwen3-1.7B + T6.4 on WORD8: 1.276 (P0-level; C1 1.119) — the larger
model's untrained prior carries no repair knowledge; transfer comes only from verification-conditioned training.

**01:58–02:01 Chain B030–B033 (T:longer-training: C1 continued on fold A, +100 steps per segment, optimizer
state restored).** WORD8 t-search MLR at 463/563/663/763 steps: 1.149, 1.047, **0.876**, 0.981 (C1 at 363:
1.119). R:B (LLM + T6.4) at 763 steps: 0.359 (C1 0.468). Transfer improves with longer in-family training but
non-monotonically (seg 8 worse than seg 7): the selection of 663 steps is made on t-search (free split) and is
optimistic → cross-fit B032 launched (02:04, 14 bursts).

**02:02–02:03 Chain B034–B035 (R:rl-verifier, NEW: paper D12.8 RL objective).** REINFORCE with kernel reward on
k = 4 sampled T6.4 survivors per task, leave-one-out baseline; the learner never sees V. After 163 steps
MLR 1.178 (P0 1.171; supervised ℓ_V at 163 steps 0.596); sampled-certified rate 0.247 → 0.284 (5,216 kernel
calls). **Negative result:** at equal steps, verdicts on 4 samples/task carry far less learning signal than the
full certificate set — the exhaustive model check (≈21 kernel calls/task, once, offline) is what makes ℓ_V
efficient. Family R:rl-verifier: 1 chain without progress.

**02:05–02:07 S007/S008 + K005 (R:count-statistical, NEW key set v2 = the checked countermodel's full property
profile, public and shared across premise clusters).** Count model v1 reproduces K1 bit-for-bit (0.165);
v2 keys alone 0.143 (+0.022, sub-bar). **Stacked linear proposer (ℓ_V objective, 5-fold OOF features) with v2
keys = K005: fold B 0.111 (+0.054 vs K1, P>0 1.00, q10 +0.043); fold A 0.090 (+0.067, q10 +0.055)** → burst bar
and cross-fit PASS. K006/K006x reproduce it through the gate scorer interface (public fields only).
**02:08 SELECT QUERY 5/8, track R, K006f (fit A+B) → PASS** (3 left). (First attempt crashed before scoring —
the feature builder read `valid` of public tasks, i.e. the label guard worked; no query was consumed; fixed.)
**02:10 FRESH CONFIRMATION R set 2 (600 tasks, 63 clusters):** K2 **0.033 / p@1 0.958**; K1 (previous, as
control) 0.064 / 0.923 → gain 0.031 (Pr[K1 better] 0.00, q10 −0.043); negative control (K2 fitted on shuffled
labels) 1.229 = P0 1.229. **K2 CONFIRMED** (just above the 0.03 bar). The verified proposer's first guess is a
certified repair 96% of the time on unseen clusters; effort vs P0 ≈ e^1.196 ≈ 3.3× lower.

**02:13 S009 (S:scaling-law, CPU).** Nested cluster subsets of fold A (5–100% of 212 clusters), eval fold B:

| certified training tasks | 129 | 230 | 390 | 607 | 1022 | 1431 | 2073 |
|---|---|---|---|---|---|---|---|
| K1 MLR | 0.719 | 0.668 | 0.488 | 0.399 | 0.255 | 0.198 | 0.165 |
| K2 MLR | 0.881 | 0.715 | 0.404 | 0.344 | 0.191 | 0.144 | 0.111 |

Effort falls monotonically with certified data, roughly log-linearly (≈ −0.2 nats per e-fold for K1), with no
saturation up to 2073 tasks; K2's stacking overfits below ~400 tasks and wins above. The power law
a + b·n^(−c) does NOT validate (negative asymptote; leave-last-point-out errors 0.056 / 0.051) → no law claimed;
only the empirical curve. Implication: more certified data per family would keep cutting kernel effort.

**02:04–02:12 Cross-fit of B032 (T:longer-training, 663 steps, 7 segments).** Mirror on fold B → WORD8 1.022
(+0.097 vs C1, q10 +0.054); fold A original +0.243 (q10 +0.194) → screen PASS. N1s4–N1s6: negative control
extended to 663 steps.
**02:14 SELECT QUERY 6/8, track T, B032f6 (663 steps on A+B) → FAIL** (2 left). The transfer gain selected on
t-search (non-monotone curve over segments 5–8) does not clear the bar on t-select clusters. T incumbent stays C1.
Family T:longer-training: since_progress 1.

**02:15–02:16 F011–F013 (F:consolidation, paper D12.6; eval-only, bf16, θ₁ = θ₀ + FDE adapter; repair scored
with T6.4 on 600 held-out fold-B tasks; θ₀ = C1 fold-A: MLR 0.4544).**

| θ₁ adapter | repair MLR | change vs θ₀ (q10, q90) | gate C2 (retention LCB ≥ −0.01) | FDE acc (θ₀ ≈ 0.34) |
|---|---|---|---|---|
| F009 null-space, 2 prompts | 0.4486 | +0.006 (+0.002, +0.010) | pass | 0.584 |
| F010 null-space, 8 prompts, o/down | 0.4534 | +0.001 (−0.003, +0.005) | pass | 0.492 |
| F008 plain | 0.4800 | **−0.026** (−0.037, −0.015) | **fail** | 0.603 |

Consolidation with the C4 exact-retention projection keeps the old skill (no measurable effort change on unseen
clusters) while adding the new one; without it the old skill measurably degrades.

**02:19–02:23 Chain D1 = B036–B039 (R:distill-teacher, NEW: statistical teacher → neural student).** LoRA proposer
trained with ℓ_V + cross-entropy to out-of-fold K2 soft targets (`src/teacher.py`: K2 refitted on 4/5 of the
fold's clusters, scoring the 5th; no task's own label shapes its target). R:B (LLM + T6.4) by segment vs C1:
0.724 (0.743), 0.609 (0.596), 0.502 (0.502), **0.419 (0.468)**; WORD8 t-search at segment 4: **1.064 vs C1 1.119
(+0.055, P>0 0.92) → T burst bar PASS.** The teacher's cross-task statistics flow into the LLM and the
language-based transfer is kept (slightly improved). Cross-fit for T launched 02:25 (`--track T`; first launch
02:24 stopped: the cross-fit tool took the track from the spec (R) and would have mirrored on R:A vs K2 — added a
`--track` override).

**02:27–02:30 Cross-fit of D1 for T (B039x0–x3 on fold B with its own OOF teacher; B039f0–f3 on A+B).** WORD8:
fold A +0.055 (P>0 0.917, q10 +0.004), fold B +0.088 (P>0 0.996, q10 +0.045) → screen PASS.
**02:30 SELECT QUERY 7/8, track T, B039f3 → FAIL** (1 left, kept in reserve). Second T recipe whose t-search gain
does not survive t-select. Reading: transfer of the LLM proposer to WORD8 is real vs P0 (confirmed for C1) but
improvements over C1 are small relative to cluster-level noise on ~100-cluster splits. T stays C1.

**02:32 Probes (`src/probes.py`; no protected pool touched).**
(a) FDE depth extrapolation: 1200 eval items of depth 5–6 generated with an independent seed (the protected stream
has depth ≤ 4): F1 (trained on depth ≤ 2) **0.617 (d5), 0.585 (d6)**; zero-shot 0.295; chance 0.25. Accuracy by
depth 1→6: 0.98, 0.90, 0.78, 0.74, 0.62, 0.59 — graceful compositional extrapolation.
(b) **The trained proposer internalised Theorem 6.4 from certified labels alone** (plain scoring, no hybrid, fold B):
probability mass on candidates true at the countermodel 0.507 (zero-shot; uniform 0.5) → 0.234 (C1) / 0.245 (D1);
top-1 choice violating T6.4: **0.593 → 0.125 / 0.123**. Never told the theorem, the LoRA learned to read the
countermodel and avoid candidates it satisfies — but not completely, which is why the explicit T6.4 hybrid still
helps (B003 plain 0.962 vs hybrid 0.596 at equal steps).

**02:33–02:37 Chain F2 = F014–F017 (F:fde-sft on ALL depths, 4×100 steps).** F:B 0.738, 0.840, 0.901, 0.893 vs F1
0.889 → +0.004 (P>0 0.67), burst bar fail; eval depth 4 0.713 (F1 0.743). Training on deep items does not beat
the depth ≤ 2 curriculum at this budget: shallow items carry the compositional signal. Last select query kept.

**02:38–02:41 B040–B041 (R:rl-verifier, k = 16) and B042–B043 (R:cf-contrastive, ℓ_cf weight 1).**
RL with kernel reward, 16 sampled survivors per task: MLR 0.859 → **0.815** at 163 steps (k = 4: 1.178; ℓ_V:
0.596); sampled-certified rate → 0.40; 10,752 verifier calls in segment 2 (ℓ_V uses ≈14k labels for the same
steps). Learning from verdicts works once the sample budget is adequate, at ≈ half the efficiency of the full
certificate set. ℓ_cf (half of each batch = disjoint-certified-set pairs): fold-B pairs (42) **Sens 0.952,
PairAcc 0.583, BothCorrect 0.381** vs C1 at equal steps 0.524 / 0.488 / 0.095 (T12.4 bound ½ + ½·Sens = 0.976
holds); cost: MLR 0.951 vs 0.596 at equal steps. Direct demonstration of D12.8 ℓ_cf → T12.4 Sens → pair accuracy
(C3: Sens > 0 under changed axioms).

## Continuation (user: "Keep going"; 02:55)

**02:55 Withdrawn request.** A relayed "serendipity engine" request from a side session was withdrawn by the user
(it would lower rigor); the uncommitted draft `src/serendipity.py` was deleted; nothing else had changed.
Remaining budget is used for rigor first: independent replications on unused fresh sets, then one R idea.

**03:05 REPLICATION, T fresh set 1 (128 tasks, 13 clusters; incumbent C1 unchanged since the two later T gates
failed).** C1 1.081 vs P0 1.381 → gain 0.300 (Pr[P0 better] 0.01; P0-arm q10 −0.426, q90 −0.149): **C1's transfer
advantage replicates** (set 0: +0.172). Controls on this set: zero-shot+T6.4 1.258, shuffled-label N1 1.289 —
both worse than C1 (Pr of beating C1 0.09 / 0.03) but 0.12 / 0.09 *better than P0* by mean (on set 0 they were
0.23 / 0.09 worse than P0). Per-arm per-item losses are not stored by `protected.confirm` and the set is burned,
so the control-vs-P0 bootstrap cannot be computed. Reading: with 13–14 clusters per T fresh set the controls sit at
P0 level with large variance; C1 is consistently better than all three, but attributing the *transfer* gain
specifically to certified labels is less clean than in-family (where shuffled-label controls equal P0 exactly).

**03:06–03:08 K007/K008 (R:cm-memory, NEW, paper T6.4 generalised with the T5.7 memory of checked countermodels).**
Every countermodel of the fit corpus is a realised structure; its property profile refutes any candidate H for a task
whose theory, P and ¬Q it satisfies together with H (R1 fails) — sound, label-free, public inputs only. Memory:
19–41 distinct profiles per family. **Unsound prunes: 0** (both directions); refutes 36–37% of invalid T6.4
survivors. Fold B / fold A: P0 1.171 → 0.850 (no learning at all); K1 0.165 → 0.094; K2 0.111 → **0.062**
(+0.0486, P>0 1.00, q10 +0.040) and 0.090 → 0.042 (+0.048). Online ledger memory (D14.1: fixed order, each task
also uses earlier tasks' countermodels; no lookahead) adds little (K2 +0.0497) — profiles saturate. Both
sub-bar (0.05) → fail; bar not lowered.
**03:09–03:10 K009/K010/K010x (K3 = K2 trained on memory-consistent survivor sets, out-of-fold memory).** Fold B
0.0555 (+0.0555 vs K2, P>0 1.00, q10 +0.046) → burst bar PASS; mirror fold A 0.0439 (+0.046, q10 +0.037) →
cross-fit PASS. One principled variant only (to avoid bar-hunting on fold B).
**03:10 SELECT QUERY 8/8, track R, K010f (fit A+B) → FAIL. Select budget exhausted.** R incumbent stays K2.

**03:11 REPLICATION R fresh set 3 (520 tasks, 55 clusters).** K2 **0.042 / p@1 0.954**; K1 (as control) 0.098 →
K2's gain **0.056** (Pr[K1 better] 0.00, q10 −0.072, q90 −0.039) — **replicates** with a wider margin than set 2
(0.031). Shuffled-label K2 = P0 = 1.198 exactly. Exploratory arm K3 (cannot change its select FAIL): 0.037,
+0.005 vs K2 (P 0.73).
**03:15 Why K3 failed at the gate (search split, CPU):** memory gain over K2 as K2's certified fit data grows —
390 tasks +0.124; 1022 +0.065; 2073 +0.055; 3056 +0.022 (q10 +0.015). The deployed K2 (fit on ~4000 tasks) has
already learned to avoid most memory-refutable candidates, so the memory's value at the gate is ≈ +0.01.
**Finding:** sound countermodel memory is a large free boost when certified data is scarce and largely redundant
once it is plentiful.

**03:12 Lemma S1 on a NEURAL proposer (C1 fold-A LoRA, fold B, 1979 tasks).** 0 violations for all bounds. Mean
log-gap / exact: paper T12.3(b) 1.09 / 0% (plain), 0.96 / 0% (+T6.4); **S1 0.40 / 45%, 0.26 / 64%**; S2 0.88 / 0%,
0.78 / 0%. S1's practical tightness holds for both proposer classes (count model: 0.09 / 92%).

**03:13 REPLICATIONS.** F fresh set 1 (2007 items): F1 error **0.122** vs zero-shot 0.664 (gain 0.543, Pr 0.00),
shuffled-label 0.735 — **F1 replicates** (set 0: 0.123 vs 0.649). T fresh set 2 (246 tasks, 23 clusters — the
largest T set): C1 1.264 vs P0 1.277 → +0.013 (Pr[P0 better] 0.42) — **C1's transfer does NOT replicate here.**
Across the three T fresh sets: +0.172 (14 cl.), +0.300 (13 cl.), +0.013 (23 cl.); inverse-variance pooled (from
bootstrap spreads) ≈ **+0.11 ± 0.05**, heterogeneity Q ≈ 5.3 on 2 df. C2 transfer: probably positive, smaller and
more fragile than the first confirmation suggested.

# PHASE 2 (set up 2026-11-08 03:20–03:40, user: "Set up new phase")

**Design.** Rigour-first continuation; same task type and metric (no generative track). Six NEW exhaustive families
(`protected/families2.py`): in-family BOOL3 (256 Boolean functions), SET12 (4096 subsets of Z/12), MAT2F3
(81 matrices over F3), PERM5 (120 permutations); held-out TERN5 (243 ternary words; *near*: word vocabulary like
WORD8) and PART16 (914 partitions of n ≤ 16; *far*). 21,917 exact tasks from the frozen phase-1 generator, pools by
a new salt (search 40% folds A/B, select 20%, sealed 20%, fresh 20%: 4 in-family sets, 2 larger transfer sets).
PERM5 initially had two identical properties (order 3 ≡ exactly two fixed points = the 3-cycles); replaced by
"exactly one fixed point" before the freeze; a property-sanity test (no duplicate/complementary/constant columns,
axiom ≡ property) guards it. **Ladder fix:** `protected.gate2` records PENDING on select PASS; `protected.confirm2`
compares with the unchanged incumbent, promotes only on CONFIRMED, stores per-item fresh losses, and has a
`--replicate` mode. Phase-1 protected files and manifest untouched; phase 2 has its own `MANIFEST2.sha256`.
Training data: phase-1 search (p1) and phase-2 in-family search (p2); held-out families are evaluation-only.
Budgets: select 8, fresh 4 + 2 sets, 150 bursts; bars as phase 1 (burst 0.05/0.80, cross-fit 0.04/0.85, select
0.03/0.90). Incumbents R2 = T2 = P0. 32 tests pass. Commit adc6511.

**03:45 Phase-2 baselines (free pools; MLR / p@1).** R2:B (236 clusters) | T2 held-out (264 clusters) | TERN5 | PART16:
random 1.817 | 1.801 | 1.796 | 1.810; P0 1.228 | 1.232 | 1.234 | 1.230; zero-shot LLM + T6.4 1.205 | 1.127 |
1.154 | 1.110; C1 (phase-1 LoRA, never saw any phase-2 family) 0.974 | 1.055 | 1.063 | 1.050; **D1 (phase-1
distilled LoRA) 0.952 | 0.906 | 0.974 | 0.862**; K1 fit p2 fold A 0.175 | P0-level; **K2 fit p2 fold A 0.117** |
P0-level; K2 fit p1+p2 0.117. The phase-1 LLMs transfer to all six unseen families (D1: +0.33 on the held-out
families, +0.37 on the far one) — a much larger transfer signal on 2.6× more clusters than WORD8. Prompt fix
before this: subject nouns for the new families added (phase-1 prompts unchanged).

**03:38–03:41 Phase-2 bursts.** K201 (K2 fit p2 fold A → R2:B) 0.117 (+1.111 vs P0); mirror K201x (fit B → R2:A)
0.102 (+1.092) → cross-fit PASS. T201 (D1 fold-A adapter → T2) 1.059 (+0.173; TERN5 +0.131, PART16 +0.201);
T201x (fold-B adapter) 0.941 (+0.290; TERN5 +0.256, PART16 +0.313) → cross-fit PASS. (T201/T201x compute
69–71 s: overrun — the per-family subsets re-scored the same tasks; breakdowns are computed offline from now on.)
**03:41 PHASE-2 SELECT QUERIES 1–2: R2 K201f → PASS (pending); T2 B039f3 (D1) → PASS (pending).** Not promoted.
**03:43–03:44 confirm2 (fixed ladder: promotion only on CONFIRMED).**
R2 fresh set 0 (726 tasks, 59 clusters): K2p2 **0.082** / p@1 0.915 vs P0 1.177 (+1.095, q10 +1.046); K1p2 0.126;
negative (K2p2 on shuffled labels) 1.177 = P0 → **CONFIRMED, promoted K201f**.
T2 t-fresh set 0 (799 tasks, 59 clusters — 4× any phase-1 transfer set): D1 **0.976** vs P0 1.247 (+0.271, q10
+0.212); C1 1.123; zero-shot LLM + T6.4 1.089; negative (shuffled-label LoRA N1) 1.462 → **CONFIRMED, promoted
B039f3**.
**Post-hoc pairwise on the burned set (stored per-item losses; `tools/fresh_pairwise.py`; not acceptance tests).**
D1 vs untrained LLM: **+0.113** (Pr 0.989, q10 +0.050); far family PART16 **+0.158** (Pr 0.99), near TERN5 +0.026
(Pr 0.65). D1 vs C1: **+0.147** (Pr 1.00). Untrained LLM vs C1: +0.034 (Pr 0.72). Untrained LLM vs P0: +0.158
(TERN5 +0.265, PART16 +0.102). **Reading:** verification-conditioned training adds transferable skill to the LLM
when it is distilled from the certified statistical teacher (D1), most on the far family; plain ℓ_V fine-tuning
(C1) adds nothing over the base model's priors on these families; on the near (word) family the base model's
priors already carry most of the gain.

**03:45–03:57 C2 / family diversity (T2; search split; D1 recipe = ℓ_V + out-of-fold K2-teacher distillation).**
Teachers rebuilt out-of-fold over phase-1 + phase-2 in-family search (`src.teacher <fold> p12`, 4938/4950 tasks).

| arm (fold A) | steps | T2 t-search MLR |
|---|---|---|
| D1: 4 phase-1 families (T201) | 363 | 1.059 |
| D2: 8 families (D204) | 363 | 1.187 (−0.128: diversity hurts at fixed compute) |
| D1 continued (D1c4) | 763 | 1.021 |
| **D2 continued (D2c4)** | 763 | **0.970** (vs incumbent fold-A D1 +0.089, P>0 1.00 → burst bar PASS) |

Matched at 763 steps, 8 vs 4 families: **+0.052** (Pr 0.99, q10 +0.024) — far family PART16 **+0.102** (Pr 1.00),
near TERN5 −0.027 (Pr 0.20). Longer training matters most for the diverse model (D204 → D2c4: +0.217).
Reading: family diversity improves transfer to a *far* family once training is long enough; at fixed short
compute it hurts; the near (word) family is dominated by the base model's priors. (D204 / D1c4 / D2c4 compute
103 / 67 / 67 s: T2 + R2:B evaluation of unmerged-size sets — overrun; noted.)
Cross-fit of D2c4 launched 03:58 (8-segment mirror on fold B + 8-segment A+B adapter).

**04:00 R2 countermodel memory (CPU, search split).** K2p2 fit A → R2:B 0.117; + memory 0.044 (+0.073, q10 +0.064);
per family BOOL3 0.127→0.059, MAT2F3 0.134→0.042, PERM5 0.053→0.027, SET12 0.142→0.045 (small universes → stored
countermodels cover more of the realised profiles than in phase 1). **Pre-gate power check** (the proxy that
predicted phase 1's K3 FAIL): fit A + half of B (4403 tasks) → +0.042 (q10 +0.031); trend 2865 → 4403 tasks
extrapolates to ≈ +0.025 at the gate's ≈5700-task fit, below the 0.03 select bar. **Decision: not submitted**
(predicted FAIL; select budget preserved). Finding stands as a search-split result: memory is worth +0.07 at
2.9k tasks on these families and shrinks with data, as in phase 1.

**04:05 Cross-fit of D2c4 (8-family distilled LoRA) → FAIL.** Mirror (same 8-segment recipe on fold B) WORD-free
held-out T2 1.055: as run +0.004 vs D1 (P>0 0.57) → screen fail; **matched** comparison (vs D1 trained on fold B,
0.942): **−0.114** (Pr 0.00). The fold-A diversity advantage does not replicate on fold B. Also: D1's own transfer
differs by 0.12 between its two training folds (1.059 vs 0.942) — single-fold transfer comparisons are unreliable;
the cross-fit is essential on this track. **C2 family-diversity conclusion: not supported** (fold-A +0.052 matched
at 763 steps; fold-B −0.114). No select query spent.
**Erratum 2026-11-08 04:06 (src, not protected).** For eval sets without a fold (T, T2) the burst runner compared
every candidate with the incumbent version trained on fold A, also for mirrors trained on fold B. Fixed: the matched
version (same training fold as the candidate) is used and cached separately. Phase-1 T decisions unaffected (C1's
fold versions scored 1.119 vs 1.129 on WORD8); phase-2 D2c4 fails under either comparison.

**04:08–04:10 Phase-2 REPLICATIONS (confirm2 --replicate; independent fresh sets).**
T2 t-fresh set 1 (682 tasks, 54 clusters): D1 **0.958** vs P0 1.207 → +0.249 (q10 +0.171) → **REPLICATED**;
zero-shot LLM + T6.4 1.105; C1 1.107; shuffled-label N1 1.394. **Pre-registered secondary endpoint (declared in the
confirm2 purpose before scoring): D1 vs untrained LLM +0.148 (Pr 0.99, q10 +0.075)**; PART16 +0.167 (Pr 0.96),
TERN5 +0.124 (Pr 0.99). D1 vs C1 +0.150 (Pr 1.00). Together with set 0 (+0.113 post hoc): the distilled,
verification-conditioned LLM transfers to unseen families beyond the base model's priors — C2 supported with
54–59 clusters per fresh set (phase 1: 13–23).
R2 fresh set 1 (640 tasks, 54 clusters): K2p2 **0.071** vs P0 1.172 → +1.100 → **REPLICATED**; K1p2 0.111;
shuffled-label control = P0.
Phase-2 budgets: select 2/8 used; fresh: R2 sets 0–1 used (2 left), T2 sets 0–1 used (none left).


---------------------------------------------------------------------
# PHASE 3 — SERENDIPITOUS DISCOVERY (pre-registered, falsifiable); then paper v2

**04:20 Reload + plan.** Re-read blueprint, specification, PAPER_DIGEST, state.json, SESSION_REPORT, README, NOTEBOOK tail.
`lab/PHASE3_PLAN.md` written (pre-freeze; memory pointer `phase3-plan.md`).
**04:30–05:26 Setup.** Installs (allowed before the loop): z3-solver 5.3.3, matplotlib 3.11.2; Qwen3-4B downloaded
(7.5 GB). Qwen3-8B not attempted (LoRA training would not fit the 22 GB VRAM cap — conservative choice). Keep-awake on.
Protected layer `protected/phase3/`: algebra3 (exhaustive classes up to isomorphism; counts equal OEIS: SG 1,5,24,188,1915;
CSG 1,3,12,58,325; MON 1,2,7,35,228; BAND 1,3,10,46,251; QG 1,1,5,35,1411; LOOP 1,1,1,2,6,109; QND 1,1,3,7,22,73;
AFF n² tables for n = 2..12), laws3 (grammar G3, canonical form, exact evaluator), facts3.json (45 frozen facts),
check3 ((ii)–(iv) with checked certificates; Z3 witnesses re-checked exactly), tasks3 (pool, truth tables, corpus,
tasks, splits, guards), rules3 (D8.1 rule engine + utility), pipeline3, lean3, run3, gate3, confirm3, decide3, lift3,
make_sealed3 (human only), test_protected3.
Held-out task universe (non-sealed): AFF 3,176 tasks / 397 clusters, QND 808 / 101, LOOP 288 / 36.
Fresh pair 1: W1 = 360 tasks (45 clusters), U1 = 376 tasks (47 clusters); pair 2: W2 392 (49), U2 312 (39).

**Pre-freeze refinements (logged before ANY phase-3 evaluation data or system output; reasons):**
(a) QND (quandles; Mathlib `Quandle`) added as a third held-out family: LOOP alone has only 36 non-sealed clusters
    (order 7 is infeasible to enumerate).
(b) Novelty KB_K = applicable corpus laws ∪ ALL frozen facts valid in K, jointly (stricter than the plan's
    single-fact test (iv)(b)). Consequence, accepted: for QND the valid facts include the quandle axioms, so finite
    KB models are quandles and no QND-valid law can be certified novel (conservative).
(c) Criterion (i) excludes all of POOL3 (every task law of every split) — no sealed task is needed to check it.
(d) Training corpus = laws of the mining slice M3 (EQ ≤ 4 ops ∪ IMP ≤ 3 ops; 9,669 laws) certified in each
    training class (SG 8, CSG 45, MON 8, BAND 336, QG 4); the pool-only corpus was nearly empty (SG 0, MON 0).
(e) Rule engine: 1 step (the plan allowed ≤ 2).
(f) **ERRATUM (design review 05:35).** The first rules3 draft PROMOTED menu candidates H with H ⊢_rule Q. Those are
    exactly the R3 violators (H alone gives Q ⇒ not a repair), so no rule could ever help and criterion (v) was
    unattainable by construction. Replaced by sound REFUTATION: rule-refuted candidates move to the end; a certified
    repair can never be refuted (asserted on every task; test_rules_sound_and_never_hurt).
(g) (v) = T9.3 net value V = Σ_t (rank_P0 − rank_rule) − D on U_K (kernel checks), useful iff the one-sided
    cluster-bootstrap LCB of V at α/m is > 0 (Bonferroni over the m (i)–(iv) records of the evaluation; bootstrap
    resolution B ≥ 20/(α/m), capped at 400k). This is the joint, stricter form of the plan's "LCB > 0 and net
    saving > 0".
(h) **SEALED-DATA INCIDENT.** Pre-freeze builds (05:12–05:26) wrote every held-out task INCLUDING the sealed pool into
    cache files (`cache/phase3/tasks3-*.json`). The files were deleted unread at 05:30; only per-pool COUNTS of sealed
    tasks appeared in a build log (AFF 480, QND 168, LOOP 48). The generator now skips sealed clusters before any task
    is built (non-sealed tasks byte-identical; asserted in `_all_tasks`); make_sealed3 (human only) is the sole caller
    that materialises them.
(i) Decision rules explicit (decide3): controls identified by spec role; the LLM controls must use the full
    system's base model; P1 replication must be a `--replicate` run of the same system; full system = the pair-1
    candidate.
(j) Ladder incumbent D3 = C-base on Qwen3-0.6B, prompt version p3v1.
**Tests:** 19/19 protected phase-3 tests pass (manifest test pending the freeze). The rule-soundness test caught a
misuse (private `_derives` applied to an IMP menu item) — test fixed to the public function; engine unchanged.

**Feasibility probe protocol (declared before running).** C-brute and C-rand on the FREE search split, to measure base
rates ((i)–(iv) records, (v) passes) and pipeline timing. The probe may expose bugs or performance problems; it will
NOT be used to change the (v) threshold, α, m, D or any P1–P3 bar.

**06:05–06:35 Feasibility probe (FREE search split; 12 clusters per class = 256 work tasks × 16 slots; U-search 1,064
tasks / 133 clusters).** `tools/run_search3.py`.
| control | proposals | (i)–(iv) records | not novel | yield (i)–(v) | rule-set gain (nats) | time |
|---|---|---|---|---|---|---|
| C-brute | 4,096 | 0 | 104 | 0 | 0 | 6 s |
| C-rand | 4,096 | 1 | 13 | 0 | 0 | — |
| C-stat | 4,096 | 28 (all LOOP; 4 also in other classes' corpora) | 389 | 0 | 0.0001 (1 task) | 14 s |
Oracle ceiling of ANY sound refutation rule set on U-search (all R3 violators refuted): 0.73 nats (AFF 0.63, QND 1.06,
LOOP 1.35); menu items that imply Q: 10,571 over 1,064 tasks, only 1,687 of them with EQ H and EQ Q.
**Refinement (k) (engine coverage, not a bar):** the EQ-only engine could reach at most 16% of the R3 violators,
which is why C-stat's 28 certified laws refuted nothing; one-step derivations now cover every shape (EQ H: Q = e' or
Q = (c → e'), weakening; IMP H: one step on the consequent or an EQ rewrite in the antecedent). A first version
compared two None keys for 0-operation consequents (e.g. `x = z`) and was caught by test_rules_sound_and_never_hurt
(derivation ⇒ semantic implication); fixed with an equation-level key. 19/19 tests pass. The probe numbers above did
not move any threshold (α, m, D, P1–P3 bars unchanged).
Reading: the base rates are low — exhaustive enumeration in size order meets IMP-3 laws first, none novel; recombined
corpus material yields LOOP identity-element laws. A positive result needs laws that refute many R3 violators.

**Erratum (clock).** Times written in rules3's docstring ("06:25"), PHASE3_PLAN §10 ("05:30–06:35", "probe 06:20") and
the two preceding NOTEBOOK entries were estimated, not read from the clock: the probe ran ≈ 05:50–05:58 and the
freeze commit cdac327 is 06:02:19 (authoritative). Frozen files are not edited for this.

**06:03–06:20 GPU state.** A smoke run of C-base (untrained Qwen3-0.6B) was far too slow; profiling: a forward of
128 × 215 tokens takes 8.6 s and a cached decode step for 128 sequences 0.8 s (≈ 25× slower than the hardware).
`nvidia-smi` under full load: P5, SM ≈ 0.9–1.3 GHz, memory clock 810 MHz (max 14,001), ≈ 33 W, SW power cap active —
a laptop power mode. System settings are not modified (rule); compute is planned around it: LoRA SFT ≈ 3.9 s/step
(0.6B, batch 16), generation stops at the first newline (the parsed first line is unchanged).

**06:20–06:30 Control baselines, FULL free search split (968 work tasks × 16 = 15,488 proposals each).**
| system | (i)–(iv) records | not novel | yield (i)–(v) | rule-set gain | time |
|---|---|---|---|---|---|
| S-obstr (countermodel-guided A → Q, training-class prior) | 0 | 115 | 0 | 0 | 9 s |
| C-stat | 33 (LOOP) | 587 | 0 | 0.0001 | 26 s |
| C-rand | 1 | 17 | 0 | 0 | 6 s |
| C-brute | 0 | 145 | 0 | 0 | 23 s |

**06:30 POWER ANALYSIS of criterion (v) (free U-search; analysis only, never training data).** For every R3-violator
pair (H, Q) of U-search with H an identity, every pointwise law H → Q′ (Q′ = Q, or consequent(Q) when Q is an
implication) under EVERY injective map of Q′'s variables into var(H) ∪ fresh (≤ 4 variables): 29,953 candidate laws
(AFF 19,562; QND 8,448; LOOP 1,943) → certified (i)–(iv): AFF 1, LOOP 5, QND 0 (142 not novel); none of the 6
changes any rank on U-search, even with the minimum cost D = 2 and no multiplicity correction
(`runs3/analysis/power_single_allmaps_usearch.json`). Shared-name variant: 2,207 candidates, 0 certified.
**Diagnosis.** R3 violations are STRUCTURE-level implications (∀H ⇒ ∀Q in K), while G3 implications are POINTWISE
(∀v̄ (H → Q)); the latter almost never hold (0.02%), and identities of the held-out classes that are not already in
the frozen fact KB are absent at the sizes searched. Hence, in this benchmark, a single law can essentially never be
"useful" in the frozen T9.3/D8.1 sense (the oracle ceiling of 0.73 nats is reachable only by structure-level
reasoning outside G3). **Consequence (stated before any gated or fresh data is touched):** P1 and P2 cannot be met by
any system; per the rules, infeasible bars are reported as failed, not moved. The protocol continues unchanged
(gate3 → confirm3 only on a gate PASS). The deep loop now answers the descriptive questions that remain informative
on the search split: which systems produce certified, novel-to-system (i)–(iv) laws (secondary metric Y_iv, never
an acceptance metric), Tier-A lifting of such laws beyond finite universes, transport (T7.4), the paraconsistent
ledger (D5.4–T5.6), adapter bank vs matched single LoRAs (T11.3), distillation and model size.

**06:32–06:38 Lifting beyond finite universes (descriptive; the 34 (i)–(iv) records of C-stat + C-rand on the full
search split).** Frozen harness `protected.phase3.lean3` (the P2 Tier-A instrument): **3/34 lifted** (AFF only).
Two defects of the FROZEN tactic portfolio, found from the Lean log (erratum; the frozen file is not edited, P2's
Tier-A count keeps the frozen portfolio — moot while there is no discovery):
 (1) AFF: Mathlib's `ring` falls back to `ring_nf` and does not fail when it cannot close the goal, so
     `first | ring | linear_combination h | …` stops at `ring` with an unsolved goal;
 (2) LOOP/QG: the portfolio cannot use the unique-solvability hypotheses (`∃!`), and `simp_all` likewise "succeeds"
     without closing goals.
Descriptive re-lift with `tools/lean_ext3.py` (same statements; `ring1` + linear_combination for AFF; for loops,
cancellation and identity facts derived inside the proof as iff-lemmas — `a*b = a*c ↔ b = c`, `b*a = c*a ↔ b = c`,
`a*b = a ↔ b = e`, `a*b = b ↔ a = e` — each branch required to close its goal): **34/34 lifted**, whole file
compiles (return code 0, 18.9 s), axioms ⊆ {propext, Classical.choice, Quot.sound}. So every certified law found so
far holds in ALL loops (any cardinality) resp. over EVERY commutative ring — the finite ⊨_n certificates lift.
Example: `x = x*y → (y*y)*z = z` in every loop (a right "local identity" is the identity).
Transport T7.4 (opposite operation, `tools/transport3.py`): 34/34 images certified (precision 1.0; LOOP and AFF are
closed under the opposite operation).

**06:47 Bank B1 trained** (Qwen3-0.6B; five rank-8 adapters SG/CSG/MON/BAND/QG, 67/56/41/43/93 steps ≈ 300 total,
batch 16, 3,964 SFT examples incl. 387 teacher-distilled; router: nearest centroid on base features, τ fitted by
cross-entropy = 500 (grid maximum), held-out routing accuracy 0.998 → effectively top-1 after the 0.1 rounding).
GPU chain started (`tools/chain3.ps1`): bursts B1, C-base; train + burst C-act (r16), C-tot (r40), C-shuf.

**06:50 Power analysis, identity channel** (`tools/power3_identities.py`, free U-search): for every R3-violator pair
and every alignment in which H and Q differ at exactly one subterm, the bridging identity H|p = Q|p: 588 bridges
(AFF 277, QND 203, LOOP 108) — **all are POOL3 laws** (≤ 3 operations), hence excluded by (i). With the implication
channel (6 certified of 29,953 targeted laws, no rank moved), **no law outside the pool can refute an R3 violation in
one step on U-search**: criterion (v) is unattainable by construction in this benchmark. Per the rules the P1/P2/P3
bars stay as frozen and are reported as failed; decide3 remains the formal record.

**06:47–07:30 GPU chain (bursts on the fixed search subset: first 10 clusters per class in hash order = 224 work
tasks × 16 slots; utility on all of U-search).**
- B1 burst crashed at once (06:47:42): PEFT module names cannot contain "." (`mix_QG1.0`). Fixed in src/discover3.py:
  top-1 routes use the adapter itself (exact), mixtures get dot-free names; route tags now recorded in provenance
  (`llm:<id>:<kind>:QG10`, `…:MON5+SG5`). Smoke test: LOOP prompts route to the QG adapter, AFF/QND prompts to
  mixtures (MON+SG, BAND+SG). B1 rerun queued (tools/chain3b.ps1).
- **Burst 1 — C-base (untrained Qwen3-0.6B, p3v1 prompts): Y = 0, Y_iv = 0**; parse rate 0.169; checked 75 distinct
  laws (72 invalid, 3 not novel); 1,022 s (over the 15-min burst cap: throttled GPU, logged deviation).
- C-act (single LoRA r = 16, 300 steps, same SFT data) trained in 1,156 s; its burst is running; C-tot and C-shuf
  follow. Symbolic references on the same subset (CPU): C-stat Y_iv 29, C-rand 1, C-brute 0, S-obstr 0; all Y = 0.

**07:24–08:07 Bursts 2–3 (T11.3 matched single LoRAs, same SFT data and steps as the bank).**
- Burst 2 — C-act (r = 16): Y = 0, Y_iv = 12 (all LOOP), parse rate 0.906, rule-set gain 0.0001, 660 s.
- Burst 3 — C-tot (r = 40): Y = 0, Y_iv = 12 (all LOOP), parse rate 0.919, rule-set gain 0, 669 s.
**08:10 Interim paired comparison** (`tools/compare3.py interim`, burst subset 224 tasks / 28 clusters, Y_iv with
95% cluster-bootstrap intervals; descriptive): C-base 0, C-act 12 [6, 12], C-tot 12 [6, 12], C-stat 29 [10, 26],
C-rand 1, C-brute 0. C-act − C-stat −9.8 [−16, −3]; C-act − C-rand +8.7 [6, 11]; C-act − C-tot −0.05 [−3, 2].
7 of C-act's 12 laws are corpus laws of some training class that also hold in LOOP (transfer of known material).
Reading: fine-tuning on certified artifacts turns an unparseable proposer (parse 0.17) into one that produces
certified LOOP laws, but the explicit statistical recombination of the same corpus finds more — the phase-1/2
pattern (explicit statistical proposers ≥ LLM in family) recurs.
RL smoke test (1 step) passed; RL config reduced to 30 steps (B = 4 prompts × G = 16) for the time budget.

**08:20 Counterfactual design analysis: a structure-level rule language** (`tools/structure3.py`, free U-search,
analysis only). Grant the engine EVERY structure-level implication (∀H ⇒ ∀Q) of the U-search menus as a certified rule
(read off the exact truth tables): AFF 3,993 / QND 1,621 / LOOP 411 violator pairs; 1,556 / 558 / 165 of them move a
rank, but each in at most 6 / 4 / 3 clusters (AFF has 105; most pairs help exactly one), and 0 pass the (v) test even
with D = 2, α = 0.05 and no multiplicity correction (20,000 bootstrap resamples). So the closure of criterion (v) is not
only semantic (pointwise vs structure-level) but statistical: the menus' headroom is spread over thousands of distinct
implications, each relevant to a handful of tasks; only rule SETS can capture it. Paper v2 updated accordingly.
**08:00–08:20 Paper v2:** all sections drafted (helper agent wrote sec16/sec17 from its 1,044 generated macros); full
offline build `tectonic -X compile -C`: 132 pages, 0 errors, 0 undefined references, 0 overfull boxes; numbers-vs-JSON
verifier 15/15. No PDF rasterizer is available offline (no poppler/Ghostscript/MuPDF; installs forbidden): visual
check via PNG previews of every figure plus log-based layout checks.

**08:07–08:43 Burst 4 — C-shuf (bank trained on targets shuffled across all examples): Y = 0, Y_iv = 12 (all LOOP),
parse 0.966, 695 s.** Same Y_iv as C-act and C-tot. Reading (descriptive, search split): the fine-tuned LLMs' yield of
certified laws does not depend on the task→target association — it is explained by having learned the marginal
distribution of corpus-like law shapes (implications with an "element-pinning" antecedent such as x = y*x, which in a
loop force the identity). Training on certified artifacts teaches the FORMAT and the law distribution, not
task-conditional discovery. **Surprise** (`tools/surprise3.py`, 200,000 C-stat samples per class pool): 46 directly
found laws so far; of the 13 found by LLM systems, 1 was never produced by the statistical generator.
chain3 finished 08:43; chain3b (B1 rerun, B1-dual, ledger) started.

**08:43–08:55 Burst 5 — B1, the pre-registered full system (routed bank D11.1): Y = 0, Y_iv = 0**, parse 0.945, 662 s.
The matched single LoRAs (C-act r16, C-tot r40) and even the label-shuffled bank give Y_iv = 12. Diagnosis from the
provenance route tags: LOOP prompts route to the QG adapter (τ = 500, effectively top-1), which reproduces QG-type laws
(cancellation consequences) — valid in loops but NOT novel, because KB_LOOP contains the QG corpus and the cancellation
facts (CertNovel correctly discounts knowledge of the containing class); the class-generic models instead carry BAND/CSG
corpus shapes (element-pinning antecedents) into LOOP, where they become identity-element laws that are novel to the
system. So, on the search split, the bank is WORSE than both T11.3 matched controls (descriptive). Hypothesis for the
next burst (routing ablation, inserted before the gate in chain c): the same bank with an equal mixture of all five
adapters (no routing) recovers the single-LoRA yield. Gate candidate unchanged (the pre-registered full system B1);
the gate's outcome is independent of the choice (Y = 0 for every system).

**08:58 Correction to the B1 diagnosis (checked in provenance + certified records):** LOOP prompts route to the QG
adapter in 1,016 of 1,024 proposals; B1 produced NO LOOP record at all — the QG adapter emits the small QG-corpus laws
(cancellation implications with <= 2 operations), which are POOL3 laws and are excluded by (i) before any check (not
"valid but not novel" as written above). AFF/QND prompts route to mixtures (BAND+SG, MON+SG, QG+BAND): 319 AFF and 211
QND records invalid, 136 QND not novel, 30 reducible, 9 trivial. Mechanism unchanged in substance: routing to the
nearest training class reproduces that class's (small) knowledge instead of carrying shapes across classes.
**09:06 Burst 6 — B1-dual (8 slots bank + 8 slots opposite-operation duals of the same proposals): Y_iv = 0** (follows
from B1 = 0), 681 s. Transport cannot create yield from a proposer whose own laws are all excluded.
**09:08–09:31 Burst 7 — B1-uniform (routing ablation: the same five adapters mixed with equal weights, no routing):
Y = 0, Y_iv = 30 (all LOOP)**, parse 0.833, 1,326 s (slowed by a concurrent ledger job; over the burst cap, logged).
Hypothesis CONFIRMED: routing to the nearest training class caused B1's zero yield. Against the T11.3 matched controls
(same data, same total steps): uniform bank 30 vs C-tot (r40 = the bank's total rank) 12 vs C-act (r16) 12 — on this
search subset a uniform mixture of class experts beats a single adapter of equal total rank (descriptive; the
comparison with intervals is in compare_final). Still Y = 0: no law meets (v).
**09:12–09:25 Paraconsistent evidence ledger (D5.4–T5.6; `src/ledger3.py`).** Sources: base model + the five B1
adapters, yes/no logit difference on 1,500 held-out-class laws (C-stat full-search records + a random invalid sample).
Absolute evidence (θ = 1): every source supports every law → 1,500 × T (49% valid). Standardised per source (θ = 0.5):
T 514 / F 253 / B 709 / N 24 — massively contradictory — and anti-informative (valid: F 0.71 > B 0.47 > T 0.40).
Certificate-only ledger: accepts exactly the 33 certified laws, 0 invalid, under both rules; classical any-support
would accept 1,223 (685 invalid), majority 834 (525 invalid). Soundness-by-certificate observed on real contradictory
model evidence.
Decision: after chain c, a SECOND formal gate query with the refined full system B1-uniform (best search-split
configuration), so the ladder is exercised on both the pre-registered and the refined full system; Y = 0 makes FAIL
the expected outcome for both.

**09:30–10:29 GATE QUERY 1 (protected.phase3.gate3): candidate = the pre-registered full system B1 (routed bank),
incumbent = C-base; W-select (480 tasks) / U-select; reason logged. Verdict: FAIL** (printed: FAIL; select budget
remaining 7/8). No PENDING candidate, so confirm3 cannot run in confirm mode; fresh pairs W1/U1 and W2/U2 stay unused.
**10:30 RL crashed (CUDA OOM):** the loss materialised full-vocabulary logits (151,936) for every position of 64
sequences (~11 GB fp32). Fixed in src/rl3.py: LM head applied to generated positions only, micro-batches of 16 with
gradient accumulation; smoke test passed (1 step, 29 s). RL rerun queued in tools/chain3d.ps1 after chain c, followed
by GATE QUERY 2 (refined full system B1-uniform) and the finalisation pass (tools/finalize3.ps1).
**10:30–11:04 Burst 8 — S-1.7B (Qwen3-1.7B, single LoRA r16, 150 steps, same SFT data; trained 1,207 s, loss
1.16 → 0.31, peak 9.7 GB): Y = 0, Y_iv = 20 (all LOOP)**, parse 0.90, 823 s — more than the 0.6B single LoRAs (12)
with half the steps (model-size direction; descriptive). chain c ended 11:04; chain d (RL rerun, gate 2, finalize)
started.
**11:04–11:23 Burst 9 — RL1 (group-baseline REINFORCE from C-act on TRAINING-class tasks; 30 steps × 4 prompts × 16
samples = 1,920 verifier-scored samples, ~10 min; reward 1 certified / 0.3 valid-not-novel / 0.1 parsed-invalid or pool
/ −0.1 unparsed): Y = 0, Y_iv = 3 (LOOP)**, parse 0.996, 488 s. Mean reward 0.12 (first 5 steps) → 0.20 (last 5);
0 certified samples during training. NEGATIVE: with no novelty signal at this budget, the shaped reward for valid-but-
known laws pulled the model toward known laws and cut the held-out yield from 12 (its SFT start) to 3 — the RL
direction is retired. Gate query 2 (B1-uniform) started 11:22.
**11:22–12:15 GATE QUERY 2: candidate = refined full system B1-uniform (same bank, equal mixture, the best
LLM system on the search split), incumbent = C-base; W-select/U-select. Verdict: FAIL** (select budget remaining 6/8).
**12:15–12:17 Finalisation (tools/finalize3.ps1):** final comparison of 13 systems on the burst subset
(runs3/analysis/compare_final.json); transport of all 73 certified (i)–(iv) records: 73/73 images certified; Lean:
frozen portfolio 3/73, corrected portfolio 73/73 (all certified laws hold in every loop / over every commutative
ring); surprise (C-stat 200k draws + untrained-LLM log-likelihood); artifacts regenerated; SESSION_REPORT_PHASE3.md
generated; numbers-vs-JSON 15/15; paper built.

## PHASE 3 — DECISIONS (12:40)
- decide3 (frozen): P1 INCONCLUSIVE, P2 INCONCLUSIVE, P3 INCONCLUSIVE — the ladder never reached fresh data (2 gate
  queries, both FAIL; fresh pairs W1/U1, W2/U2 unused, available for future work; sealed pools untouched).
- Under the pre-registered rule "an infeasible bar is reported as failed": **P1, P2, P3 FAILED.** No discovery meeting
  (i)–(v) in any run of any system; power analysis (06:30, 06:50, 08:20) shows (v) unattainable in this benchmark:
  pointwise rules cannot express the structure-level implications that menus contain, and even structure-level rules
  each matter on ≤ 6 clusters, none useful at D = 2.
- Descriptive (search split, [M*]): fine-tuned LLMs produce certified novel-to-system laws (0 → 12), labels do not
  matter (shuffled 12), routing destroys yield (routed bank 0) and a uniform mixture maximises it (30 > matched C-tot 12),
  the statistical recombiner is as good (29), 1.7B > 0.6B (20 vs 12), RL with sparse novelty reward hurts (3).
- Certificate-only paraconsistent ledger sound under contradictory evidence (709 B labels; 0 invalid accepted vs 685 for
  any-support). Transport 73/73. Lean 73/73 (corrected portfolio).
- Paper v2: ../paper_v2/mathematical_discovery_v2.pdf (136 pages, offline build, 0 errors / 0 undefined references /
  0 overfull boxes; SHA-256 A7E7EAA7…BA03); original PDF and latex/ untouched (SHA-256 2E7357A4…6936 unchanged).
**12:20–12:28 GPU power cap resolved (after the user's changes; no system setting was changed by the agent).**
The user set the Windows power mode to Best performance (verified: AC overlay ded574b5-…c238 = Best performance) and
NVIDIA "Prefer maximum performance"; machine = ASUS ROG Zephyrus G16 GU605CX on AC, G-Helper running (mode Turbo on AC,
Silent on battery; GPU mode Standard; custom power limits stored but not auto-applied). Read-only load test
(tools/gpu_preflight.py + a matmul/forward benchmark): under load the GPU now draws 174.4 W of its 175 W limit at
~2.1 GHz (phase 3 ran at P5, ~33 W, memory 810 MHz), bf16 matmul 84 TFLOP/s, and the Qwen3-0.6B forward pass that
took 8.6 s while capped takes 0.80 s (10.8x). Temperatures <= 78 C, no thermal slowdown; "SW power cap active" now
means the 175 W TGP ceiling. Safeguard: every future GPU chain runs `python -m tools.gpu_preflight` first and stops on a
non-zero exit (CAPPED); results land in runs3/analysis/gpu_preflight_*.json. Phase-3 timings stand as recorded (they
were measured under the cap and are reported as such).

**12:30–12:40 "Half-speed GeForce" check (no system changes; runs3/analysis/accumulate_modes_qwen06b.json).** The user
asked to apply a GitHub "fix" for consumer GPUs being capped to half speed vs workstation cards. Measured: tensor-core
GEMMs (8192^3) with FP32 accumulation run at the GeForce half rate — bf16 82.4, fp16 83.6 TFLOP/s — while fp16 with FP16
accumulation (torch.backends.cuda.matmul.allow_fp16_accumulation) reaches 131.8 TFLOP/s (1.6x; power-limited at 175 W,
not 2x). Max relative error vs fp64: bf16 3.7e-3, fp16/fp32-acc 4.5e-4, fp16/fp16-acc 2.4e-3. On Qwen3-0.6B the gain
shrinks to 5–12% end to end (prefill 0.662 → 0.633 s; training fwd+bwd 0.237 → 0.213 s; greedy decode 1.69 → 1.51 s);
accuracy vs an fp32 reference on 64 real prompts: top-1 agreement bf16 0.983, fp16/fp16-acc 0.992, fp16/fp32-acc
0.997; no non-finite logits. Full-rate FP32 accumulation ("workstation performance") is a product/firmware feature of
professional SKUs; no driver patch or firmware flash was attempted (prohibited system modification; untrusted
executables; brick risk). Versus last night's capped run the clean prefill measurement is 8.6 s → 0.66 s (13x, bf16).
## Phase 4 — one useful serendipitous discovery by the LoRA proposer (PHASE4_PLAN.md)

**12:45–13:10 Set-up.** User (12:45): "push harshly for trying to get the LLM to make at least 1 useful, serendipitous
discovery ... vet it for legitimateness and novelty ... strongest model ... scale the experiment". Pre-registration
PHASE4_PLAN.md written 12:50, before any phase-4 data. 12:48 chain4a: gpu_preflight OK, then Qwen3-4B LoRA adapters
S-4B-r32 and B-4B on the phase-3 SFT data (training classes only). 12:49–12:59 target pools, first build
(LOOP 519/196/186/178, AFF 36/18/12/17 for T-search/T-select/T1/T2; quotas 600/300/300/300 and 200/100/100/100).
KB sizes (free, training-side): LOOP 6 laws (cancellation), AFF 3 (mediality + 2 facts), QND 11.
Pre-freeze refinements (before any (v4) evaluation; bars, quotas, engine bounds unchanged):
(r1) ~13:00 draw budget per worker raised (LOOP 0.6M -> 1.2M, AFF 1.5M -> 6M): quotas were unmet. Rebuild 13:00:50–
13:09:49 (539 s): LOOP 600/298/273/276, AFF 79/35/25/35 (AFF-valid random laws are very rare; no further raise).
Clock erratum: the comment in targets4.py says "13:05"; the edit was ~13:00. The first-build cache was deleted unread.
(r2) ~13:00 engine4: unbound variables now range over ground terms sorted smallest-first in diagonal order (_diag), at
most FREE_CAP = 64 completions; the lexicographic product starved all but the first variable. Design change, made
before the pilot.
(r3) test_protected4: the class-soundness test now also uses substitution instances of KB rules and one-swap
perturbations (random laws are almost never valid in LOOP, so the first version derived nothing; engine unchanged).
(r4) run4: summary field reserved_parsed counted all parsed proposals; fixed.
**13:05 GPU power cap is back** (nvidia-smi: P5, enforced limit 33 W of 175 W, "SW power cap" active; on AC, battery
100 %, power plan Balanced, G-Helper running). Not changed by the agent; the user is told in chat. Training continues at
reduced speed.
**13:10 Pilot (PHASE4_PLAN §6) started:** tools/pilot4.py — (v4) of the 73 phase-3 search-split laws on T-search.
**13:10–13:13 Pilot result (runs4/analysis/pilot4.json; free data; sets no threshold).** (v4) of the 73 phase-3
search-split (i)–(iv) laws on T-search, m = 73 (alpha/m = 6.8e-4), D = 64·|W-search_K|/n_K + 2.
LOOP: N = 600, KB = 6, E(KB) alone derives 89/600; 68 LOOP laws, **10 useful** — attainable for some laws, not for all.
Best: x = x*y -> (x*y)*z = x*(y*z) newly explains 121/600 (LCB 0.152); x = x*y -> z*(z*y) = z*z 94/600 (LCB 0.113);
eight laws with antecedent x = y*x explain 27–31/600 (LCB 0.0225–0.0273); 13 laws explain 20–23 (not useful).
AFF: N = 79, KB = 3, E(KB) derives 25/79; 5 laws, 0 useful (best x*x = x*y -> z*x = z*y 9/79, LCB 0.031, but
D = 64·744/5 + 2 = 9525 gives horizon 3.1e5 > 10,000: AFF's slots per certified law are the binding cost).
Engine timing: baseline 0.5 s per 600 targets (12 processes), 0.2–12.5 s per lemma. Of the 10 useful laws 5 are in the
reserved half (found in phase 3 by B1-uniform, C-act, C-tot, S-1.7B and C-stat); the textbook local-identity laws
(x = x*y -> y*z = z, ...) are all POOL3 task laws, hence excluded from (i).
Tests: protected/phase4/test_protected4.py 15/15 (without the manifest test); phase-3 hygiene and MANIFEST3 still pass.
**13:15–13:23 GPU cap diagnosis and fixes.** 13:19 read-only preflight: CAPPED (P5, median SM 375 MHz, 15.4 TFLOP/s
bf16, enforced limit 33 W on AC; Windows overlay still Best performance). Independently, the 4B SFT process (agent's
own, started 12:48) used 23.6 GB dedicated + 6.8 GB SHARED GPU memory: full-vocabulary fp32 logits over every prompt
position spilled into system memory. The agent stopped its own chain4a (no output had been written) and added
micro-batching with the LM head applied to target positions only to src/train3.py (`micro_batch`, same token-mean
cross-entropy; cfg3/S-4B-r32.json and B-4B.json: micro_batch 4). The user then reported the cause of the cap (the PC
was set to sleep after 15 min idle) and fixed it; preflight after the fix: OK (175 W limit, 2077 MHz, 84.5 TFLOP/s).
No system setting was changed by the agent.
**13:17–13:20 Control bursts on the free split** (k = 64; W-search LOOP 64 + QND 160 + AFF 80 tasks; T-search; --shadow
= non-reserved laws, descriptive): C-stat4 Y = 6 (Y_iv LOOP 45, AFF 2); C-rand4 Y = 0 (Y_iv LOOP 3); C-brute4 Y = 8
(Y_iv LOOP 20; best x = y*x -> (y*y)*z = z newly explains 110/600). Controls are strong: the secondary Y4 claim will
be hard; the primary D4 only asks for >= 1 LoRA discovery on each fresh pair.
**13:23 chain4a restarted** (preflight, S-4B-r32, B-4B; micro_batch 4).
**13:29 Candidate-side prep.** src/discover3: prompt_version p4v1 = p3v1 texts unchanged + kind "lemma" (generic: a law that "would help to derive many other laws" of the class, >= 3 occurrences of *; no law family suggested); byclass systems; specs4/ (C-base-4B-L, S-4B-r32-L, B-4B-uni-L: LLM on LOOP tasks only — the pilot shows (v4) is attainable only in LOOP, and fewer records in other classes keep alpha/m larger); tools/vet4 validated on a control law (independent re-check over 9,474 normalised loops of order <= 6; Lean Tier A lifted). chain4b (bursts) waits for chain4a.
**13:36 chain4b started** (waits for the S-4B-r32 adapter; overlaps the B-4B training: LOOP specs cap 64 sequences per generate call; the frozen incumbent spec runs last, alone). Bursts: C-base-4B-L, S-4B-r32-L (with --shadow), then B-4B-uni-L, then the incumbent C-base-4B on all of W-search (gate rehearsal, tools/rehearse4). src/discover3 gained an optional "oversample" (draw m*n, keep the first n distinct parsed laws; no checker) — not used yet.
**13:40–13:59 First 4B bursts (free split, LOOP tasks only, k = 64, overlapping the B-4B training).**
S-4B-r32 trained 13:23–13:40 (400 steps, 952 s, loss 0.89 -> 0.28, peak 9.0 GB, no spill).
C-base-4B-L (untrained Qwen3-4B, fp16acc): 4096 proposals, parse 0.428, Y = 0, Y_iv = 1 (617 s, GPU shared).
S-4B-r32-L (4B + single LoRA): parse 0.831, Y_iv = 19 (LOOP), **Y = 4 useful reserved discoveries**:
x = y*x -> x = y*(x*y) (31/600, LCB 0.0298, 11 finders, 4 clusters); x = y*x -> x = y*((y*x)*y) (31/600, 2 clusters);
x = y*x -> (y*y)*x = x (27/600, LCB 0.0248, 204 finders, all 8 LOOP clusters); x = y*x -> x = y*(y*(x*y)) (25/600).
Mostly two-variable laws; the strong lemmas of the controls have a free third variable in the conclusion.
**14:05 Power check (tools/power4.py; T-search subsampled to N = 273, m = 8, alpha/m = 0.00625, needs >= 13):**
P(useful on a fresh pool) = 0.45 / 0.72 / 0.72 / 0.32 for the four LoRA discoveries vs 1.00 / 1.00 / 0.99 for the
control laws x = y*x -> (y*y)*z = z (110/600), x = x*y -> z = z*(y*y) (94), x = y*x -> y*z = z*y (44).
Decision: no gate query yet; first try generic decoding/prompt variants on the free split (chain4c: p4v1 observe+lemma,
lemma only, distinct oversampling x2).
**14:05–14:12 B-4B-uni-L burst** (bank trained 13:40–14:05; router acc 0.996): parse 0.931, Y_iv 29, **Y = 4**
(x = y*x -> x = y*(x*y) 31/600 with 57 finders in all 8 LOOP clusters; x = y*x -> (y*y)*x = x 27/600, 87 finders, 8
clusters; two more single-cluster laws) — the same two-variable family as S-4B-r32-L, more robustly re-proposed.
**14:12–15:07 Incumbent rehearsal burst (C-base-4B on all 968 W-search tasks) stopped by the agent after 53 min**
(GPU thermally throttled: 87–88 C, "SW thermal slowdown" active, SM 0.5–1.0 GHz at times; no output written). Not
needed: the incumbent's LOOP behaviour is that of C-base-4B-L (Y = 0) and its AFF/QND records only raise its own m.
**15:08–15:20 Generation throughput.** HF generate with num_return_sequences re-prefills every prompt per sample:
~15 seq/s for Qwen3-4B regardless of batch (compute-bound; prefill 64 x 215 tokens = 1.7 s). HF's effective warpers for
our arguments were measured: Temperature(0.9) -> TopP(0.95), no top-k. New src/discover3._generate_fast (default for
fp16acc specs; "fastgen": false restores HF): prefill once per prompt, KV cache shared by its n samples
(DynamicCache.batch_repeat_interleave), same warper chain in float32, stop at a newline-containing token or EOS.
Check (4 LOOP prompts x 256 samples, same seeds): parse rates and distinct-law counts equal, chi-square p >= 0.996 on all
4 prompts (the shared seeds reproduce HF's samples almost exactly); 57.6 vs 19.3 seq/s; 128 sequences per call is the
fastest stable setting (~53 seq/s; 192 per call collapses to 1.4 seq/s). No phase-4 gate/confirm has run, so only the
random stream of phase-4 specs changes, not their sampling distribution.
**15:21 Free-split gate rehearsal** (tools/rehearse4; incumbent proxy C-base-4B-L, Y = 0; 121 W-search clusters):
S-4B-r32-L mean 3.49, Pr[>0] 1.00; B-4B-uni-L 3.49, 1.00; C-stat4 4.49, 0.99; C-brute4 5.09, 0.87 (single-finder
laws). The real gate has ~3 LOOP clusters and N = 298 targets, where these marginal lemmas are fragile (power check).
**15:23 chain4c** (fast generation): S-4B-r32-L-p4ol, -p4l, -o2, B-4B-uni-L-p4ol on the free split.
**15:24–15:27 S-4B-r32-L-p4ol** (p4v1: observe + generic "lemma" kind): parse 0.974, Y_iv 16, **Y = 0**. The lemma kind
mostly returns KB cancellation laws and semigroup laws invalid in loops; x = y*x -> (y*y)*x = x (27/600, 312 finders)
misses the break-even horizon with n_LOOP = 16 (D = 258, horizon 10,157 > 10,000). Negative result for the lemma prompt.
**15:27–15:36 lemma-only burst stopped**: the process spilled 10.9 GB into shared memory (previous call's KV cache still
alive during the next prefill). Fix in _generate_fast: free the call's tensors, empty the allocator cache when
reservation passes 70 % of VRAM; check: reservation stable at ~8.2 GB over 20 calls (lemma prompts ~18 seq/s: their
outputs rarely stop early).
**15:40 Free-split analyses.** (a) Three-variable implications are frequent in 4B proposals (S-4B-r32-L 1439/4096) but
almost all are KB cancellation laws or invalid; 1 certified per system: the strong lemma family of the controls
(x = y*x -> (y*y)*z = z, ...) is not produced. (b) tools/gatesim4 (simulated W-select: c LOOP clusters of 45, 298
targets, gate rule and bootstrap exact; incumbent Y = 0): P(PASS) for c = 2/3/4 LOOP clusters — S-4B-r32-L 0.00/0.53/
0.65, B-4B-uni-L 0.003/0.59/0.52, C-stat4 0.00/0.08/0.24. With 2 LOOP clusters no LOOP-only system can pass
(Pr[>0] <= 0.87 < 0.90) — a structural property of the pre-registered rule, stated before any gate query.
(c) Thinking mode (chat template, Qwen3-4B with/without LoRA, 2 tasks x 6 samples, 1200 tokens): every sample ran out
of tokens while hand-checking the countermodel table; no law produced; ~55 s per 6 samples — not viable (negative).
**15:47 chain4c**: S-4B-r32-L-o2, B-4B-uni-L-o2 (distinct oversampling x2), M-4B-sb-L (32 slots single LoRA + 32 slots bank).
**15:47–16:06 Last free-split variants.** S-4B-r32-L-o2 (distinct oversampling x2): parse 0.92, Y_iv 19, Y = 4
(x = y*x -> x = y*(x*y) now in 6/8 clusters); gatesim 0.00/0.54/0.68 (c = 2/3/4). B-4B-uni-L-o2: Y = 3, Y_iv 34 (more
records -> larger m), gatesim 0.00/0.35/0.35. M-4B-sb-L (32 single + 32 bank slots): Y = 2, gatesim 0.00/0.34/0.26.
**16:06–16:15 Generation memory/speed for the incumbent's long prompts.** AFF prompts with 12 x 12 tables (~700 tokens):
3.6 proposals/s at a 48k-token call (fragmented growing KV cache spills); 7.9/s at 24k; 9.2/s at 12k. _generate_fast now
chunks prompts by a token budget (default 40k KV positions; n samples x (longest prompt + 40)): LOOP calls unchanged
(128 sequences), the longest AFF prompts one per call. Distribution unchanged (only call boundaries / seeds).
**Candidate for gate query 1: S-4B-r32-L-o2** (Qwen3-4B + single LoRA trained on training classes only; LOOP tasks only;
p3v1 observe/imply; T 0.9, top-p 0.95; distinct oversampling x2; fp16acc). Reason: best simulated pass rate among the
LoRA systems; 4 useful reserved discoveries on the free split. Known risk: with <= 2 LOOP clusters in W-select no
LOOP-only system can pass; the discoveries are marginal (~5 % explained).
**16:22–16:47 Gate query 1 (protected.phase4.gate4): S-4B-r32-L-o2 -> FAIL** (budget 7/8 left). Only PASS/FAIL is
printed. Reading (descriptive, from the free-split gate simulator): P(PASS) was 0.00 / 0.54 / 0.68 for 2 / 3 / 4 LOOP
clusters in W-select; with a prior of ~0.43 / 0.22 / 0.35 for <= 2 / 3 / >= 4 LOOP clusters (W-select = 7.5 % of
clusters, W-search had 8 LOOP clusters at 20 %), the posterior after FAIL puts ~2/3 on "<= 2 LOOP clusters", where no
LOOP-only system can pass. The agent does not compute W-select's composition (that would read a gated pool's structure).
Pre-vetting (descriptive): x = y*x -> x = y*(x*y) and x = y*x -> (y*y)*x = x pass the independent re-check over all
9,474 normalised loops of order <= 6 and are proved in Lean 4 for ALL loops (runs4/vetting/pre_*.json); literature:
both are immediate consequences of the uniqueness of local identities in a loop (y*x = x = e*x forces y = e; Belousov's
local identities; Pflugfelder 1990) — mathematically elementary.
**16:49 Gate query 2 launched: B-4B-uni-L** (uniform mixture of the 5 training-class adapters, LOOP tasks only, p3v1; most certified records, two discoveries re-proposed in all 8 free LOOP clusters; gatesim 0.59 at 3 clusters).
**16:49–17:14 Gate query 2: B-4B-uni-L -> FAIL** (budget 6/8 left). Posterior (free-split gate simulator, prior as for query 1, failures treated as positively correlated): ~0.75–0.8 that W-select holds <= 2 LOOP clusters, where no LOOP-only system can pass (Pr[>0] <= 0.87). **Decision (17:19):** no further gate queries with near-duplicate LoRA candidates (expected pass rate <= ~0.1 each); the bar is not moved. Descriptive follow-up: Lean Tier A (all loops) of every certified LOOP law of the LoRA bursts, to separate loop theorems from small-loop phenomena.
**17:19–17:25 Close-out (descriptive analyses of the free split; decisions by protected.phase4.decide4).**
Lean Tier A (corrected LOOP portfolio, tools/lean_ext3 -> runs3/analysis/lean_ext_p4_lora_free.json): 69/69 certified
laws of the six LoRA bursts are proved for ALL loops (any cardinality) — none is a small-loop-only phenomenon.
Usefulness of the LoRA's useful reserved laws (tools/usefulness4 -> runs4/analysis/usefulness4.json; T-search, 600):
x = y*x -> x = y*(x*y) — 5 systems, 68 finder tasks, newly explains 31/600 (LCB 0.0287–0.0298, D 122–218, break-even
horizon 4,271–7,297 theorems; e.g. it lets the engine prove x = y*x -> x*y = y*x and x = y*x -> (y*x)*y = y*x);
x = y*x -> x = y*((y*x)*y) 31/600; x = y*x -> (x*y)*y = x*y 31/600; x = y*x -> (y*y)*x = x 27/600 (5 systems);
x = y*x -> (y*y)*x = y*(y*x) 27/600; x = y*x -> x = y*(y*(x*y)) 25/600.
Vetting (agent): valid (independent re-check over 9,474 normalised loops of order <= 6; Lean proof for all loops);
novelty: each is the two-step consequence "y*x = x = e*x forces y = e (unique right division), then substitute" — the
classical fact that a loop's local identities coincide with its identity (Belousov's local identities; Pflugfelder,
Quasigroups and Loops: Introduction, 1990). Label: REDISCOVERED (elementary; new only to this system's knowledge base,
which lacks the identity constant). Not new to mathematics.
Decisions: D4 INCONCLUSIVE (fresh pair 1 not run), Y4 INCONCLUSIVE. W1/W2, T1/T2 unused (still fresh).

## 2026-11-09 — PHASE 5 (night run; user AFK)

01:40 User: implement the deep-research report's suggestions (lab/Routes to legitimate serendipitous discovery.md,
route 1: the ETP/ALPS/Trace-Tree open tail of order-5+ "Austin" magma laws) and run all night for one non-trivial
serendipitous discovery not in the training data. Conservative choices (no questions while AFK): no downloads or
installs (every item in the report's table needs the user's explicit OK with filename/source/size; WSL2 is a Windows
feature change); the record is transcribed from public pages instead.
01:45-02:00 R0 read with web-fetch agents (pages only, nothing downloaded): ETP blueprint ch. 20 (Tables 20.1 10 Austin,
20.2 96 candidates, 20.3 24 unknown-finite), Trace-Tree v3 (Table 7: 32 certified = 28 new + 4 ALPS-known; 65 no
candidate, 3 memory limit; E17260/E28740 infinite models), ALPS (generator, judge, E12857/E33436 resolved), ETP v2
(E677=>E255 finite open; E1518 !=> E47 minimal size 15 is KNOWN, so not an O-entry). Transcription checked: all 130
laws parse with order 5; every listed dual pair is dual-equivalent (48+5+12 classes of size 2). Trace-Tree's Twee run
(18 counter-satisfiable classes on the 130 laws) = exactly the 16 known (10 Table 20.1 + ALPS pair + 4 ALPS-known)
+ E17260/E28740, so Twee settles none of the 62 open laws. O = 62 (V1a) + 22 (V1b) + 2 (V1c) + E677/E255 + E854/E10.
02:00-02:15 Engine: protected/phase5/{terms5,rewrite5,finite5,enum5,pools5,observe5,accept5,record5}. Unfailing
Knuth-Bendix completion (KBO/LPO, LR/RL lex; definitional constants for variable-disjoint equations); certificate =
ground-convergent system re-checked (orientation + all critical pairs joinable) with the law joinable. Reproduction
(no proposer, law alone): converges on 10/10 Table 20.1 and on the 4 ALPS-known Table-7 laws (1 constant each), on
none of the 28 Trace-Tree-new laws (as Twee); not on E12857/E33436 (Twee needs 55 rules). Not run again on C before K1.
02:10-02:14 Dev pools (tools/screen5): order 6 = 214 laws (FIN 75, TRIVIAL 80, MODEL 3, HARD 56); order 7 (extensions
of order-6 HARD+MODEL) = 2,182 (FIN 302, TRIVIAL 726, MODEL 34, HARD 1,120; HARD train 538 / search 295 / reserve 287).
Dev check (search split, 60 HARD laws, the 18 hints of order <= 2): 1/60 settled (hint x*x = y*y); 938/1080 hint runs
TOO_STRONG (collapse), 141 NONE. Order-3 hints (144) on 80 search HARD laws: running.
02:20 PHASE5_PLAN.md written (pre-registration: arms, k = 64, K1 rule, Stage 2, ledger opening rule, deviations).
K1 RULE (verbatim from PHASE5_PLAN §3, recorded before the ladder): K1 passes iff L2 settles more calibration laws than
the best non-LLM hint arm S* (S0 or S1, more rediscoveries; ties -> S1) AND the one-sided exact sign test on the
discordant calibration laws gives p <= 0.05; otherwise no confirmation pool is generated.
02:17 GPU preflight OK (full power).  ENVIRONMENT CHANGE: Windows Application Control now blocks native extensions in
the lab venv that loaded yesterday: regex (_regex.pyd), scipy (_linalg_pythran), z3 (libz3.dll) -> transformers and
peft no longer import.  torch, numpy, tokenizers, safetensors load.  No system/security setting was touched and no
blocked file is loaded or unblocked (the user should look at this: probably Smart App Control switched to enforcement).
Work-around inside the lab code only: src/qwen5.py = a pure-PyTorch Qwen3 decoder (RMSNorm, per-head q/k norm, RoPE
1e6, GQA, SwiGLU, tied embeddings) with the phase-4 shared-prefill sampler and a LoRA trainer (same recipe as
train3); lab/compat/regex.py (stdlib re stand-in) kept but no longer needed.  Sanity 02:24: "The capital of France is"
-> " Paris" (top-1), "7 times 8" -> " 56"; masked hint sampling 256 samples in 5.0 s = 51 seq/s (phase 4: 53).
02:27 Lean is blocked too (elan/lean.exe exit 0xC0E90002 = STATUS_SYSTEM_INTEGRITY_POLICY_VIOLATION): no Lean
certificates tonight; acceptance rests on rewrite5.check_convergent plus an independently written stdlib checker
(tools/indep_check5.py, written by a separate agent from a spec, not from our code).
02:30 Dev result (search split, 80 HARD laws x 144 hints of order <= 3, old limits): 2/80 settled (x*x = y*y at
rank 13; (x*y)*(y*z) = y at rank 114); 9,639 TOO_STRONG, 1,879 NONE; 1,146 s (1.4 CPU-s/proposal).
02:33 Limits tightened (dev, search split; before any freeze): max_rules 40, max_steps 400, max_matches 200k: both dev
settlements kept (steps 11, 15), 4,032 proposals in 130 s (3x cheaper).  The hint channel is narrow (~2-3 % of HARD
laws at k = 144); recorded as the expected regime before K1.
02:35 chain5a started: harvest on the TRAIN split (S1 k 64, S0 k 32, all proposals evaluated), then the SFT file.
02:45 chain5a crashed: RecursionError in a worker (Rewriter.nf recursed once per rewrite step; a long rewrite chain
exceeded the limit).  Stopped my own process tree (chain5a + its python children only).  Fix: root rewriting is
iterative, each top-level normalisation capped at 50,000 steps / depth 1,500 (RewriteLimit = failure, never
success); completion/check/joinability/O-check treat it as LIMIT/false.  Tests 10/10 (protected/phase5/
test_protected5.py: record consistency, Table 20.1 reproduction, checker rejects non-confluent systems,
associativity, TRIVIAL soundness vs exhaustive size-2/3 models, ledger sealing, hygiene, prompt firewall).
02:48 Independent checker (tools/indep_check5.py, stdlib only, written by a separate agent from a spec without reading
our code): agrees with rewrite5 on 40/40 certificates (20 certified systems accepted by both: the 10 Table 20.1 laws
and the 2 dev settlements under 2 orderings; 20 corrupted systems with one rule dropped rejected by both).  Flag
--allow-var-rhs = our semantics (a rule may have a variable right side, e.g. c0*x -> x).
02:47 chain5a restarted (clock times in this block corrected against the system clock at 02:48).
03:23 Harvest (TRAIN split, every proposal evaluated): S1 k 64: 6/538 order-7 HARD laws settled (837 s), 1/25 order 6;
S0 k 32: 4/538 (1,254 s), 1/25.  The hint channel settles ~1 % of HARD laws (cf. ALPS: 8 ATP configurations settle
2.8 % of their unresolved tier).  sft5 first stopped on its exclusion assertion (a convergent-system rule equivalent to
one of the 130 listed order-5 laws); changed to DROP such rows (count only, law not printed: 32 rows incl. duals),
final file re-asserted clean.  runs5/sft/sft5.json: 144 rows (82 hint rows, 62 rule rows), 52 distinct laws,
SHA-256 783df20cdb7e578a94856036ac7295a139567dd26d8be46d2854ce333086a5cc.
03:27 chain5b: specs (3 archive shots), L2 = Qwen3-4B LoRA r32 (300 steps, batch 16, pure PyTorch), L1 = tiny
character transformer from scratch (800 steps).  Exploration arms will be L2, S1, L0, L1 (S0 is the costliest arm
per proposal, 70 ms vs 32 ms wall, and is run in the K1 ladder only) -- decided now, before any calibration result.
03:38 Training done.  L2: 300 steps, 141 examples (rows of the shot law excluded), loss 0.97 -> 0.11, 667 s, peak 9.05
GB (pure PyTorch, bf16 base, fp32 LoRA r32 on q,k,v,o,gate,up,down).  L1: 4.79M parameters, 800 steps, 41 s, final
loss 0.059 (memorises its 144 rows).  Shots (first archive law by key, three distinct certified hints):
x = ((((y*(z*y))*(z*x))*x)*x)*z with hints x = x*(y*(x*y)) / x = y*((y*x)*x) / x = y*(x*y).
03:39 Smoke (4 search laws, 32 samples): parse rate L2 1.0 (6-7 distinct of 32: low diversity), L1 0.84-0.97 (2-8
distinct), L0 0.5-0.97 (12-16 distinct).
03:40 FREEZE: protected/phase5/MANIFEST5.sha256 (33 files: protected layer, proposers, burst/ladder/screen/sft/
train/open/indep-check/mkspecs tools, specs, SFT file, both trained artifacts, dev pools), manifest SHA-256
36b4413ec592ef6fdb8822274b6d0d3bd088d91b52a17c8c157cb47514246012; PHASE5_PLAN.md SHA-256 at freeze
a6d6a5063d2ae6e73b272568c1d04f37259d740aab3a757223e08d2e24f17423.  (A first manifest written 03:40:10 was superseded
20 s later because one test iterated specs5/shots.json as a dict; the test was fixed (10/10) and the layer re-frozen;
the first manifest is kept as MANIFEST5.sha256.v0.  Nothing had run against the frozen layer in between.)
03:41 chain5d: verify manifest -> K1 ladder (S0, S1, L0, L1, L2 on the 32 calibration laws, k 64) -> exploration.
03:43 K1 RESULT (runs5/ladder/k1.json): units are the 16 duality classes of the 32 laws (dual laws share a class key;
the burst runs one representative per class).  Settled classes: S0 2, S1 2, L0 2, L1 2, L2 2 -- in every arm the same
two classes, the ALPS-known pairs E19966/E26105 and E22619/E22634, which the shared base step (completion of the law
alone) already settles; hint settlements (S0 2, S1 1, L2 2) fall on those same classes.  None of the 14 Trace-Tree-new
classes is settled by any arm.  S* = S1 (tie), D = 0, D' = 0, sign-test p = 1.0 -> K1 TRIGGERED: no confirmation
pool; "the LoRA adds no search power here (at matched budget, on the calibration set)".  Diagnostics: parse rate L0
0.89 (35.4 distinct hints/law), L2 0.98 (9.3 distinct: low diversity), L1 0.08 (4.7 distinct: the from-scratch model
does not generalise from its order-6/7 training laws to order 5).  Checker calls: S1 992, S0 671, L0 585, L2 154, L1 77.
Per PHASE5_PLAN 4b the night continues with exploration rounds (descriptive; ledger sealed until the end).
03:44 Exploration round 1 pool (runs5/pools/explore_r1.json): 400 order-8 laws (salted sample of one-step extensions
of the dev order-7 HARD+MODEL laws): HARD 212, MODEL 2, TRIVIAL 95, rest FIN.
03:55 Round 1, L2: 2/212 HARD laws settled (hints are law-shaped variants, e.g. (x*((y*z)*y))*(x*x) = z), 13.5
distinct hints/law, parse 0.96, 487 s generation (27k samples) + 236 s acceptance.
04:21 Round 1 done (212 HARD order-8 laws, k 64): settled L2 2 (6,597 checker calls), S1 1 (19,431), L0 1 (16,997;
51 distinct hints/law), L1 1 (1,448; parse 0.32).  The S1 settlement is one of L2's two (different hint: x = y*(x*y));
L2's other one, (((x*x)*x)*y)*(x*((y*z)*(w*z))) = y, used an order-11 law-shaped hint outside S1's enumeration.
Descriptive only (K1 triggered).  Round 2 screening done 04:21.
04:59 Round 2 (290 HARD laws), L2: the frozen runner's worker pool stalled (one worker > 24 CPU-min on one law, the
others idle; pooled memo caches 21 GB of 31 GB RAM); at 05:00 the burst process ended without output or traceback
(its sealed O-check lines up to then are in the ledger; duplicates will be deduplicated at opening).  Stopped my own
chain tree (chain5d/chain5c/burst5 and their workers; two orphaned gpu_preflight children too).  New exploration-only
runner tools/burst5x.py: a fresh process per law (no cache growth) and a 240 s wall-clock timeout per law (recorded
as "timeout", unsettled); acceptance is the frozen code path (tools.burst5.accept_law -> accept5.run_proposal);
the frozen burst5 is unchanged and was used for every pre-registered run.  05:01 chain5c restarted detached
(rounds 2-5; finished outputs are skipped).
05:51 Round 2 done (290 HARD order-9 laws, k 64, burst5x): settled L0 4 (24,828 calls), L2 3 (11,536), S1 2
(26,367), L1 0 (416; parse low).  Timeouts (240 s): L2 2, S1 2, L0 2, L1 0.  Running totals (rounds 1-2, 502 laws):
L2 5, L0 5, S1 3, L1 1.  Round 3 started 05:51.  Plan: stop after round 3 (~06:40), then open the ledger.
06:46 Round 3 done (300 HARD order-10 laws): L0 3, L2 2, S1 1, L1 0; no timeouts.  Chain stopped at 06:46:27 (my
own tree; the round-4 screening had just started and was killed before writing its pool).  Exploration totals
(rounds 1-3, 802 HARD laws, k 64; tools/report5): settled L0 8 (4 unique to L0), L2 7 (3 unique), S1 4 (0 unique),
L1 1 (0 unique); checker calls L0 70,465, S1 75,059, L2 32,026, L1 4,359.
06:47 LEDGER OPENING (the one pre-registered opening, PHASE5_PLAN §5): protected/phase5/ledger5/o_hits.bin does not
exist -- the acceptor writes a line only when a structure satisfies an O-entry, so no certified structure produced
tonight (screening models, base completions, harvest, ladder, exploration) satisfied any of the 84 open laws, and no
finite magma met the E677/E255 or E854/E10 entries.  tools.open5 run for the record (below).
06:47:04 tools.open5: n_lines 0, n_hits 0 (runs5/oledger_opened.json).
06:47 Positive control / base rate of the serendipity channel on KNOWN laws (tools/known5 -> runs5/analysis/known5.json;
no O-entry involved): of 112 certified structures (base completions of pool laws, harvest, ladder, exploration), 43
satisfy at least one of the 44 laws with public answers -- every one of them the generator's own seed law (E28770 14,
E22818 21, E41082 3; the T-law extends that seed) or the calibration target itself (E26105 3, E22634 2).  Zero
structures satisfy a known law that is neither its seed nor its target; none satisfies any of the 28 Trace-Tree-new
laws.  So the channel works mechanically, and its hits so far are structural relatives only -- consistent with 0 hits
on O, whose laws are never seeds.  Observation: L0 often proposes the T-law's seed law itself as the hint (it shortens
the extension back to its parent), e.g. x = (((y*y)*y)*x)*(y*z) = E28770.
06:47:45 Second exploration block started (round 4 only, same runner); its structures go to the same ledger file
(empty at the first opening, so every line in it is post-opening); second opening at the end of the block.
08:04 Round 4 done (355 HARD order-11 laws): L0 1 (39,436 calls), S1 1 (36,171), L2 0 (18,263), L1 0 (919); one
240 s timeout each for L0, S1, L2.  SECOND LEDGER OPENING 08:04:35: o_hits.bin still does not exist -> n_lines 0,
n_hits 0.  Exploration totals rounds 1-4 (1,157 HARD laws, k 64): L0 9 (5 unique), L2 7 (3 unique), S1 5 (1 unique),
L1 1 (0); checker calls L0 109,901, S1 111,230, L2 50,289, L1 5,278.  Positive control re-run: 114 certified
structures, 45 hit a known law, every one its own seed (E28770 15, E22818 22, E41082 3) or calibration target
(E26105 3, E22634 2).  PHASE 5 CLOSED: no serendipitous settlement of any open record entry; K1 triggered.

## 2026-11-09 — PHASE 6 (user present: push to settle an open order-5 law; LoRA must be the discoverer)
09:00 User: Smart App Control turned off (z3, scipy, transformers, peft, Lean load again -- checked).  Push hard to
settle at least one of the 84 open laws; strongest reasonable model; "Be careful not to solve it yourself"; research
phase if failing.  PHASE6_PLAN.md written 09:05 (targets declared, firewall, attribution rule: LoRA credit only if
L2 finds it and L0 + symbolic controls at matched budget (and symbolic at 10x) do not).
09:01-09:04 Stage A (hint channel on the 42 open classes, k 256): S1 0/42, S0 0/42; LLM arms OOM (1,024 samples for
one prompt) -> qwen5.generate now splits a prompt's samples into budget-sized units; relaunched 09:20.
09:03-09:05 Qwen3-8B downloaded with the user's approval (huggingface.co/Qwen/Qwen3-8B, 16.4 GB, 122 s); runs in
qwen5 (15.3 GB VRAM; " Paris" top-1).
09:05-09:20 C3 integer channel (Presburger ops, z3 proof, Lean omega): positive controls proved (ETP's E1648 model);
S-GP 2,400 programs/law and Qwen3-8B FunSearch 480 samples/law on the 10 Table-20.1 Austin laws: no model (best
violation rate ~0.5).  Research agent (~09:33): no Presburger map Z^2 -> Z is injective, so integer models cannot meet
the joint-cancellation Austin laws need; the only family with results on these laws is Trace-Tree's clause models.
09:21-09:42 Deep completion (10-30x limits) on the 42 classes: 168/168 LIMIT (symbolic reach audit: no settlement).
09:34-09:46 C5 clause models (protected/phase6/clause6.py): sound case-analysis checker (functionality by premise
inversion; law by symbolic evaluation with case splits, unification + occurs check, premise feasibility to depth 2).
Bug caught ~09:44: check_F compared a clause with an un-renamed copy (clauses not normalised) and briefly passed bogus
full-mask programs; fixed (normalise first) -- after the fix only visible-output clauses pass.  Validation:
Trace-Tree's published clause for E4952 certified; mask search certifies 10/32 calibration laws (5/14 classes, the
same clauses as Trace-Tree Table 1) and 6/10 Table-20.1 laws; every certified program passes 300 random concrete
tests (the concrete test is a weak refuter: two uncertified programs also pass).
09:47 SYMBOLIC BASELINE S-mask (single-clause masks, law and dual, our checker) on the 84 open laws, 61 s:
CERTIFIED E5833 (x = y*(x*(y*((z*x)*y))), Table 20.2, open) with mask [0,1]:
S(z,x,w) & S(w,y,u) => C(y,<x,<y,u>>,x), and its dual E40070.  Credited to the SYMBOLIC engine (Trace-Tree's
method re-implemented), NOT to the LoRA.  Probably one of Trace-Tree's 3 "memory limit" laws (candidate found, Lean
compilation exceeded 2 GB) -- to be checked.  Vetting started: independent checker, adversarial concrete tests, record
re-check; status PROVISIONAL.  (Clock times in this phase-6 block were corrected at 09:53 from file timestamps.)
09:50 Symbolic generalisations (up to 20 per law/orientation) and greedy patching add nothing on the known laws (still
10/32 calibration, 6/10 Table 20.1): the checker's reasoning, not the program space, is the bottleneck -- the missed
Trace-Tree clauses need induction on tree size (an infinite descent of premise goals), which Trace-Tree's checker has.
09:52 Stage A LLM hint arms: A_L0 (Qwen3-4B) 0/42, A_L2 (phase-5 LoRA) 0/42 (21 distinct hints/law); A_L0_8B running.
10:05 Record check (web agent, public pages only): E5833/E40070 OPEN in every source (blueprint Table 20.2; Trace-Tree
v3 has no v4, names neither law, does not name its 3 memory-limit laws; Trace-Tree repo web UI; ALPS; web; Zulip archive
to Feb 2026 -- only Tsyrklevich 2024 listing it as "only trivial finite models, infinite unknown").  Side finding:
the Trace-Tree repo's ATP-baseline README says Twee proved E5834/E40037 force x = y (record6.RESOLVED_TRIVIAL_TWEE).
10:06 A_L0_8B (Qwen3-8B base, hint channel, k 256): 0/42 (207 distinct hints/law).  8B hint LoRA training (chain6b).
10:12 INDEPENDENT VERIFICATION of E5833 (separate agent, own code, did not read the lab): VALID.  Hand proof (r = y.q
and s = x.r are always free, t is exceptional with output x; C is functional since the output is left(b)); explicit
decision procedure by recursion on proper subtrees, checked against Kleene iteration on universes up to 862,118 trees
(0 mismatches); 415,541,159 law tests (exhaustive small trees + 16M adversarial with nested exceptions), 0 failures;
COMPLETE Lean 4 proof (core Lean 4.35.0, no Mathlib, no sorry/native_decide): theorem Tree.E5833 (x y z : Tree) :
x = op y (op x (op y (op (op z x) y))), axioms [propext, Quot.sound]; re-compiled by me ~10:12 (exit 0, 3 s).
Files: proofs/phase6/E5833/ (E5833Trace.lean sha256 8deb127f...).  RESULT: E5833 (and its dual E40070, by the opposite
magma) has a nontrivial infinite model; with the ETP's finite-triviality entry it is an Austin law.  ATTRIBUTION:
the symbolic arm S-mask (Trace-Tree's published mask method, re-implemented, with our checker) -- NOT the LoRA.
10:28 Research agent (induction): a refutation goal may be closed by a BACK-LINK to any ancestor goal of which it
contains an instance -- sound by well-founded induction on the multiset of least-fixed-point derivation ranks (Raw
removes an atom; a clause inversion replaces it by premises of strictly smaller rank; a satisfiable bud would give
the ancestor a satisfying instance of strictly smaller measure).  Re-derived and accepted; implemented in _possible.
10:31 Back-links alone changed nothing on calibration.  Diagnosis on Trace-Tree's published E5141 clause: an inner
exceptional choice's premises became impossible only after LATER choices bound more variables, but premises were
checked once, at the moment of the choice.  Fix: every branch carries the premises of all its exceptional choices and
re-checks them JOINTLY at each new choice (sound: they must all hold).  Result: Trace-Tree's published clauses for
E5141, E5295, E7755, E9345, E9384, E9680 now certified; mask search certifies 22/32 calibration laws (11/14 classes;
before: 10/32); every certified program passes the concrete test; negative controls still rejected.
10:35 S-mask v2 (improved checker) on the 84 open laws, 49 s: 10 laws certified = 5 classes: E5833/E40070,
E9603/E36514, E11205/E35100, E11280/E34778, E21714/E24200 (the last pair is Table 20.3: finite side unknown).
All SYMBOLIC credit.  Caution: Trace-Tree's search (stronger checker) reported "no candidate" for its 65 -- so either
its time/compile limits rejected valid masks, or our new reasoning is unsound.  10:36 four independent verification
agents launched (one per new class; own code, Lean attempt), as for E5833.
10:40 Clause training data (non-open laws only) regenerated with the improved checker: 225/593 laws certified, 402
rows (old checker: 175 laws, 295 rows).
10:43 Symbolic S-gen (masks of up to 40 generalisations per orientation) + S-patch (greedy 2-extra-clause patching) on
the 72 open laws S-mask v2 did not certify, 67 s: S-patch certified E5837/E40221 (Table 20.2 pair) with 2-clause
programs (a main mask clause + a patch clause with self-referential premises); S-gen 0.  SYMBOLIC credit; fifth
verification agent launched (E5837; its clause-2 text was corrected by message after a copy error in the prompt).
10:52 8B hint LoRA (L2h-8B, same 141 certified rows as the 4B L2): 300 steps in 2,051 s, loss 0.90 -> 0.11, peak
17.0 GB; A_L2_8B running on the 42 classes.  Queued (chain6c): L0c-8B clause arm on the open laws, then the clause
LoRA L2c-8B (certified masks + patches of non-open laws), then L2c-8B on the open laws and on calibration.
Clause-arm shots (archive, non-open): E25964, E20034, E28770 with their certified programs.
11:01 A_L2_8B (8B hint LoRA, k 256, 42 classes): 0/42 (764 calls, 14.3 distinct hints/law, parse 0.997).  The hint
channel is closed for this phase: 0/42 for every arm (S0, S1, L0-4B, L2-4B, L0-8B, L2-8B) and for deep completion.
10:55-11:06 INDEPENDENT VERIFICATION of the five newer classes (one agent each, own code, did not read the lab):
all VALID, each with a COMPLETE core-Lean-4.35.0 proof (no sorry / native_decide; re-compiled by me at 11:03-11:06,
exit 0, axioms propext / Classical.choice / Quot.sound only -- Choice only to build the operation):
  E36514/E9603  (S-mask)  exhaustive 2-atom/4-pair + 3-atom/3-pair + mixed-size sweeps + adversarial: 0 failures.
  E11205/E35100 (S-mask)  closed form vs literal fixpoint, exhaustive + adversarial + a second Lean case file: 0.
  E11280/E34778 (S-mask)  lfp/exhaustive (1x7, 2x4, 3x3) + adversarial: 0 failures.
  E21714/E24200 (S-mask)  exhaustive + adversarial + mutation check (mutated clauses fail): 0 failures.
  E5837/E40221  (S-patch, 2 clauses) 166,375,000 exhaustive triples + 271,432 adversarial: 0 failures; control
    (clause 2 removed) fails 3,749 adversarial triples, all with y of >= 16 pairings -- the exhaustive range cannot
    see clause 2, so the adversarial suite and the Lean proof carry that case.  Lean: C_fun, exists_op, op_unique,
    E5837, clause2_fires, Ctl.fails (the clause-1-only model violates the law).
Files: proofs/phase6/{E36514,E11205,E11280,E21714,E5837}/ (sha256 prefixes in protected/phase6/record6.py).
RESULT (as of this record): with E5833, SIX duality classes = 12 laws of the 84 now have verified nontrivial infinite
models: E5833/E40070, E36514/E9603, E11205/E35100, E11280/E34778, E5837/E40221 (Table 20.2 -> Austin with the ETP's
finite triviality) and E21714/E24200 (Table 20.3: nontrivial infinite model; finite side still open).
ATTRIBUTION: ALL SYMBOLIC (S-mask / S-patch, Trace-Tree's published method re-implemented with our checker).  None is
a LoRA discovery; the LoRA-attributable target set is now the 35 remaining classes (42 - E5834/E40037 - these 6).  Record check for the five newer
classes: pending (web agent).
11:25-11:30 RECORD CHECK (two web agents; public Markdown pages only; STATUS ONLY -- told not to relay any construction
or anything about other laws; I read no construction).  Finding: the public, UNREFEREED repository
github.com/YanbiaoLab/Order5-Austin-Law-Proofs (same GitHub org as Trace-Tree; batches archived 2026-09-09..09-17)
CLAIMS Lean/"Judge"-accepted certificates for nearly all 130 order-5 laws: 122 nontrivial infinite models, 4 proved
impossible, 4 awaiting certificates; 10 laws still open on the finite side.  All six of our classes are among its
claims (E5833/E40070: "Aurora-56" batch, 2026-09-09; E36514, E11205, E11280, E5837 + duals: 2026-09-09 batches;
E21714/E24200: 2026-09-11, with a claimed Lean proof of the finite side too, i.e. claimed Austin).  The ETP blueprint
still lists all of them as open; Trace-Tree v3 and ALPS name none of them.  The 10:05 check ("E5833 open in every
source") missed this repository -- superseded.
CONSEQUENCE: our six results are INDEPENDENT RE-DERIVATIONS of unrefereed Sep-2026 claims (with independent complete
Lean proofs -- an independent confirmation, not new mathematics), and they are symbolic, not LoRA.  The "84 open
laws" are open in the ETP record but claimed in this repo, except:
  infinite side open in every public record: E9663/E36487 (Table 20.2) and E23357/E23653 (Table 20.3);
  finite side open (Table 20.3): E13102/E33273, E20911/E25087, E23337/E23354, E23357/E23653.
Claimed impossible (force x = y): E5834/E40037 (Twee) and E12294/E33856.  Qwen3's training data predates Sep 2026
and the LoRA rows are non-open laws only, so a LoRA-unique certification of a claimed law would still be "not in the
training data" (a temporal hold-out), but only E9663/E36487 or E23357/E23653 (or a finite-side result) would be new.
The running chain6c (L0c-8B, then L2c-8B) covers all 84 laws, including the two classes open everywhere; unchanged.
11:32 Multi-clause training programs (tools.clausedata6p; non-open dev laws that no single mask certifies; greedy
patching, <= 2 extra clauses; 120 s per law): 469 laws tried, 28 certified, 49 rows (3,000 s) -> runs6/sft/
clause_rows_patch.json.  chain6c adds them to the L2c-8B training set (firewall re-asserted at training) once the
L0c-8B run on the 84 laws finishes (running since 11:01).
13:08 chain6c found dead: no lab python process, GPU idle, runs6/clause/ never created.  Cause: the PC rebooted at
12:55:13 (Win32_OperatingSystem.LastBootUpTime) while L0c-8B was running (started 11:01; it writes only at the end).
~13:12 User: "It's okay for Phase 6 to be inconclusive because we should assume it would have had similar results
without a major paradigm shift and we haven't shifted to a genuinely open problem that isn't solved."
=> PHASE 6 CLOSED, INCONCLUSIVE (no re-run of L0c/L2c).  SESSION_REPORT_PHASE6.md written.
13:16 frontier.md rewritten for a new purpose: the operating charter of a fresh Claude Fable 5.2 session (ultrathink, no
ultracode) that continues the project as phase 7 on a GENUINELY open problem, with the LoRA as a test-time-trained
structure proposer inside exact search.  Old frontier archived unchanged as archive/frontier_v1.md.  Memory notes
copied to handoff/memory/.  The side session's draft ../FABLE_HANDOFF_PLAN.md (11:00, written before the record
check) was read; its lessons and planted-law gate are folded into the charter.
~13:50 Workspace moved by the app to D:\Claude\Project_LoRA (1,761 files, 2.0 GB copied).  NOT copied: lab/.git
(history; branch agent/f5ce81ed, last commit 7c96332), lab/artifacts/ (phase-5/6 adapters), lab/archive/ (restored
14:00 from the original folder: frontier_v1.md, 50,123 bytes), the phase-4 target cache, ~12 GB of phase 1-2 run
outputs.  The originals stay in the previous session's folder for about a week.  No git in this folder yet, so
nothing below is committed.
14:00 frontier.md v3 moved to the project root (../frontier.md; root-relative paths; power rule; R0 research phase);
lab/frontier.md is now a pointer.  ../PROMPT_FABLE_R0.md written: the prompt for a fresh Fable 5.2 session to run
research phase R0 on battery (paper-grounded design + DRAFT PHASE7_PLAN + RUNBOOK; no runs).  Battery 41 % at 13:55.
14:21-14:30 Git history restored at the user's request: lab/.git copied from the original folder (2,324 files, 12.7 MB;
branch agent/f5ce81ed, HEAD 7c96332).  git then showed 317 committed files missing (all of lab/bursts/: plans,
specs, results) and 3 files whose line endings the app's copy had changed (protected/MANIFEST.sha256,
runs/B001/spec.json, runs/B001/train_cfg.json; identical ignoring CR at EOL).  All 320 restored from git; every
tracked file now matches HEAD byte-for-byte.  Charter (../frontier.md v3) and prompt (../PROMPT_FABLE_R0.md)
updated for the restored git and snapshotted into handoff/ (frontier_v3_snapshot.md, PROMPT_FABLE_R0_snapshot.md).
14:41-14:56 PHASE 7, R0 (Claude Fable 5.2; no runs, no subagent; 2 method web pages read: arXiv 2601.16175 abs + HTML; PowerOnline True, 40 % -> 60 %): research/PHASE7_R0.md (memo), PHASE7_PLAN.md (DRAFT - NOT FROZEN), RUNBOOK_PHASE7.md; numbers from research/r0_numbers.py -> r0_numbers.json (reach rule 65.8x = 4.19 nats vs 10x controls; sign test n 80 needs 51 wins; phase-6 SFT = 34 passes). Branch agent/phase7-20261109.
~15:30 USER REDIRECT: covering-design plan PAUSED (PHASE7_PLAN.md stays DRAFT; no build, no runs; downloads/installs unapproved). New phase R1 = mathematics on LoRA itself. Charter amended (../frontier.md section 1; snapshot handoff/frontier_v3_1_snapshot.md).
15:30-16:06 PHASE 7, R1 (no training, no GPU): research/PHASE7_R1_LORA_MATH.md. Recommended: retention-plasticity duality under sampling (oscillation certificate; max log-odds gain at a target = gauge min sum eps_j|lam_j| s.t. U lam = a; rank one attains). Lean proofs/phase7/RetentionDuality.lean: lake env lean exit 0, 17 s after cache, axioms propext/Classical.choice/Quot.sound, sha256 B1B2C63B...54D387 ([K]: certificate, odds-effort law, weak duality, rank-one attainment, budget lemma, importance identity; strong LP duality cited). Numerics research/r1_numeric.json: 300 LP instances agree to 7e-15, 12,000 random feasible adapters never exceed the gauge. Literature subagent (27 searches): inequality and scalar duality known in substance (exponential mechanism; optimal recovery), adapter-level statement not found.
15:39 tools.gpu_preflight exit 1 on AC (33 W limit, P5, 255 MHz; runs3/analysis/gpu_preflight_20261109-1539.json): NO GPU work started; user to check power mode. Activation measurement run on CPU instead (research/r1_gauge_real.json; 1,076 s forward, over plan): only m 136 protected prompts < 1,024 dims, so no gauge; share of target activation outside the protected span at m 136: same family 0.023, WORD8 0.060, FDE 0.296.

- **2026-11-09 19:15-19:29 (phase 7, validation V0-V5 started).** User chose 'validate the duality' with 4 changes (V1 short; V5 pre-registered deep-LoRA test with KL / null-space / plain controls at equal certified floor; V4 on deep and head; one math session after). gpu_preflight 19:20: OK, 174.5 W of 175 W, P0. Build timing (research/v7_lptime.log, plain base, fp32): forward of 1,540 prompts 35.0 s, peak 9.33 GB; gauge LP (m=1,536, n=1,024) 28.6 s primal, primal = dual = 40.58 on one fold-B target. Stage-1 pre-registration written BEFORE any dev or confirm run: research/prereg/PHASE7_VALIDATION_PREREG.md. Charter amended (frontier.md §1), snapshot handoff/frontier_v3_2_snapshot.md. Confirm setting = phase-2 search pool (untouched); no gated/fresh/sealed pool is read.
- **2026-11-09 19:29-20:12 (phase 7 validation, dev stage; numbers from runs7v/dev/select.json, research/v7_results_dev.json, logs in runs7v/logs).** Stage-1 pre-registration committed 19:29:25 (34c7680). theta0-dev (stage-0 LoRA on REL3/FUN4/ENDO24 fold A, 600 steps, 407 s): old held-out MLR 1.678 -> 0.405, S0 gain 1.273 nats (gate 0.20: pass). Base under the LoRA wrapper equals the cache exactly (max |dz| = 0.0). V0 gauge on dev (120 LPs, 0 failures, max duality gap 7e-12), eps*gamma at eps=0.05, medians: near 2.61, new family GRAPH5 5.37, WORD8 6.41, FDE 8.22; median |phi| about 3,400. Dev head grid (seed 0, gain after shrink, GRAPH5 fold B): OSC 0.015 (lambda 0.1 after edge extension), KL 0.003, PLAIN 0.002, NULL 0.064 (tol 1e-3, 418 free dims; 0.001 at tol 1e-4 with 3 free dims), added arm OSC-W 0.152 (delta 1e-5, lambda 0.1). PLAIN unshrunk 0.808 (trainability gate 0.05: pass). So the registered OSC arm loses to NULL on the dev head; the theory-guided OSC-W arm (added by amendment A5, separate verdict) beats both. Amendments A1-A6 logged in the pre-registration BEFORE stage 2 (fixed index set for the bound check; fp32 training; batch 8+8; edge rule; added arm OSC-W; deep steps 150 and deep OSC grid {0.01,0.1,1}). First deep run (OSC lambda=1, 300 steps, superseded): 387 s train + 189 s certify, penalty 53.6 vs task loss 4.6, s*=0.021, gain -0.0001. Stopped my own deep process at 20:01 and restarted the grid at 150 steps. Lean: proofs/phase7/CertifiedSet.lean compiled exit 0, axioms propext/Classical.choice/Quot.sound, sha256 BEA44BA8...6E45C. R2 numerics (random instances): research/r2_certset_numeric.json.
- **2026-11-09 21:14 (phase 7 validation, STOPPED at the user's request before the stage-2 freeze).** Dev deep grid finished its last run at 21:14:13 (19 dev deep runs; table in research/v7_dev_select.json). I stopped my own unattended sequence (21:12) and selection cycle (21:14). No stage-2 freeze, no confirmation datum touched. GPU idle (0 %, 675 MiB). Resume: tools\v7_devsel.ps1 deep (finishes any pending edge extension), then tools\v7_night.ps1.
- **2026-11-11 21:11 (phase 7, mathematics session R3, by hand; no GPU, no CPU job, no script).** research/PHASE7_R3_FREE_RETENTION.md: hull law (certified-set retention is free iff old and new are jointly linearly realisable; LP duality + Farkas), capacity counts (Cover: head 2n = 2,047 at P = 1/2, band 1,958-2,136 for n = 1,024; LoRA r=8 q/v, B only, p = 458,752: about 21,845 prompts every-event and 917,504 certified-set, first order), diagnosis of the dev deep arms (first-order slope 0.0498/0.0117 = 4.25) and a sqrt(eps) law for tangent-projected adapters (predicted scale 0.1-0.2 at eps = 0.05 vs 0.012 observed), scenario bound for coverage. Seven predictions that can fail (P1-P7), none tested. Nothing machine-checked, no literature check, nothing called new. Validation state unchanged: stopped before the stage-2 freeze.
- **2026-11-11 21:19 (phase 7, AUDIT of R3 by hand; CORRECTION of an earlier statement).** I told the user on 2026-11-09 21:07 that every deep arm was at or near zero gain on dev, and wrote the same premise into R3. That was FALSE. research/v7_dev_select.json (deep grid, seed 0, eps 0.05, gain after shrink): NULL tol 1e-4 0.370 (osc max 0.0007, s*=1), NULL tol 1e-3 0.392 (s*=0.79), NULL tol 1e-2 0.022; OSC-W best 0.013; KL best 0.003; OSC best 0.0005; PLAIN 0.000. The paper's T11.7 arm is the best deep arm on dev. Log: free input dims at tol 1e-4 are min 0, median 0, max 791 per module (hypothesis, unchecked: layer 0, token types). Cause of the error: I summarised from a log tail. The audit (top of research/PHASE7_R3_FREE_RETENTION.md) also withdraws the scenario-bound certificate and the 'exponential capacity' remark, marks the capacity counts as existence-only, and adds: proof of F5, budgeted duality, a margin law E|P_K g|^2 = E[(n - Bin(m,1/2))_+] (identity quoted from memory, to be simulated), a population (Mahalanobis) law, and a finite-sample factor m(m-1)/((m-n)(m-n-3)) = 9.05 at m=1,536, n=1,024 (RMS 3.0). Revised predictions Q1-Q7; nothing tested.
- **2026-11-11 21:40 (phase 7, R3 quick tests; exploratory, dev, seed 0; preflight 21:32 OK 174.4 W).** research/r3_checks.json (25 s CPU): NULL free input dims at tol 1e-4 by layer = 791, 2, 2, 0 x 25; protected prompts use 233 token types (rank 233 -> 791 predicted); GRAPH5 has 39 novel token types in 20.8 % of positions, same-family held-out has 0. Margin law n=64: 48.06/48.00, 31.09/32.00, 15.93/16.00, 2.18/2.25 (simulated/predicted). Finite-sample factor: 10.04/9.83, 1.810/1.799, 1.2388/1.2391. Real activations: held-out/protected RMS of Sigma^-1 a directions 3.74 (no ridge), 3.50 (delta 1e-5), 1.89 (1e-3), 1.16 (1e-1). research/r3_q3_samevocab.json (452 s GPU): same-vocabulary new task (old families, fold B split by cluster, 150 steps): deep NULL tol 1e-4 gain 0.0000 (loss 1.147 -> 1.104), NULL tol 1e-3 0.0017, PLAIN 0.060 (loss 1.107 -> 0.571). So the deep NULL success on dev is lexical routing through layer 0; predictions Q2, Q3, Q5, Q6 hold; Q1, Q4, Q7 untested.- **2026-11-12 09:37-10:06 (phase 7; user: 'implement the things you have thought through ... respect the original experiment design that David proposed').** AC True 95 %, GPU idle at 09:37; gpu_preflight 09:55 OK (174.4 W). Read the paper's section 13 (latex/sec13_retention.tex): projected updates T13.1-T13.4 are a third retention mechanism the lab never ran, and P13.5 says an aggregate surrogate does not retain verified success. New analysis V7 pre-registered BEFORE any V7 run: research/prereg/PHASE7_V7_PREREG.md (stage 1 commit b721e46, 09:54; header times first written ahead of the clock and corrected). Design: round 1 = null-space LoRA on half of the new-train clusters, merged (theta_1); round 2 = fresh LoRA on the other half with retention set P2 = P + P_G; arms PLAIN, KL, KL-P, NULL, PROJ-AGG (paper sec. 13 as written), CERT, PROJ (one-sided per-prompt projection, exact gradients), PROJ+CERT; floor = certified log-odds within -0.05 on P2 and on held-out calibration clusters; verdicts H7a-H7c incl. the paper's C14.4 form. Code: src/ret7c.py, tools/v7c.py, tools/v7c_report.py, tools/v7c_dev.ps1, tests/test_ret7c.py (pytest: 14 passed, 1 skipped). Amendments in the main pre-registration: A8 (log-scale deep shrink + re-shrink of stored dev adapters), A9 (held-out retention reported for every arm). New statements: success drop <= tanh(eps/4) at B=1 (tight) and < (e^eps-1)/e for every B when certified log-odds fall <= eps (research/r4_bounds.json: 0.012499 and 0.018392 < 0.018862 at eps 0.05; largest eps with bound <= 0.05 is 0.1274). Lean proofs/phase7/CertifiedProjection.lean: lake env lean exit 0 in 413 s (GPU busy), axioms propext/Classical.choice/Quot.sound, sha256 D571A692...6C39, one unused-hypothesis warning ([K]: one-sided drift bound of T13.2, success drop at B=1, its mean form). Smoke test (12 steps, runs7v/dev/v7c_smoke): dev sizes P 1536, PG 242, P2 1778, Ga 242, Gb 229, cal 749, rep 691, test 539; prompts average 305 tokens (541,667 positions in P2), so scans cost ~41 s -> amendment V7-A1 (scan every 50 steps, refresh every 25). NULL w.r.t. P2: free dims by layer 752, 2, 2, 0... = 791 - 39, i.e. exactly the 39 GRAPH5 token types became protected. Shallow literature check (4 web searches): null-space LoRA family (InfLoRA, O-LoRA, NESS, LoDA: null space 'nearly inactive' on correlated tasks), GEM / A-GEM / fine-grained gradient restriction, conformal measures of forgetting; nothing is called new.
- **2026-11-12 10:11 (phase 7, Lean for R3's short parts).** proofs/phase7/FreeRetention.lean: lake env lean exit 0 in 39 s, axioms propext/Classical.choice/Quot.sound, sha256 7229C91083BBB22425A90FA867D3564891817D1C855B74D23BAD07D37E0CE280. [K]: F1_weak (weak duality of the certified-set frontier), budget_weak (budgeted frontier, Cauchy-Schwarz), population_law ((a.psi)^2 <= B(psi,psi) * a(phi) when B(phi,.) = a, B symmetric PSD). Strong duality, Farkas and the statistical-dimension identity stay cited. V7 dev chain started 10:07 (tools/v7c_dev.ps1; log runs7v/logs/v7c_dev_chain.log).
- **2026-11-12 10:31:39 (USER REDIRECT ~10:22: back to discovery; K1 written BEFORE the ladder runs).** The user: let the V7 dev grid finish and report V7 as a method result; no confirmation pass yet; main effort back to discovery via the report's Stage 0 (calibration ladder on Trace-Tree's 32 order-five classifications; stop if the LoRA cannot beat symbolic search); retention only where a discovery run shows the link with data. Charter amended (frontier.md section 1). Nothing downloaded or installed: the approvals are the user's and were not given in the message. Read-only checks 10:26: WSL2 with Ubuntu is already present; GitHub metadata: teorth/equational_theories 165 MB Apache-2.0, EricX22/ALPS 1.7 MB MIT, YanbiaoLab/trace-tree-magmas 13.3 MB no licence file, Vampire v5.1.0 (Windows x64 zip 28.3 MB), Twee 2.6.1 (Linux x64 2.8 MB). **Stage-0 ladder, clause channel, no downloads: research/prereg/PHASE7_STAGE0_LADDER_PREREG.md.** Units: 16 duality classes of record5.CALIBRATION_32 (14 new). Budget k = 128 checker calls per law, check_law max_branches 20000 for every arm. Arms: S-sym (phase-6 stream: masks, then masks of generalisations), S-sym x10 + patching (reach audit), L0 = Qwen3-8B untrained, L2 = Qwen3-8B + LoRA (300 steps on certified programs of non-open, non-calibration laws). **RULE K1 (the report's, unchanged): D = classes settled by L2 minus classes settled by the best non-LLM arm at matched budget; if the lower bound of D is <= 0 (exact one-sided sign test on discordant classes, level 0.05), STOP: 'the LoRA adds no search power here', no confirmation.** Stated in advance: phase 6's mask search settles 22/32 laws = 11 of 14 new classes, so L2 can be ahead on at most 3 classes (best possible p 0.125) and K1 as written will trigger whatever the LoRA does; the bar is not changed. Descriptive outputs: classes settled by an LLM arm and by no symbolic arm at 10x, L2 vs L0, checker calls to first certificate. V7 dev grid so far (runs7v/logs/v7c_dev_grid.out): round 1 gain 0.352 (osc max on P 0.00096); PLAIN s* 0.0041, gain at floor 0.0026, unshrunk 0.631, min L on P2 -10.4; PROJ s* 0.0051, gain at floor 0.0037, unshrunk 0.634, share of P2 below -eps at the three scans 0.73 / 0.58 / 0.32.
- **2026-11-12 10:33:06 (Stage-0 ladder, symbolic arms, CPU; research/stage0_ladder.json, runs7s0/sym_x1.json, sym_x10.json).** S-sym at k = 128 calls per law: 22/32 laws, 11/16 classes (all 11 are Trace-Tree-new), every one by a single mask within 2-6 checker calls; 1,344 calls in all, about 10 s. S-sym x10 + patching: the same 11 classes (7,596 calls). Not settled by any symbolic arm: E11081/E35036, E38303/E7701, E41253/E5012 (new) and E19966/E26105, E22619/E22634 (ALPS-known). CORRECTION of the advance statement written at 10:31: I had assumed the clause channel settles the 2 ALPS-known classes (13/16); it settles 11/16, so L2 can be ahead on up to 5 classes and K1 can be passed only with 5 of 5 (p = 1/32). Rule unchanged; correction written into the pre-registration before any LLM arm ran. GPU arms queued behind the V7 dev chain (tools/stage0_chain.ps1).
- **2026-11-12 10:43:18 (USER ~10:34: approvals and holds).** Approved: ETP repo, ALPS, Vampire 5.1.0 Windows build. Not approved: Trace-Tree (later, quarantined), Twee, E, Prover9/Mace4. 10:35 stopped my two chain scripts (tools/v7c_dev.ps1, tools/stage0_chain.ps1): the queued LoRA arms never started, no adapter trained; no V7 curves, edge extensions, KL-P / PROJ+CERT runs or A8 re-shrink will run; the grid process itself (10 runs) is left to finish. 10:37-10:38 downloads into external/ (git-ignored): ALPS commit e831af76 (30 MB on disk; 1.7 MB git size quoted), ETP shallow clone 8b87204d (431 MB on disk; 165 MB git size quoted), Vampire v5.1.0 vampire-Windows-X64.zip 28,343,671 bytes sha256 B98D0C6B...15DE33. Vampire does NOT start: exit 0xC0000135 (DLL not found); the exe references cygiconv-2.dll and cygintl-8.dll, the zip has only cygwin1.dll; nothing more fetched. ALPS corpus: 10,474 screened laws; 262 proven Austin in 195 classes; evaluation pool 4,141 (4,027 hard, 114 resolved by baseline). tools/alps_extract.py (stdlib, python -I) copies law text + class id only; witnesses and certificates unread. Amendment S0-A1 (commit aa6180a, 10:41:51, before any arm on the new units): 195 classes -> 172 units after merging duality; dropped 6 (in L2 training rows/shots) + 3 (order-5 listed); 163 eligible; first 128 by hash used (orders 6/7/8: 8/61/59); 144 units in all. K1 power: pass needs a >= 5 (b = 0), 7 (b = 1), 9 (b = 2), 10 (b = 3). Qwen3-8B provenance: huggingface.co/Qwen/Qwen3-8B, revision b968826d..., files created 2026-11-09 09:03:17-09:05:19, 15.27 GiB; NOTEBOOK line 1020 'downloaded with the user's approval', SESSION_REPORT_PHASE6 line 23; the approving message was not found in the transcripts I searched. V7 grid rows so far: PLAIN s* 0.0041 gain 0.0026; PROJ s* 0.0051 gain 0.0037; CERT lambda 1 s* 0.0189 gain 0.0038 (unshrunk 0.215).
- **2026-11-12 10:48:08 (system clock) - Qwen3-8B approval CONFIRMED by the user.** The user wrote today: 'Qwen3-8B: I approve it. Record in the notebook that I confirmed this approval on 2026-11-12, since the original approval message could not be found in the transcripts.' Weights: huggingface.co/Qwen/Qwen3-8B, revision b968826d9c46dd6066d109eabc6255188de91218, downloaded 2026-11-09 (file creation times 09:03:17-09:05:19) by the phase 1-6 agent. **Timestamp rule from the user, same message:** every timestamp in any lab document is taken from the system clock or from a git commit, never typed. From here on, times are inserted by a command (Get-Date, or tools/stamp.ps1 replacing the tokens @@NOW@@ / @@HEAD@@) or quoted from git log. Also approved in that message: the Linux build of Vampire 5.1.0 from the same GitHub release, run under WSL2; no Cygwin DLLs. And two conditions before any LLM arm: (1) a pre-registered nearest-neighbour retrieval control arm, with K1 results stratified by canonical distance to the training laws; (2) using the local ETP clone (law texts only, no witnesses), flag ALPS units whose Austin status or construction was public before Qwen3-8B's release and report them separately.
- **2026-11-12 10:57:41 (system clock) - Stage 0, before any LLM arm: Vampire for Linux, pre-release flags, strata, retrieval arm pre-registered.** (a) Vampire: vampire-Linux-X64.zip from the v5.1.0 release, 21,664,799 bytes, sha256 495828DC76CB17A27080D62DEDCE755E46DE96F47F06F5F0AD4BE9CDAF6F968F; binary sha256 1BC3C598...314444; under WSL2 Ubuntu it prints 'Vampire 5.1.0 (Release build, commit 7b2f410 on 2026-08-13 10:17:34 +0200)'. No Cygwin DLL fetched; the Windows build stays unusable. (b) Qwen3-8B on Hugging Face (API read): created 2025-04-27T03:42:21Z, last modified 2025-07-26T03:49:13Z, sha b968826d... = the local revision. (c) ETP history fetched in full (1,794 commits from 2024-09-26; 477 MB on disk); last commits before the two dates: 28496782 (2025-04-25 19:40:51 -0700) and a91a9022 (2025-07-25 18:27:37 -0700). tools/etp_scan.py (python -I, git show; equation-shaped substrings with >= 5 operations and paths only): 202 / 203 such equations outside the exhaustive listing data/eq_size5.txt (57,882 laws); 143 in files that mention Austin; the ten known Austin laws present; all 120 open order-five candidates present in blueprint/src/chapter/order_5.tex (first commit 6c6de864, 2024-12-15), with the numbers of all 32 calibration laws. Flags (research/stage0_unit_flags.json, identical at both commits): public_before_release (instance of one of the ten known Austin laws) 7 ALPS units, 0 calibration classes; listed as open candidate before release: 16 calibration classes; law text elsewhere: 1 ALPS unit. (d) Canonical distance to the 253 training-law texts (research/stage0_unit_strata.json): 6 units at 1, 30 at 2, 42 at 3, 56 at 4, 10 at 5; strata near <= 3 (78), mid 4 (56), far 5 (10); calibration classes: 7 near, 9 mid. (e) Amendment S0-A2 stamped 2026-11-12 10:56:16 and committed as 2a37408 (retrieval arm S-nn, strata, flags, K1 against the best non-LLM arm, one interpretive rule, 10x audit narrowed); at that moment: 0 LLM result files, no adapter, no S-nn result. S-nn started after the commit. Cancelled my queued 10x symbolic run on the ALPS units (cost: up to 539 s for one law at matched budget).
- **2026-11-12 11:04:29 (system clock) - CHANGE OF PRIORITY by the user: discovery hunt; V7 closed.** V7 grid stopped by me at 2026-11-12 11:02:47 (my own process). Six arms finished (runs7v/dev/v7c_select.json -> research/v7c_dev_select.json), gain at the per-prompt certified floor / unshrunk: PLAIN 0.0026 / 0.631 (s* 0.0041); KL beta 10 0.0045 / 0.288; PROJ-AGG 0.0020 / 0.624; CERT lambda 1 0.0038 / 0.215; PROJ 0.0037 / 0.634 (share of P2 below the floor at its scans 0.73, 0.58, 0.32); NULL 0.0000 / 0.0000 at s* = 1. Round 1: gain 0.352, osc max on P 0.00096. Null method result written as one paragraph in research/PHASE7_R4_CERTIFIED_PROJECTION.md section 5. Not run: KL-P, PROJ+CERT, other knob values, curves, freeze, confirmation. New rules for the hunt (the user's five): proposers propose and exact checkers accept (Lean certificate); provenance logged before checking; training on certified artifacts only; never read files containing answers; every certified structure checked against the whole frozen open list. Attribution only after a certified settlement exists. Ladder LoRA arms run as they stand (no further amendments or power statements). Clause-LoRA training on Qwen3-8B started after a passed preflight (runs7h/train_L2c.log).
- **2026-11-12 11:06:36 (system clock) - HUNT: open list frozen.** research/hunt_open_list.json, sha256 F58E653D00253EA2BC47FFD4333AEED68C8FBA31CE8C559357DDCF379542FA63 (law texts and status only; no witness, certificate or construction read). Order five: the 68 candidates Trace-Tree v3 left unresolved plus E23357/E23653 (Table 20.3, added by me because the lab's record has them open on the infinite side); 52 targets, of which E9663, E36487, E23357, E23653 are open in every record checked on 2026-11-09 and 48 have an infinite model CLAIMED in the unrefereed Order5 repository (status only). Not targets: 4 ALPS-known calibration laws, 2 resolved by ALPS, 10 settled by the lab's symbolic arms in phase 6, 2 trivial. ALPS: the 4,027 hard-tier laws (admissible, unresolved in the release of 2026-08-16; later records not checked), in the order of sha256('hunt|' + law). FOUND WHILE FREEZING: 10 of these laws (9 duality classes) already have a clause program certified by the lab's symbolic generator in phase 6; they are in the LoRA training rows, so they are excluded as targets and are symbolic results, not LoRA results.
- **2026-11-12 11:17:17 (system clock) - HUNT: two additions by the user (Trace-Tree quarantine check; ALPS judge as independent acceptor).** (1) Trace-Tree: github.com/YanbiaoLab/trace-tree-magmas cloned into external/_quarantine_trace_tree, commit cb07143b47d96676ee6b28e1a2152388dd73ad05 (2026-10-14), 103.5 MB on disk, 932 files (13.3 MB was the git size I quoted). Never listed or opened by me. tools/tt_index.py (python -I) built an index I do not read (911 text files); tools/tt_check.py prints one verdict per hit law (settled / listed / not found / undetermined). Written blind; self-test: all 32 laws the published paper classifies come out 'settled', a control law 'not found'. Limit: results are recognised by structure only, so a result stored in a form the script does not recognise would be reported as 'listed' or 'not found'. (2) ALPS judge: judge/llm_construct.py read (it takes a set of equations E; (A) Vampire proves the law from E; (B) Vampire saturates E + 'two elements differ'). Its own self-test PASSES under WSL2 with Vampire 5.1.0 Linux (positive, wrong-model and collapse controls). tools/alps_judge.py calls ALPS's parse_E and certify unchanged. LIMIT, known before any hit: the judge accepts equational presentations whose saturation terminates; a clause model is not one. For each hit I submit E = [law] and, if any exist, E = [law + small identities observed in the lab's clause model]; ALPS's own text says E = [law] is the bare saturation that diverges on its hard laws. Dry run on the three public in-context examples (known Austin laws): 3 of 3 accepted, Trace-Tree 'settled' for all 3. Both checks now run automatically on every hit of a batch at the end of tools.hunt7 check; labels: 'lab checker + ALPS judge accepted' or 'lab checker accepted; ALPS judge did not certify'.
- **2026-11-12 11:58:12 (system clock) - PAUSED at the user's instruction: the laptop is on battery (AC False, 23 % at 11:57:39).** Stopped all of my own jobs at 2026-11-12 11:57:39: the GPU queue script, the clause-LoRA training (tools.train6c, no checkpoint: its progress is lost; last logged line: {"step": 200, "loss_last25": 0.0328, "seconds": 3164.3}), the symbolic arm on the ALPS units (255 of 256 laws logged, no result file written) and the retrieval arm (200 of 288 laws logged, no result file written); then every background watcher. No adapter was saved, no hunt sample exists, no LLM arm ran. Nothing else was touched. To resume on AC, after tools.gpu_preflight: (1) python -m tools.train6c --model Qwen3-8B --steps 300 --out artifacts/phase7/L2c-8B (about 50 min); (2) powershell -File tools\hunt_queue.ps1 (waits for the adapter, then hunt + ladder LoRA arms; every hit is post-checked by the Trace-Tree script and the ALPS judge); (3) CPU: python -m tools.ladder7 sym --set alps --mult 1 and python -m tools.ladder7 nn (both restart from zero), then python -m tools.ladder7 report.
- **2026-11-12 12:43:52 (system clock) - RESUMED at the user's instruction (laptop on AC and staying plugged in).** AC True, battery 26 %; tools.gpu_preflight OK (174.03 W of 175 W). Restarted from zero: clause-LoRA training on Qwen3-8B (runs7h/train_L2c.out), the GPU queue tools/hunt_queue.ps1 behind it (hunt on the frozen open list interleaved with ladder arms L2 and L0; every hit post-checked by the quarantined Trace-Tree script and the ALPS judge), and the ladder's CPU control arms (symbolic on the ALPS units, then retrieval) at below-normal priority. New: tools/power_watchdog.ps1 polls AC every 15 s and stops my own lab jobs on battery (the queue's guard only ran between steps, so the earlier training kept running on battery until the user said so).
- **2026-11-12 13:17:27 (system clock) - Clause LoRA trained; hunt sampling started.** artifacts/phase7/L2c-8B (Qwen3-8B, r 32, 300 steps, phase-6 recipe): 1,989.1 s, loss first 10 steps 0.5348 -> last 10 steps 0.0218, 374 training rows on 250 laws (certified programs of non-target laws only; firewall assertion in tools/train6c.py passed), peak VRAM 17.57 GB, lora.pt sha256 249B388D240C6BA6E0A53993D8BD3BE7E9BC376324EC4531E9EE7CC420BF3BB2, training-data sha256 13aaed8e...999a and patch ae23ffab...0d9 (artifacts/phase7/L2c-8B/train_info.json). Queue log: adapter picked up and 'GPU START hunt_order5' at 2026-11-12 13:16:20 (52 order-five targets, 256 samples each).
- **2026-11-12 15:54:22 (system clock) - GPU RELEASED at the user's instruction (another LLM needs it).** Stopped my queue script and my sampling process at 2026-11-12 15:52:25; GPU then 858 MiB, 10.5 W. Done before that (queue log): hunt on the 52 order-five targets 13:16:20-13:34:21 (13,312 samples, 12,643 parsed, 220 distinct programs = 4.2 per law, 57 of them multi-clause; exact checker: 0 certified; 17.7 GPU-min); ladder arm L2 sampling 13:34:21-14:40:56 (288 laws, 36,864 samples, parse rate 0.907, 10.4 distinct programs per law; provisional from the checks cache with all 3,008 programs checked: 16 of 32 calibration laws and 210 of 256 ALPS-unit laws have a certified program; no calibration law certified by L2 that the symbolic arm misses; 6 calibration laws certified by the symbolic arm and not by L2); hunt on the ALPS hard tier, first block: 736 of 1,000 entries sampled (32 samples each, 4,162 s of generation) when stopped; provenance on disk. Hunt GPU time so far 1.45 h of the 3 h cap. Not run: ladder arm L0, ALPS blocks 2-4. CPU only, below-normal priority, started after the GPU was released: exact check of the 736 sampled ALPS entries with branch limit 3,000 (a faster first pass; it can miss a certificate, never accept a wrong one), then serendipity, Trace-Tree check and ALPS judge on every hit.
- **2026-11-12 15:55:58 (system clock) - ALL WORK STOPPED at the user's instruction (the other LLM needs the CPU as well as the GPU).** Stopped at 2026-11-12 15:55:33: every CPU job of mine (partial check of the ALPS block, ladder L2 check, symbolic arm on the ALPS units), the power watchdog and all watchers. Nothing of mine is running. On disk and resumable: clause LoRA artifacts/phase7/L2c-8B; hunt samples for the 52 order-five targets (checked: 0 certified) and for 736 ALPS hard-tier laws (provenance file written before any check); checks cache of the ALPS block: 740 of 2,638 distinct programs checked at branch limit 3,000, with a checker-accepted program for 63 open laws so far (NOT yet through the serendipity pass, the Trace-Tree check or the ALPS judge; no hit record written); ladder L2 samples and its checks cache (all 3,008 programs checked, result file not yet written). Not on disk: symbolic and retrieval control arms on the ALPS units (restart from zero), ladder arm L0, ALPS blocks 2-4. Do not restart anything, GPU or CPU, until the user says so.
- **2026-11-13 16:01:10 (system clock) - HANDOFF to a fresh agent, at the user's request.** The user: 'take everything we learned, make a complete handoff.zip, along with certain verified invariants that the other agent must consider regardless of implementation, and we give this other agent the freedom to be smarter, and do things with a fresh start/perspective'. Package: D:\Claude\Project_LoRA\handoff.zip (unpacked in handoff/; brief mirrored in lab/handoff/phase8/): PROMPT.md (launch prompt), INVARIANTS.md (Part A: the only binding rules; Part B: verified facts with evidence), HANDOFF.md (history, lessons, leads, how-to), framework/, history/, proofs/, data/, tools_snapshot/, lab_repo.bundle, INVARIANT_CHECKS.txt, MANIFEST.sha256. Charter frontier.md marked as history. Nothing was run on GPU; the hunt stays stopped as of 2026-11-12 15:55:33.
- **2026-11-13 16:02:19 (system clock) - Handoff package built.** D:\Claude\Project_LoRA\handoff.zip, 9.2 MB, 195 entries, sha256 0cfad209fa9f3c416fa4579dfd7463e6f91a2db3744cc83348c570cc6f0f655f (also in handoff.zip.sha256), built 2026-11-13 16:02:00; lab_repo.bundle at f98f464 (verified). Invariant checks on the staged package: 6 passed, 0 failed (handoff/INVARIANT_CHECKS.txt). One false positive found and fixed while packing: the check flagged the key 'cert' in two retention tables, where it names the lab's CERT arm, not an ALPS certificate id; the check now flags 'cert' only when it holds a 12-character id. Verified: no Trace-Tree, external, adapter or weight file in the zip; the user's email does not occur in it. This entry is not in the bundle (written after it).

- **2026-11-13 17:11:16 (system clock) - PHASE 8 starts: fresh agent (Claude Fable 5.2), free hand; rules = handoff/INVARIANTS.md Part A.** Branch agent/phase8-20261113; new code in p8/, runs in runs8/. Read: handoff brief, framework specification and blueprint, routes report, notebook tail, checker and hunt code. Machine at 16:14: AC, GPU idle (564 MiB), CPU 17 %. Findings so far, all CPU, all on stored data or NON-TARGET laws (firewall p8.common.firewall_keys: frozen open list + listed order-five laws + ladder units):
  (1) Stored hunt, ALPS block (runs7h checks cache, read-only): 63 laws with a checker-accepted program; for 62 an accepted program is literally one of the law's own mask clauses (index in size order: min 2, median 22, max 100); the 63rd (H0207) is settled by the frozen symbolic control tools.ladder7.sym_job at call 33 in 0.1 s. So every stored acceptance is SYMBOLIC; the clause LoRA L2c-8B has no claim. Script: scratchpad triage_hits.py / ctrl_h0207.py (outputs quoted here).
  (2) Clause channel, room beyond the symbolic arm (p8/probe_depth.py, runs8/probe/depth_c.jsonl; stopped by me after 34 of 80 laws to free the CPU): 34 non-target HARD development laws: mask 10, greedy repair 4, ONLY by a uniform search over the wider variant space (premise subsets, repair premise subsets, up to 4 repairs; up to 2,500 calls or 90 s) 0, by none 20 (time caps hit: greedy 11, uniform 17). No sign of depth that a proposer could exploit there.
  (3) ALPS has a second, Lean-judged channel the lab never used: TrivialGoal (law |= x = y). Its judge (external/ALPS/judge/answer_spec.py) accepts ANY Lean proof of a statement it generates; its README reports that more prover budget barely helps (budget ladder 91/8/5/4/6). Vampire 5.1.0 (WSL2, approved) driver: p8/wsl_vampire.py, p8/tptp.py. Lean certificates generated automatically from Vampire refutations (p8/lean_cert.py: each inference re-derived by unification, parents instantiated explicitly, closed by core grind): 40 of 40 non-target trivial laws compile under core Lean 4.35.0 in about 1 s each, axioms propext / Classical.choice / Quot.sound.
  (4) ALPS status table (law text + public status only, p8/alps_extract8.py -> runs8/alps_status.json, sha256 of final_status.jsonl inside): 10,474 laws: TRIVIAL 3,080, NO_FINITE_MODEL 4,141, OPEN 1,906, HAS_FINITE_MODEL 1,042, AUSTIN_PROVEN 262, SATISFIABLE_ONLY 43.
  Running at this time: collapse tiers on 438 non-target HARD laws without a mask model (3 s: 41 proved trivial; 20 s and 200 s tiers in progress; p8/probe_triv.py), and certified proof material from 3,153 non-target trivial laws (p8/provedata.py). No GPU used. No target law has been given to any new arm.

- **2026-11-13 17:27:26 (system clock) - Phase 8: collapse-channel probes, tools ready, plan sent to the user before any long GPU run.** Numbers from stored files (python -m p8.probe_triv table; runs8/probe/triv_tier*.jsonl, triv_masks.json): 546 non-target development laws (train, HARD): 108 with a certified mask model; of the other 438, Vampire 5.1.0 --mode casc proves 41 trivial within 3 s (median 0.03 s) and only 3 more within 20 s; the 200 s tier on a sample of 60 is running. So prover budget barely helps (as in ALPS's ladder), and a collapse proof that needs guidance is rare but would be strongly attributable. Plain strategies without AVATAR or goal transformation (p8.tptp.CLEAN: D10, LRS) prove what casc proves on these laws within 5 s (runs8/probe/strat2_*.jsonl: D10 41 of 42 and 40 of 40; LRS 42 of 42 and 39 of 40) and all of their proofs translate to Lean. Lemma chains (p8/chain.py: one prover call with the conjecture W1 | ... | Wk | x = y stops at the first provable disjunct; proved lemmas become axioms): 11 of 11 solved chains (up to 13 cuts) compiled to core-Lean certificates of ALPS's TrivialGoal. Proof material: 3,141 of 3,153 non-target trivial laws proved by the clean strategies (runs8/data/proof_rows.json, 31,931 lemmas), giving 16,366 training rows on 2,812 laws and 1,956 held-out rows on 329 laws (runs8/data/step_rows_info.json; prompt p8step-v1; firewall asserted). GPU: preflight OK at 17:21; smoke tests only (Qwen3-0.6B, 50 training steps in 90 s, peak 2.07 GB; a 6-law arm run): scripts work, proposals parse (95 of 96). Development set for the arms: runs8/sets/dev.json (438 laws, never in training rows). Started on CPU at 17:24:47 as a CONTROL arm: symbolic clause sweep of the frozen list (p8/sweep8.py, masks + greedy repairs, branch limit 3,000, 30 s per law; runs8/sweep/clause.jsonl), with p8/watchdog8.ps1. First GPU run is prepared in p8/queue8.ps1 and NOT started: it waits for the user's go.

- **2026-11-13 22:10:30 (system clock) - Phase 8: one-hour parallel development push at the user's explicit request (22:05: about 30 agents at maximum effort, development only, LoRA runs after the hour).** My earlier CPU jobs were found dead at 22:05:34 (session restart; sweep at 115 of 4,016 targets: order five 52 swept, 0 accepted; ALPS 63 swept, 24 accepted = 23 mask + 1 greedy repair; the 200 s tier had written no result); both are resumable and were NOT restarted, so that the agents have the CPU. Three workflows launched at about 22:10, run ids wf_c00cfb0b-8dd (prover, Lean certificates, independent checkers, control arms: 11 builders), wf_9e251a2d-2b4 (LoRA-side pipeline without GPU: 10 builders), wf_c568152a-562 (new model channels, curriculum generation, learning rule, literature, record status, red team: 12 builders); every deliverable then gets one independent reviewer. Rules given to every agent: INVARIANTS Part A; no GPU; at most 2 workers and 120 s per command; non-target laws only (targets, the sweep outputs, the quarantine and the ALPS answer fields are off limits; the record-status agent checks public status only); no downloads; every existing file read-only, each agent writes only its own new files (p8/<own>.py, tests8/test_<key>*.py, runs8/agents/<key>/); no git writes; deadlines 22:40 (builders) and 22:58 (reviewers). Nothing is integrated or claimed until I have read the reports, rerun the tests and run the firewall check.
  Added 2026-11-13 22:13:19 : a fourth workflow, run id wf_daff4dfa-fbd (8 builders: proof skeletons by dominators as training targets, chain links checked by core Lean automation, a stronger exact clause checker, a proof-producing checker, prompt encodings, effort theory in core Lean, finite-side machinery, runtime review), same rules, deadlines 22:44 and 23:02. In all 41 builders, each followed by one reviewer.

- **2026-11-13 23:05:19 (system clock) - Agent push STOPPED at the user's instruction (the usage window had reset and the agents were running into the next one).** All four workflows stopped by me at about 23:04; no agent process left; CPU 2 %, GPU idle. The builders had NOT finished by their deadlines (22:40 / 22:44): at 23:04:50 only 1 of 41 agent directories had a REPORT.md (chain2) and none had a REVIEW.md. My mistake: I relied on the agents' own clock deadlines and set no hard stop. On disk, all UNREVIEWED and uncommitted: 37 new files in p8/, 41 files in tests8/, research/PHASE8_DESIGN.md, PHASE8_LIT_METHODS.md, PHASE8_TTT.md, proofs/phase8/, and scratch under runs8/agents/. No existing tracked file was changed by an agent (git status: only NOTEBOOK.md, edited by me). Nothing from the push is integrated, tested by me, or claimed. The pipeline tested before the push (commit ee9f302) is untouched.

- **2026-11-16 09:26:17 (system clock) - Takeover of the 41 unfinished deliverables by 8 Claude Opus 5.5 agents, at the user's request.** Workflow run id wf_a01daca5-9e1, launched 09:24. The 41 deliverables were grouped into 8 themed bundles, each agent reviewing the stopped builder's work, completing it to its original specification, testing it and writing REPORT.md, REVIEW.md and runs8/agents/_bundles/<bundle>.md: run-readiness (arm-audit, runtime-review, firewall-audit, tests, sampler); training-data (data-v2, skeleton, backgen, lawgen, encodings); prover-engine (chain2, strategies, oracle-headroom, closure, sat-lemmas); trivial-certificates (alps-judge, eqcheck, recert, lean-general, grind-links); attribution (report, controls, collapse-anatomy, design-doc, redteam, record-status); learning-loop (hunt, iterate, ttt-design, lit-methods, effort-theory); austin-certificates (clause-check2, austin-lean-a, austin-lean-c, austin-lean-b, checker-induction); new-channels (finite-machinery, bicyclic-linear, extra-axiom, treemodel, presburger). Same rules as before (INVARIANTS Part A, no GPU, non-target laws only, own files only, no git writes, no new agents), target finish 11:30. POWER: the laptop was on battery at launch (09:24:51: PowerOnline False, 74 %, about 85 min estimated), so every command longer than 30 s is gated on AC power and otherwise deferred to a 'needs AC' list. State at launch: deliverable code of 160-850 lines each on disk, two documents missing (record_check, PHASE8_EFFORT.md), five deliverables without tests.
  2026-11-16 09:39:47 : AC power restored (PowerOnline True, battery 62 %); the takeover agents' AC-gated commands may now run.

- **2026-11-16 11:12:37 (system clock) - Takeover finished; integration by me.** The workflow ended at about 10:58 (8 agents, no error). 41 deliverables: 38 complete, 3 partial (redteam, austin-lean-b, austin-lean-c); builder verdicts 10 sound, 31 sound with fixes. The harness refused report files written by subagents, so the reports exist only in the workflow journal; I wrote them out unchanged to runs8/agents/_bundles/<bundle>.md (one per bundle, with patches, incidents and conclusion).
  Tests (my rerun, 11:03-11:05, whole tests8/, 63 files): 674 passed, 1 skipped, 5 strict xfails (the known defects B1, B3, B4 of committed files), 0 failed. Firewall audit p8.check8 (11:05:43): 10 PASS, 3 FAIL, 3 WARN. FAIL 2b: 371 equations of the training material in a firewall class (lemmas, known lines or targets; no law: 2a PASS). FAIL 4b: my own pytest temp folder (synthetic fixtures of the firewall tests), deleted. FAIL 6b: order-five equation numbers in the record-status outputs, which the record-status task (public status of the open entries, by id) asked for, and in my bundle copy of it; by design, not a leak.
  INCIDENTS (all evidence kept, none used):
  (1) Firewall breach by a stopped builder (extra-axiom, 2026-11-13): in its pilot (g), one-step generalisations of two development laws were laws of firewall classes (ALPS NO_FINITE_MODEL); they went to Vampire inside E = [L, G] (rows M0bd6e0#0, M0e09fe#9); both Timeout at 2 s, so no result exists. Files runs8/agents/extra-axiom/pilot_g_00.*, pilot_g_01.*. The reviewer added a guard before every prover call.
  (2) handoff/data/clause_rows.json (12 rows) and clause_rows_patch.json (5 rows) hold 9 duality classes of the frozen open list (INVARIANTS B2). Checker cross-validation records of the austin-certificates bundle used them before detection (listed in runs8/agents/_bundles/austin-certificates.md); no Lean certificate was compiled for them and no verdict on them is counted. Every loader of that bundle now filters by firewall_keys().
  (3) Train/dev leak in my v1 rows: 8 laws of runs8/data/proof_rows.json (source alps:TRIVIAL) share a class with the phase-5 HARD development pool; 7 are dev.json laws below L0300 (L0020, L0067, L0098, L0114, L0134, L0205, L0237); 57 rows of step_rows.json. This CORRECTS my entry of 2026-11-13 17:27:26, which said they were never in training rows.
  (4) Two builders read outcomes of the reserved dev ids from L0300 up (skeleton: proved ids and the start of one proof; lean-general: per-rule step counts of 12 laws). Builders' contexts only; nothing trained or tuned on them. To be stated with any later evaluation on those ids.
  (5) runs8/sets/dev.json holds 32 laws in classes ALPS lists as OPEN (26 below L0300) and 23 in HAS_FINITE_MODEL classes; none is a firewall class (check 3 PASS) and none was proved by the 3 s and 20 s probes. Kept in the development set; any arm result on them is reported apart.
  (6) ALPS's judge (external/ALPS/judge/answer_spec.py, third-party) has a deny-list scan that two vacuous bodies pass (trivial-certificates bundle); our certificate check adds its own token guard. Reporting it upstream is the user's decision.
  APPLIED to committed files: p8/tptp.py (B1: proved_goal returns -1 or the first fitting goal instead of None; B3: an empty disjunction raises), p8/chain.py (B1: candidates and cuts deduplicated up to renaming and side swap), p8/lean_cert.py (B4, B5: CertError instead of IndexError), p8/wsl_vampire.py (the proof is kept from its 'SZS output start' line, was the last 60,000 characters, which cut 1 proof of the training corpus; flag for incomplete strategies), p8/steps8.py (clean(): a row is dropped when its law, its target or a known line is in a firewall class or in a class of the development pool; build() unchanged, so the kept rows are the old rows), p8/queue8.ps1 (watchdog, lora8b, arm8b, ids below L0300), p8/check8.py (2b now covers the trainer's input files; the proof corpus is reported as 2e, WARN), tests8 (the five xfail marks removed, one assertion changed to == -1). New: p8/arm8b.py gains --legs multi_c (default; p8.chain2.legs2: each round also runs x = y alone from the law and the current cuts; the prover-engine review found that plain multi-goal legs prove the easiest disjunct, so in its stored run x = y was proved in round 0 for none of 15 laws that D10 proves alone for 12, which penalises a proposer that offers many provable lemmas).
  Rows rebuilt (python -m p8.steps8 rows, 11:09:09): train 16,082 rows (284 dropped), held-out 1,929 rows (27 dropped), sha256 52045bab... and 22aa90c0...; the old files are kept in runs8/data/v1_unfiltered/ (step_rows.json sha256 dd2d310b...). check8 --only 2,3 afterwards: 2a PASS, 2b hits only in proof_rows.json (now 2e), 3 PASS.
  Not adopted for the first run (reviewed, tested, kept for later): the L10 + W0 portfolio at 1 s, the v2 rows and other encodings, the controls of p8/controls8.py (need a hook in the arm), the Austin-side certificate routes. Nothing is claimed.
  (the night run of 2026-11-16/17 is the next entry)
  After integration: whole tests8/ 11:17:52-11:20:12: 679 passed, 1 skipped (a Lean compile gated by CHAIN2_LEAN), 0 failed (11 tests had asserted the old defects, the old rows or the old leg function, and were updated). check8 --only 1-6: 9 PASS, 4 WARN (2c, 2e, 6c, 6d: equation-level or the evidence files of incident 2), 1 FAIL (6b, by design as above). Commits c92817a (core fixes), 07bc8e6 (arm8b, lora8b, chain2, queue8), 5522325 (the other reviewed modules and check8), 3248760 (tests8), 07d9733 (research notes, proofs/phase8). The first GPU run (p8\queue8.ps1, about 2 GPU-hours) waits for the user's go.

- **2026-11-16 23:45:56 (system clock) - Night run, part 1: the user's go at 22:15 ("work all night, one verified piece of new mathematics from the LoRA"; no subagents). What ran, what was measured, what changed.** All numbers below are from stored files named in the line.
  GPU: preflight OK at 22:20:21 (174 W); training `artifacts/phase8/step-4B-r0` started 22:20:28 (p8.lora8b, 1,000 steps, rows sha256 52045bab...). From 22:20:30 the driver reported an active software power cap of 55 W (default 175 W; nvidia-smi -q -d PERFORMANCE/POWER); I changed no setting and told the user, who switched G-Helper to Turbo at about 22:38; the cap was gone at 22:38:16. Training finished 23:23:49: held-out loss 0.629 (step 100), 0.576 (300), 0.536 (500), 0.523 (700), 0.516 (1,000); train_info.json.
  Symbolic sweep of the frozen list (CONTROL; p8.sweep8; runs8/sweep/clause.jsonl, five runs, provenance files clause_prov*.json): the first four runs were too slow because single checker calls took up to 87 s; run 5 (`run2`: one process per law, 6 s wall limit, budget 48 calls) finished 23:41:17. Table (python -m p8.sweep8 table): targets 4,016, swept 4,016; ALPS hard tier 3,964 swept, 995 with a checker-accepted clause program (994 mask, 1 greedy repair); order five 52 swept, 0 accepted; 2,132 time-capped without a program. These 995 are symbolic control results (checker-accepted, not Lean-verified, ALPS judge not run).
  Development set (phase-5 pool, ids below L0300, multi_c engine, runs8/arms/*_dev_s0): Srand 30 of 244 solved (all by the prover alone in round 0), Senum 28, Sretr 28; differences are timing noise of 2 s legs under load. Secondary from here on: 106 of its unsolved laws have finite models (new-channels bundle).
  Prover alone on laws ALPS lists as OPEN (runs8/sets/open_all.json, 1,702 classes; p8.tier8, D10 and LRS at 5 s): 0 proved in the first 1,065 runs (about 530 laws); paused to free the CPU.
  New benchmark `known` (runs8/sets/known.json, p8.sets8 known): 115 non-target laws resolved in the public record but hard for quick provers (103 ALPS evaluation-pool rows outside the frozen list, 12 ALPS TRIVIAL rows that our clean strategies did not prove at 5 s). No resolution is read. Prover alone (python -m p8.tier8 table --set known): Vampire D10/LRS at 5 s 6 of 115; `--mode casc` at 60 s 3 more.
  Leverage of true lemmas on the 39 slowest stored proofs (p8.leverage8, runs8/night/leverage/*.json, an oracle used only to choose the engine): at 0.5 s, Vampire alone 1; lemmas of the stored proof through multi-goal legs 7, through `single_c` (every candidate alone, then multi-goal) 20 (1 pass) or 21 (3 passes); 30 % of the lemmas 9 to 11.
  Provers added with the user's OK at 23:10 (name, source, size stated): Twee 2.6.1 (GitHub release, 2.7 MB, sha256 fe5159ba... verified), Prover9 2009-11A and libladr4 (Ubuntu archive, 78 KB and 168 KB), E prover 3.5.1 (Ubuntu archive, 947 KB; NOT usable: it needs libpicosat1, which I did not fetch). Unpacked under lab/external/, no system install. p8/wsl_vampire.py runs them; p8/prov8.py builds jobs and reads proofs.
  Hints (Veroff's proof sketches): Prover9 at 1 s on the 39 slowest laws: alone 2; with all lemmas of the stored proof as hints 22; with 30 % of them 11; the middle lemma 7; the last three 6 (runs8/night/leverage/lev_hints9_b1.json). Every Prover9 proof was re-proved link by link by Vampire (certify_chain).
  LoRA on `known`, engine hints9 (Prover9 10 s, k = 32): a first run put ALPS's diamond notation into the prompts (set files kept ALPS's notation; 25 % parsable proposals); stopped, kept as runs8/arms/L1h_known_s0_badprompt, fixed in p8.arm8b.load_set. Second run, round 0: 3,667 of 3,680 proposals parsable, 23.4 distinct per law. Proved by Prover9 after rounds 0 and 1: no hints (Hnone, 1 round) 7; LoRA hints (L1h) 14 then 15; retrieval hints (Sretrh) 15 then 18; Vampire-chain certified 6, 13, 16. Union of round 0: 16 laws; one law only with LoRA hints (R042), one only with retrieval hints (R041). So hints double what the prover reaches, and the LoRA is NOT ahead of retrieval. L1h on `known` was stopped after round 1 at 23:43 to free the GPU (resumable).
  Protocol research/PHASE8_NIGHT_PROTOCOL.md (arms, engine hints9, credit rules) and the code were committed at 23:42:36 (1761487) BEFORE any open law was used. Then: p8\night8_hard.ps1 started 23:43:13: arm L1h on runs8/sets/hard_c00..c05 (2,969 hard-tier targets without a clause program, 6 random chunks), 2 rounds, b = 10 s.

- **2026-11-17 01:34:47 (system clock) - Night run, part 2: the user's LoRA breakthrough brief; return to the obstruction channel.** The user's messages between 00:10 and 01:25: (1) stop offloading work to other technology, engineer fast LoRA cycles, post all work as it happens; (2) the LoRA must be a generator, not a ranker; (3) the brief esearch/LORA_BREAKTHROUGH_BRIEF.md (saved unchanged at 01:26): the LoRA's job in David's design is q(repair | obstruction trace), certified-only learning (I7), discovery as a by-product of repair (Level 3), headline test C14.1 (actual obstruction against facts-only, unrelated and none); minimal governance until a candidate exists; deviations only on measured evidence written here first. The brief also corrects my equation E2: importance weights q/r on certified samples keep any sampling temperature consistent with I7.
  What ran between 23:45 and 01:25 and is OFF the brief's design (kept as diagnostics, no claim): Prover9 hints (random hints did as well as LoRA hints: 17 against 15 of 115, retrieval 19, none 7; and Prover9's default max_weight 100 emptied the search on 419 of 500 targets, run stopped); Twee as engine (alone it proves 83 of the 115 benchmark laws within 90 s); test-time training of the free lemma sampler (runs8/loop/known/ttt_b against frz_b: new prover-confirmed lemmas per round 41, 30, 75, 81, 143, 151 against 41, 19, 15, 20, 18, 26, but the lemmas are one to three inference steps from the law and no law was solved); exact recall of the lemmas of 83 Twee proofs by the sampler: 43 of 1,583 (2.7 %), 0 of 396 lemmas above 40 symbols (p8/recall8.py). Structure found in those proofs: 66 of 83 contain a lemma of at most 9 symbols, 47 a lemma of 4 symbols. The ranker arm (p8/select8.py) is dropped at the user's instruction; its symbolic versions solved 0 of 32.
  Symbolic engine results of this period (control credit, not LoRA): finite-model sweep of the laws ALPS lists as OPEN (runs8/fin/open_all.jsonl, p8/fin_sweep8.py, finished 01:22:20): 407 of 1,702 laws have a nontrivial finite model (two independent table checkers; Lean certificates not compiled yet).
  Obstruction channel, first measurements on NON-TARGET laws:
  (a) Construction side (p8/obs8.py, runs8/obs/episodes_sample60.jsonl): 60 laws, 779 obstructions (failing branches of the clause checker); the repair grammar of spec 4.2 (premise subsets of the failing branch) has at most 2^3 = 8 candidates per obstruction (median 1 exceptional product); 21 obstructions have a certified one-clause repair, in all 21 the repair without premises is certified, none needs a proper subset. On this grammar CEGIS without learning (baseline 8) reaches every certified repair within two checker calls, so a learned order has nothing to gain there; a 600-law run is in progress to confirm.
  (b) Proof side, obstruction = failed saturation state (p8/gen8.py, runs8/gen/episodes.jsonl): attempt E = [law] with ALPS's judge query (B) (Vampire, otter loop, 1 s); repairs = one-step generalisations G (E = [G]). First 100 laws: ALPS non-target statuses: 39 laws do not saturate alone, 445 candidate repairs: 390 collapse, 54 undecided, 1 certified (1 law); phase-5 development laws: 27 do not saturate, 323 candidates: 282 collapse, 25 undecided, 16 certified (4 laws). Mining of the whole non-target pool (2,188 laws) started 01:33:59.
  Governance from here (the brief, section 4): proposers propose and exact checkers accept; provenance before checking; I7; the frozen dated open list; no answer files; every certified artifact is checked automatically against the whole frozen list. A generalisation that the symbolic miner certifies and that settles an open entry is a symbolic by-product: it goes to the ledger with that label.

## 2026-11-17 02:32:29 — Phase 8, pivot: math-first LoRA augmentation (user directive); first finding: certified cones and the L3 ledger

**Directive.** At about 02:17 the user stopped the night run ("STOP WORK, PIVOT TO THIS IMMEDIATELY") and gave a new
phase directive, saved unchanged as `research/LORA_PHASE_DIRECTIVE.md`. All my jobs were stopped at 02:18:26: the
C14.1 cycle c3 (the `act` adapter `artifacts/phase8/rep_c3_act` is trained, 120 steps, held-out loss 0.0128 at step
100; its evaluation had not finished; the other three arms never started) and the one-step generalisation control on
the hard-tier targets (`runs8/gen/episodes_hard_all.jsonl`, 600 of 2,969 laws; not read, not continued).
Re-read before starting, as the directive asks: `handoff/framework/lora_discovery_specification.md`,
`work/blueprint.md`, paper sections 6 (D6.3 to P6.14), 12 (D12.1 to P12.9) and 14 (C14.1), and D9.8 (obstruction arms),
and the lab's own `proofs/EffortSharp.lean`.

**Earlier results of this night that the new work builds on (all without a LoRA claim).**
- Construction side: breadth-first CEGIS over the fixed repair grammar (depth 5, 130 checker calls per law) on the
  2,969 hard-tier targets: 0 certified programs, 188,322 obstructions (`python -m p8.deep8 stats --set hard_all`).
- The repair grammar's programs grow past 8,000 characters by depth 5 to 8 (random-repair test, 60 pool laws, beam 4,
  depth 10: 2 laws certified, both with 2 clauses; 375 of 3,006 checks ended at the size limit).
- `act` arm of the clause-repair task (Qwen3-0.6B, 120 steps): held-out certified cross-entropy 0.0128 nats per token,
  about 0.8 nats per repair: the repair is a copy of the failing branch plus one binary choice. On that channel the
  comparison "actual obstruction against none" is not informative.

**Finding X1 (02:24 to 02:30, CPU only, stored certified data).** Objects: a law G is more general than L when
L = G sigma. (down) a model of G with two elements is a model of every instance; (up) G |- x = y implies the same
for every generalisation of G.
- Cone identity on the stored one-step episodes (`python -m p8.cone9 cones`): 18,268 certified verdicts, 25,486
  comparable pairs G2 >= G1, 0 violations of (up); 3 undecided candidates lie above a collapsed one (their verdict
  is free).
- L3 mechanism on dev laws (`python -m p8.cone9 l3`, file `runs8/cone/l3_dev.json`): of 284 certified generalisations
  (from 85 pool laws), 167 settle at least one OTHER pool law (by instance, or by rewriting with the rule T_G -> x);
  2,513 (artifact, law) pairs; 132 distinct other laws, 88 of them laws whose own saturation did not end. Mean 8.8
  other laws per artifact, maximum 39. By pool of the settled law: A (ALPS statuses, the population of the open list)
  42 laws, 8 of them not saturating alone; D 90 laws, 80 not saturating alone. 62 distinct artifact laws carry the
  transfer.
- Automatic ledger check against the frozen open sets (matches written to `runs8/cone/ledger_matches.json` at 02:28
  before any judge call; `python -m p8.ledger9 confirm --t 5`, 02:29:37 to 02:30:02, file
  `runs8/cone/ledger_confirmed.json`): 19 hard-tier entries and 31 ALPS-OPEN entries are instances (of the law or its
  dual) of a certified artifact; ALPS's construction judge as reproduced by `p8.saturate8` (Vampire 5.1.0: (A) E |-
  law in casc mode, (B) E plus two distinct elements saturates under a complete strategy) accepts all 50 with
  E = [G]; judge times at most 0.11 s. 13 distinct E; `x = (y*(x*x))*((y*z)*y)` alone covers 8 hard-tier and 14
  ALPS-OPEN entries. None of the 31 ALPS-OPEN entries is among the 407 with a finite model from the earlier sweep.
  STATUS OF THIS: checker-accepted by the benchmark's ATP judge, not Lean-verified. Proposer: the fixed one-step
  generalisation grammar (CEGIS without learning) on non-target laws, then the ledger. The LoRA has no part in it.
  Not yet done: public-record check, `tools.tt_check`, Twee cross-check, a second look at whether ALPS already
  treats instances of proven laws as settled. No claim until those are done.

**What this changes.** The directive's third escalation condition (a certified artifact that settles dev laws it
was not asked on) holds on stored data, also inside pool A. The repair menu of the proof side is a poset with two
certified cones, and the same structure is in David's own menu NGen (D6.5): sufficiency (R1) is closed under
strengthening, non-vacuity (R2) and nontriviality (R3) under weakening. The mathematics of this phase is written in
`research/PHASE8_CONE_CALCULUS.md`; every run from now on has its prediction in this notebook first.

## 2026-11-17 02:37:13 — Prediction P1 (before the run): the cone effort formula E5 is exact

Equation E5 (`p8/effort9.py`, derivation in `research/PHASE8_CONE_CALCULUS.md`): for a poset menu with certified set
V, certified-collapsed up-set Z, undecided rest U and proposer q, cone search (draws above a checked collapsed
element are skipped at no checker cost) has
E[calls] = 1 + sum_{a in U} q(a)/(q(a)+q(V)) + sum_{a in Z} q(a)/(q(V)+q(Z n down(a))); with memory of tried points
only the last sum is sum_{a in Z} q(a)/(q(V)+q(a)); with no memory E[calls] = 1/q(V).
Prediction: on 40 random poset instances (subset lattices of 3 to 5 atoms, random up-set Z, random V, random q),
20,000 simulated searches per instance and mode, every |z| between simulation mean and closed form is below 3.5
(120 comparisons; an exact identity should give about 0 to 1 values above 2.6). A larger |z| refutes the formula.
Second prediction, stored one-step menus with a uniform proposer: effort(cones) <= effort(points) <= effort(none)
on every law (ordering forced by the formula), and the mean saving of cones over points is small (below 10 %),
because one-step menus have few comparable pairs per collapsed candidate (25,486 pairs over 18,268 candidates).

## 2026-11-17 02:54:13 — P1 outcome; prediction P2 (before the run): cones in the deeper lattice, certified ascent

**P1 outcome** (`python -m p8.effort9 check`, `stored`; 02:48 to 02:53). Exact check: on 200 random instances
(7 or 15 menu elements, rational q, some mass on unparsable outputs) the closed forms of E5 for cone search and for
point memory EQUAL the recursion of the search protocol itself as rational numbers in 400 of 400 cases. The Monte
Carlo part of the first version was too slow in pure Python (stopped twice, no result used); the exact check
replaces it. Stored one-step menus with a certified element (85 pool laws), uniform proposer: expected checker
calls cones 3.362, points 3.677, none 5.354; cones save 8.6 % over points (predicted: below 10 %), and the forced
ordering holds. P1 is confirmed. E5 is "numerically checked exactly", not yet formalised.

**Prediction P2** (lattice above each pool law to depth 3, `python -m p8.lattice9 explore --depth 3`): derived from
the cone lemmas and the measured level-1 rates (collapse 89 %, undecided 9.7 %, certified 1.6 %).
- (a) Share of new level-2 nodes labelled by cone inference without a checker call: at least 50 %. Reason: a level-2
  node above a non-collapsed atom is usually also above another atom of the same law, and 89 % of atoms collapse.
- (b) No violation of the cone lemma can occur among checked nodes (it is a theorem; a violation is a bug).
- (c) Certified ascent: at least 25 % of the 85 laws with a level-1 artifact have a certified artifact at level 2
  or 3 that is strictly more general than a level-1 one; the mean number of other pool laws settled per MAXIMAL
  artifact is at least 1.3 times the level-1 mean of 8.8 (the yield is monotone under generalisation by the down
  lemma; the factor is the guess).
- (d) Depth adds reach: at least 5 laws with no certified node at level 1 get one at level 2 or 3.
A result below (a) 50 %, (c) 1.3 times or (d) 5 laws counts against the corresponding guess, not against the lemmas.

## 2026-11-17 03:02:58 — P2 outcome; Lean; prediction P3 (before the run): the cone cost as a LoRA loss, C14.1 arms

**P2 outcome** (`python -m p8.lattice9 explore --depth 3`, 02:54:13 to 02:56:19, 3,731 checker calls;
`runs8/lattice/pool_d3.jsonl`; `python -m p8.lattice9 ascent`).
| level | nodes | labelled by cone inference | collapses | saturates | undecided |
|---|---|---|---|---|---|
| 1 | 18,268 | 0 | 16,215 | 284 | 1,769 |
| 2 | 13,538 | 11,196 (83 %) | 11,847 | 1,011 | 680 |
| 3 | 5,301 | 3,912 (74 %) | 3,913 | 1,210 | 178 |
(a) predicted at least 50 % of new level-2 nodes labelled without a call: 83 %. (b) no violation. (c) laws with a
level-1 artifact that also have a certified strictly more general artifact: 28 of 85 (33 %, predicted at least
25 %); other pool laws settled per artifact: 8.85 for the 284 level-1 artifacts, 12.38 for the 203 maximal
artifacts, factor 1.40 (predicted at least 1.3); distinct other laws settled 132 to 144. (d) laws with a certified
node only above level 1: 24 (predicted at least 5); 109 laws have a certified generalisation (85 at level 1).
All four parts of P2 hold.

**Lean** (`proofs/phase8/ConeLemmas.lean`, core Lean 4.35.0, compiled here at 02:56, exit code 0, no sorry, axioms
propext only, sha256 12ABAB30A81124FEC100519F96282A9C80804DD576824190DEBDFC468859F62B): `holds_instance`,
`nontrivial_down`, `collapses_up`, `cone_disjoint`, `subst_subst`; for the repair menu of D6.3 and D6.5:
`r1_stronger`, `r2_weaker`, `r3_weaker`, `certified_convex`, `r2_fail_stronger`, `r1_fail_weaker`, `refuter_prunes`,
`ng_mono`, `ng_excludes`.

**Literature pulled** to `research/papers/` (02:57): Mannila and Toivonen 1997 (borders of theories), Golovin and
Krause 2011 (adaptive submodularity, arXiv 1003.3967), Sundaresan 2006 (guessing under source uncertainty,
cs/0603064), arXiv 2403.03997 (LLM-guided enumerative synthesis in a CEGIS loop), arXiv 2512.07087 (Equational
Theories Project).

**Engineering** (`p8/conelora9.py`). Menu of a law: its lattice to depth 3 with certified verdicts (109 laws, 77 for
training, 32 held out, 8,883 nodes; median 88 nodes and 15 certified per law). The adapter generates the text of a
node; q(a) is the probability of that text. Loss of the augmentation: ln C(q; s), C = E5(q) + eps / q(V), eps = 0.1
(expected checker calls of cone search plus the cost of the draws), differentiated through every menu probability.
Comparators on the same stream of states and the same number of steps: `ce` (token-mean cross-entropy of one
certified repair, the plain LoRA) and `mass` (-ln q(V)). One adapter serves the four obstruction arms; training
inputs are act, facts and none.

**Prediction P3** (Qwen3-0.6B, 200 steps of 2 states, seed 0; evaluation on the 32 held-out laws, closed form on
the scored menus plus 300 simulated searches per state).
- (a) Exactness on a real proposer: the mean of the simulated cone searches differs from the closed form E5 by less
  than 0.05 checker calls on average over the held-out states.
- (b) For the same q the filter can only help (theorem): calls(arm as a system, act) <= calls(act without pruning).
- (c) Augmentation against plain LoRA (direction from the gradient of E5, size is a guess): expected checker calls
  with the cone filter, held-out states with a trace: cost < mass and cost < ce, each by at least 3 %. The certified
  mass q(V) of `cost` may be lower than that of `mass`.
- (d) C14.1 on this channel (identity: log effort gain = filter part + proposer part): as systems, act needs fewer
  expected calls than facts, unrel and none. With the same filter in every arm the proposer part (act against
  facts) is predicted between 0 and 0.05 nats. A clearly negative value means the adapter reads the trace wrongly.
Refutation: (a) fails if the difference exceeds 0.05; (c) fails if `cost` is not below both comparators.

## 2026-11-17 03:08:18 — Ledger entries: Trace-Tree check does not discriminate; Twee cross-check; frozen-model reference

**Novelty check of the 50 ledger entries (03:06 to 03:08).** `tools.tt_check` (quarantined index only) returns
"settled" for all 19 hard-tier entries, and also for every one of the 2,969 entries of `runs8/sets/hard_all.json`;
it returns "listed" for all 31 ALPS-OPEN entries and for every one of the 1,702 entries of `open_all.json`
(`runs8/cone/ledger_tt.json`; ids of `hard_all` equal those of `research/hunt_open_list.json`, 2,969 of 2,969).
A verdict that is the same for a whole open set carries no information about one entry: the tool recognises
"results" by structure and was calibrated on the 32 order-five laws only; a file of the quarantined repository that
lists the ALPS laws next to its known results would produce exactly this. Consequence: novelty against Trace-Tree
is UNDETERMINED for every ALPS entry, for these 50 and for the 995 clause-program entries of the earlier sweep alike.
I do not open the quarantine. The entries stay "open on the frozen ALPS record, checker-accepted by ALPS's ATP
judge, proposer = fixed grammar plus ledger, novelty against Trace-Tree not established".
Deeper artifacts change nothing on the open sets: with the 1,950 distinct certified artifacts of the depth-3 lattice
the ledger matches the same 19 and 31 entries (`runs8/cone/ledger_matches_d3.json`); dev transfer with them: 140
other pool laws settled, 98 of them not saturating alone.
Twee 2.6.1 on "E |- x = y" for the 14 distinct E of the entries: status GaveUp after 0.01 to 0.02 s for all 14
(`runs8/cone/ledger_twee.json`): no proof of a collapse and an immediate stop, consistent with the judge, but not
an independent certificate of a model.

**Frozen base model on the lattice task** (`python -m p8.conelora9 eval --adapter none`, 32 held-out laws, 128
states, 96 with a trace; `runs8/cone/eval_base.json`): simulated cone search minus closed form E5 = +0.0037 calls
(P3(a) holds for this proposer). Expected checker calls, arms as systems: act 4.686, facts 6.091, unrel 5.066, none
5.185; same filter in every arm: act 4.686, facts 4.713, unrel 4.059, none 4.536; q(V) about 0.001 (the untrained
model puts almost no mass on menu texts; E5 depends on ratios only).

## 2026-11-17 03:12:19 — P3 partial outcome (plain LoRA); predictions P4 and P5 (before the runs)

**P3, plain LoRA `ce_s0`** (200 steps, 3.5 min; `runs8/cone/eval_ce_s0.json`; 32 held-out laws, 96 states with a trace).
| expected checker calls (closed form E5) | act | facts | unrel | none |
|---|---|---|---|---|
| arms as systems (only act prunes the cones of the trace) | 1.934 | 2.193 | 2.229 | 2.197 |
| same cone filter in every arm | 1.934 | 1.931 | 1.972 | 1.930 |
| point memory, no filter | 2.459 | 2.476 | 2.513 | 2.490 |
q(V): 0.316, 0.313, 0.296, 0.306; mass on menu texts 0.49. Simulated minus closed form: +0.0027 calls (P3(a) holds).
P3(b) holds (1.934 with the filter against 2.19 for the same adapter without the record). P3(d): as systems act
beats facts by 0.26 calls; with the same filter the proposer part is act minus facts = +0.003 calls and, in log
effort, none 0.4801 against act 0.4924: the plain adapter gains nothing from reading the trace; the whole C14.1
gap of this system is the checker's cone filter (I_filter), as the decomposition allows.

**Prediction P4** (`p8/conehunt9.py`, adapters `cost_s0`, `ce_s0` and the frozen model; act arm; k = 8 samples, 2
rounds; tasks: the non-saturating pool laws with no certified node in the depth-3 lattice and not settled by another
law's artifact, about 1,390 laws). No derivation gives the off-lattice certified mass, so these are stated guesses.
- (a) At least 60 % of the parsed proposals that imply their law are already labelled in the lattice or lie in a
  certified cone: no checker call.
- (b) Of the proposals that reach the judge, at most 5 % are certified. Laws settled by an adapter-proposed artifact
  outside the fixed grammar: between 1 and 30. Zero means: no reach beyond the grammar on dev laws at this size.
- (c) The frozen model settles none.
- (d) Open-list matches of the new artifacts (automatic check): 0.

**Prediction P5** (losses `list`, `point`, `l3`; same states and steps as P3).
- Ordering forced by the definitions: on the cone-search metric, cost <= point <= list is the expected direction;
  size unknown, guessed 1 to 5 % per step of the ladder.
- L3 loss (cost per settled law; Y4 and "the first hit is distributed as q on V"): yields on the held-out menus
  are 9.5 laws for a uniformly drawn certified artifact and 24.9 for the best one per law. Prediction: the `l3`
  adapter has E[Y of the first hit] at least 1.3 times that of the `cost` adapter, with expected calls at most 1.15
  times, so at least 1.15 times more laws settled per checker call.

## 2026-11-17 03:28:20 — P3 outcome (seed 0); E6; Lean bounds; P4 first round; prediction P6 (before the run)

**P3 outcome, seed 0** (`runs8/cone/eval_{base,ce_s0,mass_s0,cost_s0}.json`; expected checker calls of cone search on
the 96 held-out states with a trace, closed form E5; every adapter 200 steps of 2 states on the same state stream).
| adapter | calls, act with the cone filter | facts | unrel | none (arms as systems) | same filter: act / facts / none | q(V) act | simulated minus E5 |
|---|---|---|---|---|---|---|---|
| frozen | 4.686 | 6.091 | 5.066 | 5.185 | 4.686 / 4.713 / 4.536 | 0.001 | +0.0037 |
| ce (plain LoRA) | 1.934 | 2.193 | 2.229 | 2.197 | 1.934 / 1.931 / 1.930 | 0.316 | +0.0027 |
| mass | 1.583 | 1.792 | 1.812 | 1.836 | 1.583 / 1.615 / 1.649 | 0.639 | -0.0017 |
| cost (augmentation) | 1.376 | 1.506 | 1.594 | 1.487 | 1.376 / 1.376 / 1.364 | 0.631 | +0.0025 |
(a) holds for all four proposers (|difference| at most 0.004 calls, predicted below 0.05). (b) holds. (c) holds on
this seed: cost is 13.1 % below mass and 28.9 % below ce (predicted at least 3 %), and its q(V) is slightly lower
than that of mass, as the derivation allowed. (d): as systems act beats facts for every adapter (0.26, 0.21, 0.13
calls); behind the same filter the proposer part is zero within noise for ce and cost and +0.03 calls for mass: the
adapters do not learn to use the trace; the C14.1 gap of the system is the checker's cone filter. With point memory
and no filter the cost adapter is WORSE with the trace shown (act 1.813, none 1.681): it has learned that the cones
of the trace are free, exactly as the loss tells it. Training time: ce 3.5 min (2 sequences per step), mass 3.8 min
(about 30), cost 7.7 min (about 145 sequences per step, 6.4 GB). Repeatability: seeds 1 and 2 are queued.

**E6 (bisection on a monotone chain; `python -m p8.effort9 chain`, 03:13).** On a chain c_1 < ... < c_n of a menu on
which the certified side is a down-set and the failures an up-set, a proposer that predicts the cut point K with
law pi finds the maximal certified element by alphabetic search with E[calls] <= CE_bits(P, pi) + 2 (Gilbert and
Moore 1959 code lengths ceil(log2 1/pi_K) + 1; one threshold question per code bit). No separate prediction entry
was written; the bound is the prediction. 2,000 random chains of 4 to 60 elements with mismatched predictors: the
bound holds in all cases (smallest slack 0.685 calls); mean cross-entropy 4.10 bits, mean expected calls 4.48,
against 8.11 for guessing the cut point in decreasing pi (the T12.3 regime) and 16.98 for linear ascent.

**Lean** (`proofs/phase8/ConeEffortBounds.lean`, Mathlib, compiled from `C:\Users\dimen\mdtools\lean\MDProofs` in 616 s,
exit code 0, no sorry, axioms propext, Classical.choice, Quot.sound): `self_le_down`, `cones_le_points`,
`sum_points_le`, `points_le_inv_mass`: calls(cones) <= calls(points) <= 1/q(V).

**P4, first round** (`runs8/conehunt/cost_s0`, 1,485 laws, 8 samples each): 11,880 samples, 10,722 parsed, 2,360 imply
their law; 244 already labelled, 2,095 inside a certified cone, 21 sent to the judge: 0 certified, 11 collapsed, 10
undecided. (a) holds (99 % free, predicted at least 60 %). The other parts wait for the second round and the two
comparison runs.

**Cover lemma and closure theorem (written before the check).** Every substitution is a product of elementary ones
(a variable to a product of two fresh variables; two variables identified). Hence every proper generalisation of a
law L lies above an UPPER COVER of L, and the covers are: (split) one variable's occurrences divided into two
blocks, one block renamed; (fold) a product u*v of two variables that occur nowhere else replaced by one variable.
With the cone lemma (`collapses_up`): if every upper cover of L collapses, no proper generalisation of L has a
model with two elements. So the emptiness of V(s) for the generalisation menu (the coverage clause of T12.3) has a
certificate of a few checker calls.
**Prediction P6** (`python -m p8.cone9 closure`): (i) every stored lattice node (37,107) lies above an upper cover of
its law (a miss is an error in the lemma or the code); (ii) at least 70 % of the 1,485 unsettled dev laws are
certified closed; (iii) at most 1 % get a certified cover.

## 2026-11-17 03:39:17 — P6 and P4 outcomes; prediction P7 (before the run): law generators with yield weights

**P6 outcome** (`python -m p8.cone9 closure`, 03:28:26 to 03:35:56, 5,988 saturation calls;
`runs8/cone/closure_pool.json`). (i) The cover lemma holds on all 37,107 stored lattice nodes (exact check).
(ii) Certified closed (every upper cover collapses, hence no proper generalisation has a nontrivial model): 466 of
the 1,485 unsettled dev laws, 31.4 %. The prediction "at least 70 %" is REFUTED. The error was mine: a law has a
median of 11 covers and a cover is undecided with rate 0.097, so the share with no undecided cover is about
0.903^11 = 0.33; I had used the per-candidate collapse rate as if it were a per-law rate. (iii) 3 laws (0.2 %)
get a certified cover that the earlier one-step grammar did not contain (it lacked the two-block splits); 1,016
laws have an undecided cover and none certified.

**P4 outcome** (`python -m p8.conehunt9 table`; 1,485 laws, 2 rounds of 8 samples; the frozen-model run was still
going when this was written).
| proposer | samples | parsed | imply their law | already labelled | in a certified cone | judged | certified | collapsed | undecided | laws settled |
|---|---|---|---|---|---|---|---|---|---|---|
| cost_s0 | 23,760 | 21,435 | 4,680 | 485 | 4,168 | 27 | 0 | 17 | 10 | 0 |
| ce_s0 | 23,760 | 22,171 | 10,501 | 1,435 | 8,898 | 168 | 0 | 131 | 33 | 0 |
(a) holds: 99.4 % and 98.4 % of the proposals that imply their law cost no checker call. (b) is REFUTED at its lower
end: no law is settled, so at this size the adapters have no reach beyond the fixed grammar on these laws. The
cones explain it: almost all of the reachable menu above these laws is certified dead (and for 466 laws all of it).
Here the coverage clause of T12.3 binds, not the proposer. (d) holds trivially (no artifact).

**Consequence for Level 3.** Inside the generalisation menu of a dev law the grammar with cones is complete and
cheap. A certified artifact that it cannot reach must be a nontrivial law that is NOT a generalisation of a dev law.
Test: a generator of laws, trained only on certified artifacts of the 77 training laws (1,258 distinct), plain
(`uni`) and with yield weights (`yield`: multiplicity = min(20, 1 + training laws settled), 3,305 rows; Y4), 4,000
samples each, new laws to the judge, certified ones to the ledger (`p8/lawgen9.py`); control: 4,000 random edits of
training artifacts. Ground truth for invention: 538 certified artifacts of the 32 held-out laws that are not among
the training artifacts.

**Prediction P7** (guesses except where marked).
- (a) At least 20 % of the new laws a generator sends to the judge are certified; the random-edit control reaches
  at most half the generator's rate.
- (b) Each generator writes at least 10 of the 538 held-out artifacts exactly; the control writes fewer than `yield`.
- (c) Certified new laws settle at least 1 pool law that no training artifact settles; `yield` settles at least 1.2
  times as many per judged law as `uni` (direction from Y4: weight on general artifacts moves samples to laws
  with larger down-cones).
- (d) Open sets, automatic: the generators re-find some of the 50 earlier entries; entries outside those 50: none
  expected. Any such entry is a candidate and goes to the judge and then to controls before anything is said.

## 2026-11-17 03:40:20 — Prediction P8 (before the run): can the adapter itself learn to use the failure trace?

So far the C14.1 gap of the system is the checker's cone filter (I_filter); behind the same filter the adapters gain
nothing from the trace (I_infer about 0), and the cost adapter, told by its loss that the cones of the trace are free,
is worse when the filter is taken away. Variant `costnf`: the same cone cost, but in training the cones of the shown
trace are NOT free (`--prefilter 0`): mass above a shown failure costs its E5 term, so the only way to lower the loss
is to read the trace and move mass off its cones. New evaluation row: cone search in which the record of the trace is
given to no arm's search system (`callsN`), and the share of menu mass inside the cones of the trace (`onF`).
Prediction: for `costnf`, on that row, act needs at least 0.05 fewer expected calls than facts and than none, and
its mass inside the cones of the trace is at most half of what it has under the facts input. For `cost`, `ce` and
`mass` (re-evaluated with the new row) act is not better than none on that row. If `costnf` shows no gap, a 0.6B
adapter does not pick up the cone lemma from the text of the trace in 200 steps.

## 2026-11-17 03:44:19 — P4 completed; paired statistics for seed 0; prediction P9 (before the run): the larger model

**P4, frozen model** (`runs8/conehunt/base`): 23,760 samples, 19,640 parsed, 4,080 imply their law, 3,871 already
labelled, 149 in a certified cone, 60 judged: 0 certified, 46 collapsed, 12 undecided. (c) holds: the frozen model
settles none. All three proposers settle none of the 1,485 laws.

**Seed 0, paired** (`python -m p8.conelora9 compare`; 96 held-out states with a trace, bootstrap over the 32 laws,
4,000 resamples; metric: expected checker calls of cone search, act with the cone filter).
| pair | difference in calls | relative | 95 % interval |
|---|---|---|---|
| cost - ce | -0.558 | -28.9 % | [-0.957, -0.264] |
| cost - mass | -0.207 | -13.1 % | [-0.434, -0.030] |
| mass - ce | -0.352 | -18.2 % | [-0.619, -0.115] |
One seed; the intervals cover the choice of laws, not the training seed. (A first version of the script merged
states with equal trace length and compared 62 states; corrected before this table.)

**Prediction P9** (Qwen3-1.7B, seed 0, the same states, steps and losses as P3; `p8/cone_queue2.ps1`, tag `L`).
Stepwise scale-up, small model to larger model. From E5 the ordering is a property of the loss, not of the model:
predicted cost < mass < ce in expected checker calls again, cost at least 5 % below mass. Guess for the level: the
larger model generalises better to held-out laws, so every adapter needs fewer calls than its 0.6B counterpart
(ce below 1.93, mass below 1.58, cost below 1.38), and the gap cost against mass shrinks in absolute terms because
effort is bounded below by 1. Seeds 1 and 2 of the 0.6B model for mass and point run before it.

## 2026-11-17 04:04:37 — DEVIATION logged; C14.1 not supported on these channels; course corrections of the user (04:00)

**Course corrections received at about 04:00** (four points, effective at once): (1) log the law generator as a
deviation, report C14.1 as not supported, keep an obstruction-conditioned arm against a facts-only arm in every
generator run; (2) David's trusted base (I2): Vampire and the ALPS judge are solver-accepted, not kernel-accepted;
start Lean replay for every candidate that settles an open entry; flag solver-only training rows and report results
without them; (3) one budget (I6): training, GPU time and checker calls in one cost ledger, arms compared at
matched total cost, headline = open entries settled per unit of total cost; (4) aim at the LoRA's own Level-3 hits:
show in short runs, on dev laws from the population of the open list, on at least 3 seeds, that the LoRA beats
random edits on settlement yield; then depth 4 and beyond; every hit through the Trace-Tree and public-record
checks. No run of an hour or more before that test passes. The queued scale-up to Qwen3-1.7B and the remaining
seed cycles were stopped at 04:03:48 (the running short jobs were left to finish).

**DEVIATION from David's design (spec 4.2, D6.3 to D6.13).** The law generator of `p8/lawgen9.py` (started 03:39) is
NOT the obstruction-to-repair mechanism: it writes laws from a fixed prompt, with no failed sequent and no
obstruction in its input. Evidence that led to it, all measured before it was started:
- the learned C14.1 gain was zero: behind the same cone filter the adapters need the same expected checker calls
  with the actual trace as with the same facts without the failure record (ce 1.934 against 1.931; mass 1.583
  against 1.615; cost 1.376 against 1.376; l3 1.587 against 1.612; all within noise), and with no filter the cost
  adapter is worse with the trace (1.813 against 1.681);
- the repair loop certified 0: on the 1,485 dev laws without a certified generalisation, three proposers (cost
  adapter, plain adapter, frozen model; 23,760 samples each) settled no law; 98 to 99 % of the adapters' valid
  proposals were decided by stored verdicts or certified cones;
- the cones certify why: 466 of those laws have no nontrivial generalisation at all (closure), and the reachable
  menu above the others is almost entirely dead.
**C14.1 is NOT SUPPORTED on these channels.** On the clause-repair channel the comparison is not informative (the
repair copies the failing branch). On the generalisation lattice the system-level gap (act against facts: 0.13 to
0.26 expected calls) is the checker's cone filter, which any sound system holding the record gets; the adapters
add nothing by reading the trace. This is evidence against the learned part of C14.1 here, on one model size and
one seed.
The deviation is entered before further generator runs. From now on every generator run has an
obstruction-conditioned arm (input: the law and its failed saturation trace) and a facts-only arm (the same
equations without the failure record) at the same budget, and the gap is reported each cycle.

**Labels (I2).** Every "certified" or "judge-accepted" result of tonight rests on Vampire (saturation with a
complete strategy, or a refutation proof). From here on these are written SOLVER-ACCEPTED. Kernel-accepted so far:
only the Lean files `proofs/phase8/ConeLemmas.lean` (now also `nontrivial_of_entails`, `collapses_of_entails`,
`entails_trans`; sha256 9B645F92651FD82AAFCD70BD6113430770731CA2A09E0086110AD12B4E0ED03A) and
`proofs/phase8/ConeEffortBounds.lean` (sha256 4C6267ACF8D3B3F1046B6F139CD54F5C68A7E6F276E1D3895044E480789DC7BA).
All training rows of the adapters so far are solver-accepted only (targets: saturating nodes; failures: Vampire
refutations).

**Results that arrived before the corrections** (all solver-accepted).
- P5, L3 loss, seed 0 (`runs8/cone/eval_l3_s0.json`): expected yield of the first accepted artifact 21.53 dev laws
  against 13.82 for the cost adapter (+55.8 %, bootstrap interval over laws [+3.90, +11.82]) and 13.52 for mass;
  expected checker calls 1.587 against 1.376 (factor 1.153, the predicted limit was 1.15); laws settled per checker
  call 19.78 against 13.41 (+47 %, predicted at least +15 %). The yield prediction holds, the call overhead is at
  the limit.
- P7 so far (`python -m p8.lawgen9 table`; unconditional generation, 4,000 samples).
  | arm | distinct | training artifacts | held-out artifacts | judged | accepted new | dev laws newly settled | pool A | open entries matched | outside the earlier 50 | total cost | dev laws per 1,000 s |
  |---|---|---|---|---|---|---|---|---|---|---|---|
  | random edits `mutate_s0` | 3,205 | 714 | 15 | 2,256 | 1,131 | 5 | 0 | 0 | 0 | 1,065 s (checker) | 4.69 |
  | LoRA `yield_s0` | 2,126 | 586 | 18 | 1,389 | 746 | 2 | 1 | 7 | 0 | 795 s (184 train, 87 generation, 524 checker) | 2.52 |
  (a) the acceptance rate of new laws is 50 % for random edits and 54 % for the generator: the control is NOT at
  most half the generator's rate; that part of P7 is refuted. (b) held-out artifacts written exactly: 18 against 15.
  (c) on dev settlement yield per unit cost the LoRA does NOT beat random edits on this seed (2.52 against 4.69);
  on pool A it is 1 against 0. (d) the generator's new laws match 7 open entries, all among the 50 that the
  grammar's artifacts already matched: LoRA-only open settlements 0. The dev settlements of the control come from
  very small laws (x = (y*x)*y, x = x*y, x = (x*y)*z) that entail larger laws by rewriting.

## 2026-11-17 04:12:11 — Lean replay part (A); trusted-base status; prediction P10 (before the run): conditional proposer, obstruction against facts, one cost ledger

**Lean replay of the 50 ledger candidates, part (A)** (`python -m p8.leanreplay9 entail`, 04:06): 
`proofs/phase8/LedgerEntail.lean`, core Lean 4.35.0, exit code 0, no errors, axioms propext only, sha256
a1f2482912c8baff47c7ff97d7136a72c736f66d93f35f93b2d7afb4fa436b33: 50 theorems `Nontrivial G -> Nontrivial B`, one per
candidate (B the open entry as a term, G its artifact; B = G sigma by `rfl`), 14 artifacts. KERNEL-accepted: the
entailment. Still SOLVER-accepted only: that each of the 14 artifacts has a model with two elements (Vampire
saturation; the saturated sets hold 1 to 6 unit equations, `runs8/cone/ledger_active.jsonl`).
Exact finite-model search for the 14 artifacts (`python -m p8.trust9 fin --which ledger --sls 4`: exhaustive sizes
2 and 3, affine families, local search to size 8): no finite model for any of them. So part (B) needs term models
in Lean; none is written yet. Status of all 50 candidates: entailment kernel-accepted, model solver-accepted.

**Training rows.** Every training target so far (2,505 accepted lattice nodes) and every training failure is
solver-accepted only. The search for exact finite models of all targets (`runs8/trust/fin.jsonl`) is running; the
comparison "results without solver-only rows" follows when it is done.

**Conditional proposer (`p8/cgen9.py`).** Input: a dev law whose saturation does not end, with (act) its failed
saturation trace, (facts) the same derived equations without the failure record, or (none) nothing. Output: a law
that entails it (checked exactly: instantiation or rewriting) and that the judge accepts (solver-accepted). One
adapter for the three inputs. Held-out split by law: 612 laws, 27 of them settled at no cost by the 1,433 training
artifacts through the ledger; tasks: the other 585 (446 from pool A). Cost ledger in seconds: GPU training + GPU
generation + checker time + ledger matching. Controls on the same tasks: random edits (random multi-step
generalisations of the task law and random edits of training artifacts), the frozen model, and enumeration (the
stored lattice with cones: 2, 2 and 3 tasks settled within depth 1, 2 and 3 for 991, 1,143 and 1,152 checker
seconds, 2.0 to 2.6 tasks per 1,000 s; only 3 of the 585 tasks have an accepted generalisation within depth 3).

**Prediction P10** (Qwen3-0.6B, 200 steps, 8 samples per task, seed 0; guesses, since no derivation gives the mass
of accepted artifacts outside the lattice).
- Yield: the act arm of the yield-weighted adapter settles between 1 and 8 of the 585 tasks; random edits between
  0 and 3; the frozen model 0. Per 1,000 s of total cost the LoRA arm is above random edits and above enumeration
  (2.6). If the LoRA arm settles 0 the yield test fails on this seed.
- Obstruction against facts-only: the difference in settled tasks between act and facts is within plus or minus 1
  (no learned gap, as on the lattice menus).
- Open entries (automatic ledger): the LoRA arms re-find at least 3 of the earlier 50; entries outside the 50: 0.

## 2026-11-17 04:18:14 — Lean replay, part (B): 23 open entries kernel-accepted; trusted-base flags of the training targets

**Term models in Lean** (core Lean 4.35.0, compiled here, no sorry, axioms propext and Quot.sound).
- `proofs/phase8/TermModelE7.lean` (sha256 64406414E1EBC06B349D7CDBC6E6271534348D20A89BC267990A9CEEC0C2E7AE):
  artifact `x = (((((y*y)*z)*x)*y)*y)*y`; model: all binary trees, product free except the one rule of the law;
  `MDLab.TermModel.E7.austin`.
- `proofs/phase8/TermModelE0.lean`: artifact `x = (y*(x*x))*((y*z)*y)`; Vampire's saturated set has two unit
  equations, read as the rules R1 `(Y*(X*X))*((Y*Z)*Y) -> X` and R2 `((Y*(Z*Z))*(X*X))*(Z*(Y*(Z*Z))) -> X`; model: all
  binary trees, product = R1, else R2, else the node; the law is proved by three cases on y*z;
  `MDLab.TermModel.E0.austin`.
- `proofs/phase8/LedgerSettled.lean` (generated by `python -m p8.leanreplay9 settle`, 04:17; sha256
  9919d1313d80c56ff24f045d2ecfcc3534622fdcf99a18409382ae1ca46622b7; exit code 0, 23 axiom reports, 0 errors): for 23
  open entries a proof of the entry's own Austin statement, `exists M f, (exists a b, a != b) and forall ..., x = T[f]`,
  by instantiating the model's law: under the first artifact H0729, H1749, H2857, H3218, H3585, H3603, H3663, H3780
  (hard tier) and O0965 to O0974, O0976, O0978, O0979, O0980; under the second O0017.
STATUS of these 23: KERNEL-accepted (Lean) that the entry has a model with two distinct elements. For the 8
hard-tier entries this is "Austin" together with ALPS's own result that they have no nontrivial finite model, which
I have not re-proved. Proposer of the artifacts: the fixed generalisation grammar on non-target laws; match: the
automatic ledger; the term models are a replay of the solver's saturated sets. No LoRA. Novelty: open on the frozen
ALPS record; Trace-Tree check does not discriminate; public-record check not done. The statement is not yet run
through ALPS's own Lean judge (`external/ALPS/judge/answer_spec.py`), whose format forbids macros (the model files use
one small macro). The other 27 candidates (12 artifacts with 2 to 6 saturated equations): entailment
kernel-accepted, model solver-accepted.

**Trusted-base flags of the training targets** (`python -m p8.trust9 fin --which all --sls 0.6`, 04:07:56 to about
04:12; `runs8/trust/fin.jsonl`): exact finite-model search on 3,975 laws, 3,115 with an exactly checked model. Of
the 2,505 accepted lattice nodes (all training and held-out targets of the menu experiments) 2,368 (94.5 %) have an
exact finite model (finite model checker, two table checkers) and 137 are solver-only; 74 of the 109 laws have at
least one trusted target. Every failure label (collapse) is still solver-only. None of the 14 ledger artifacts has
a finite model within the search, as expected for artifacts of laws without finite models.

## 2026-11-17 04:30:50 — Lean: 33 open entries kernel-accepted; P8 and P10 outcomes; prediction P11 (before the run): family test

**Lean replay, state at 04:26.** Four term models compile (core Lean 4.35.0, no sorry, axioms propext and Quot.sound):
`TermModelE0.lean` (sha256 62FD6E3D15D9B8B83E4935FFF92C70099E8537AC8F283198ED42ED171736D9AF), `TermModelE7.lean`,
`TermModelE1.lean` (artifact `x = ((((y*y)*y)*y)*x)*(y*z)`; rules R1 `(q(Y)*X)*(Y*Z) -> X`, R2 `(q(q(Y)*Z)*X)*Z -> X`
with q(t) = ((t*t)*t)*t), `TermModelE2.lean` (law `x = (y*z)*(x*(z*(z*z)))`, of which the artifact
`x = ((y*z)*w)*(x*(w*(w*w)))` is an instance; rules S1 `(Y*Z)*(X*cube(Z)) -> X`, S3 `Y*(X*cube(Y*cube(Z))) -> X`).
In each, the rules are the unit equations of Vampire's saturated set, and the law is proved by three cases on the one
inner product that can trigger a rule. `python -m p8.leanreplay9 settle` (04:26): `proofs/phase8/LedgerSettled.lean`,
sha256 e49c821677529bafc8fe8523660e6c9ef7b8c59d89fe45fed7d6b2f547ff9806, exit code 0, 33 axiom reports, 0 errors:
KERNEL-accepted Austin statements for 33 open entries: hard tier H0203, H0622, H0729, H1117, H1373, H1749, H2674,
H2857, H3218, H3500, H3585, H3603, H3663, H3780 (14); ALPS-OPEN O0017, O0122, O0123, O0492, O0858, O0965 to O0974,
O0976, O0978, O0979, O0980 (19). The other 17 candidates (10 artifacts): entailment kernel-accepted, model
solver-accepted. Credit and novelty as written at 04:18: fixed grammar plus ledger, no LoRA; Trace-Tree check not
discriminating; public record not checked.

**P8 outcome** (`runs8/cone/eval_costnf_s0.json`, 04:27; the cone cost trained with the cones of the trace NOT free):
on the new row "cone search, record of the trace given to no arm" act 1.473, facts 1.464, unrel 1.490, none 1.455
expected calls; share of menu mass inside the cones of the trace 0.021 under every input. REFUTED: the adapter does
not read the trace; it keeps its mass off collapsed nodes in general (2 % under all four inputs). The learned part
of C14.1 stays at zero also under a loss that pays only for using the trace.

**P10 outcome, seed 0** (`python -m p8.cgen9 table`; 585 held-out tasks, 8 samples per task; all solver-accepted).
| arm | candidates entailing their task | judged | accepted new | settled | pool A | open entries | train s | generation s | checker s | total s | settled per 1,000 s |
|---|---|---|---|---|---|---|---|---|---|---|---|
| random edits | 1,607 | 1,024 | 0 | 0 | 0 | 0 | 0 | 3 | 66 | 69 | 0.00 |
| LoRA, act | 1,424 | 1,009 | 2 | 1 | 0 | 0 | 236 | 169 | 16 | 421 | 2.38 |
| LoRA, facts | 1,300 | 933 | 2 | 1 | 0 | 0 | 236 | 123 | 28 | 387 | 2.58 |
| enumeration depth 1 / 2 / 3 | | | | 2 / 2 / 3 | 2 / 2 / 2 | | | | 991 / 1,143 / 1,152 | same | 2.02 / 1.75 / 2.60 |
The act arm settles 1 task (predicted 1 to 8), random edits 0 (predicted 0 to 3); per 1,000 s the LoRA arm is above
random edits but NOT above enumeration (2.38 against 2.60): that part of P10 fails. Obstruction against facts-only:
1 task against 1 task, gap 0 (predicted within plus or minus 1). Open entries: none (predicted at least 3 re-found:
fails). The `none` arm crashed on a file I was editing while the cycle ran (my error; it is rerun). The first
launch of this cycle overflowed GPU memory next to a training job and was stopped at 04:21:36; the numbers above
are from the relaunch with 12 prompts per generation call.
Reading: counts of 0 to 3 cannot separate arms. Only 3 of the 585 tasks have an accepted generalisation within
depth 3, and no open pool law is known to be settled only by another law's artifact: the settle-able dev universe
is the 109 laws with an accepted node in their own lattice (16 from pool A), 15 artifact families.

**Prediction P11: the family test** (`p8/fam_cycle.ps1`; `python -m p8.cgen9 buildfam`, `python -m p8.lawgen9 buildfam`).
Whole families held out in 3 folds (held-out laws 14, 23, 72; pool A 8, 2, 6; training artifacts 1,695, 1,761, 136):
no held-out law is entailed by a training artifact, so every settlement needs an artifact of an unseen family.
- Unconditional generators, 3,000 samples: per 1,000 s of total cost the yield-weighted LoRA settles more held-out
  laws than random edits of training artifacts (1 edit, and up to 3 edits) in at least 2 of the 3 folds. In fold 2
  (136 training artifacts) I expect the LoRA near 0. This is a guess; I put it at about even odds.
- Conditional proposer on the held-out laws (16 samples per law): it settles at least half of the held-out laws in
  folds 0 and 1; random multi-step generalisations at 64 proposals per law do so too (a uniformly drawn lattice node
  is accepted with rate 0.24), and, paying no training, they win on settled laws per unit of total cost. If so, the
  break-even of T9.3 decides: with a checker call near 0.1 s the adapter's training (about 240 s) is repaid only
  beyond roughly a thousand settle-able tasks.
- Obstruction against facts-only at the same budget: within plus or minus 2 laws in every fold.
- Open entries: the generators re-find some of the 50; outside the 50: none.

## 2026-11-17 04:37:12 — Lean: all 19 hard-tier candidates kernel-accepted (39 entries); public-record check; more arms of seed 0

**Lean replay, state at 04:35.** Two more term models compile (core Lean 4.35.0, exit code 0, no sorry, axioms propext
and Quot.sound): `TermModelE6.lean` (artifact `x = (((y*y)*z)*(y*(x*x)))*y`, two rules; sha256
8E0BCD8D40FB76906E1FF92F335998CF1C7D46D6C103AD69C398BF9D7D456817) and `TermModelE3.lean` (artifact
`x = (y*(x*x))*(((y*z)*(y*w))*y)`, four rules of the common shape `(A*(X*X))*(B*A) -> X`; sha256
2F5157BD8854649F0FBE2640F63D4F46E3BCB3A410A9474E519F600E18F8540B). `TermModelE1.lean` sha256
F3FE40DA3AAEAB320CE2EE320EDBF1FCA88CE2D685AA84C979F29D241B32772D, `TermModelE2.lean` sha256
17767E845D4F5F34078821FEA40199F585127798B31E2A20BD91CA692F6A9A19.
`python -m p8.leanreplay9 settle` (04:35): `proofs/phase8/LedgerSettled.lean`, sha256
6bb56c3d8a41c43730b73f3ec7fbd73d693fa0b8dbb6ff70e76d37e58f336d66, exit code 0, 39 axiom reports, 0 errors.
KERNEL-accepted Austin statements for 39 open entries:
- hard tier, all 19 candidates: H0203, H0622, H0729, H1117, H1322, H1373, H1749, H2115, H2367, H2674, H2857, H3052,
  H3084, H3218, H3500, H3585, H3603, H3663, H3780;
- ALPS-OPEN, 20 of 31: O0017, O0122, O0123, O0492, O0858, O0964, O0965 to O0974, O0976, O0978, O0979, O0980.
Still solver-accepted on the model side: 11 ALPS-OPEN candidates under 8 artifacts. Method of every model: the
unit equations of Vampire's saturated set of the artifact, read as rules on the set of all binary trees; the law is
proved by cases on the inner products that can trigger a rule. For a hard-tier entry "Austin" still needs ALPS's own
certificate that the entry has no nontrivial finite model (not re-proved here).
Credit: fixed generalisation grammar on non-target laws plus the automatic ledger; the Lean files replay the
solver's saturated sets. No LoRA.

**Public-record check for these candidates** (web search, 04:36). Found: the ALPS paper, arXiv 2608.15979 ("ALPS:
Measuring Valid Creativity in Large Language Models with Mathematical Construction"): admissible laws have a
machine-checked proof of no nontrivial finite model; 3,080 proven trivial, 195 Austin classes, 4,141 unresolved; a
portfolio of eight provers resolves 2.2 % of the unresolved pool; on the construction side no tested model
succeeds; the known infinite models come from saturations and "formalizing these in Lean awaits a proof of ground
confluence". And the Trace-Tree paper, arXiv 2609.05690 ("Trace-Tree Magmas: Proof-Producing Infinite Countermodels
and 28 New Order-Five Austin Classifications"), which concerns order-five laws; I did not open it (quarantine rule).
Nothing found that lists these entries as settled. This is a search of abstracts and summaries, not of the papers'
tables or repositories: novelty is NOT established. `tools.tt_check` remains non-discriminating on ALPS entries.

**Seed 0, first split, more arms** (`python -m p8.cgen9 table`): plain-LoRA adapter `uni`, act arm: 1 task settled,
435 s (2.30 per 1,000 s), the same single task as the yield adapter. Re-evaluation of `cost_s0` with the new rows:
cone search with the record given to no arm: act 1.503, facts 1.506, none 1.487; mass inside the cones of the
trace 2.4 % under act and facts alike.

## 2026-11-17 04:39:48 — Finding: the generators write finite-model laws; prediction P12 (before the run): Austin-type generator

**Finding (04:38, `p8/finnew9.py`, `p8/trust9.py`).** Exact finite-model search on the 2,378 distinct new laws that
the first generator runs wrote and the judge accepted (`mutate_s0`, `yield_s0`, `uni_s0`): 2,369 have a finite
model, 9 have none. Of the 1,796 accepted artifacts of the dev lattices 41 have none; 36 artifacts entail a dev law
without a finite model (32 of them a pool-A law); 66 dev laws without a finite model (34 in pool A) are entailed by
some artifact. A hard-tier entry has no nontrivial finite model, so only an artifact without finite models can
settle it: the yield weights of P7 pointed the generator at the wrong population (all dev laws, mostly laws with
finite models). Corrected population for Y4: dev laws without a finite model.

**Engineering (`p8/ausgen9.py`).** Generator trained only on Austin-type artifacts (accepted by the judge, no exact
finite model): round 0 has 50 of them (41 from the lattices, 9 written by earlier generators), multiplicity
1 + min(8, dev laws without a finite model entailed), 218 rows. A sample counts when the judge accepts it and the
exact search finds no finite model; such artifacts are consolidated into the next round's training set (I7; all
SOLVER-accepted) and matched against dev laws without finite models and, automatically, the open sets. Control per
round: 4,000 random edits (one or two) of the same training set. Cost ledger: training + generation + saturation
calls + finite-model search + ledger matching.
This is still the deviation logged at 04:04 (no obstruction in the generator's input). The obstruction-conditioned
arm against the facts-only arm at the same budget runs in the family test (P11) and is added for this population.

**Prediction P12** (Qwen3-0.6B, 120 steps, 4,000 samples at temperature 1, seed 0, rounds 0 to 2; guesses).
- Round 0: between 5 and 80 accepted new Austin-type artifacts from the generator. Random edits give fewer per
  1,000 s of total cost on at least 2 of 3 seeds (odds I would put at 55 %: an edit of an Austin-type law usually
  collapses it or gives it a finite model, but the control pays no training).
- Consolidation: the number of new Austin-type artifacts per round does not fall from round 0 to round 2.
- Open entries (automatic): the new artifacts re-match at least 5 of the earlier 50; entries outside the 50: 0 to
  2. Any such entry is a candidate only: judge queries (A) and (B), Lean replay, Trace-Tree and public-record
  checks come before it is reported as more than "matched".

## 2026-11-17 05:05:14 — New focus (user, 04:41): the LoRA proposes the rewrite system; exact data; prediction P13 (before the run)

**Directive (user, about 04:41, quoted in part).** "New focus: a LoRA win on term-model construction, the step you're
currently doing by hand." Data from every certified saturation; "only kernel-checked or exact-checked rows train
(I7)"; "Hold out whole artifact families"; acceptance "the proposed rules prove the law, the rules plus two distinct
elements saturate"; controls at matched total cost: frozen base model, random rule sets of the same size
distribution, direct Vampire and Twee, the one-step grammar plus ledger; "The win condition is that the LoRA settles
more held-out laws per unit cost than every control, across 3 seeds. Only then go to the open laws." Three numbers per
update: LoRA vs best control per unit cost; the gap with and without the obstruction; LoRA-only open settlements that
survive the novelty checks.

**Exact checker (`p8/kb9.py`, selftest passed 04:44 and 05:00).** Knuth-Bendix completion with the unit-weight order.
A rule set that it returns is terminating (every rule lowers the size and no variable gains occurrences) and all its
critical pairs have equal normal forms, so it is confluent, and the normal forms over two constants are a model with
two elements. No prover is involved: a row checked this way is EXACT-CHECKED. It reproduces Vampire's saturated sets
for the six artifacts that have Lean term models (1, 2, 2, 2, 2 and 4 rules).

**Data (`p8/tm9.py`, CPU, 04:46 to 05:04).**
- 4,451 solver-accepted laws on record (lattice nodes, laws that saturate alone, accepted laws of the random-edit
  and generator runs). Exact completion ends for 473 (10.6 %): rules per system 1: 52, 2: 112, 3: 104, 4: 80, 5: 56,
  6: 33, 7: 25, 8: 11. Not certified: 3,896 "unorientable equation" (the unit-weight order cannot orient a derived
  equation; these laws stay solver-accepted and are NOT used), 75 rule limit, 5 size limit, 2 step limit.
- Families (comparable by instantiation, the mirror image included): 131; largest 100, 85, 47, 27, 21, 14. Three
  folds by family: 151 / 94 / 228 systems. Fold 0 holds out the family of `x = (y*(x*x))*((y*z)*y)` (100 systems).
- Tasks: instances L of a system law (1 to 5 substitution steps, at most 16 leaves) whose OWN completion does not
  end; the target is the smallest system of the family of which L is an instance; each row re-checked exactly (the
  target's completion ends and L has equal normal forms in it): 4,726 tasks from 7,095 draws. The obstruction shown to
  the adapter is exact too: the two shortest critical pairs of L's failed completion whose normal forms differ.
- Ledger (free step of every arm, D6.13): a test law that follows by rewriting from a system of another fold, or
  from one of the 82 systems with at most 4 leaves (all enumerated), is settled for nothing. It settles 539 of 1,460
  test laws of fold 0, 544 of 785 (fold 1), 2,077 of 2,481 (fold 2). The test set is what is left: 921 / 241 / 404
  laws (40 / 45 / 35 distinct targets). Training rows of fold 0: 1,530 (at most 40 per target, 108 targets, plus one
  row "law -> its own system" for every training system).
- Stopped by me at this time: `p8/fam_cycle.ps1` after its fold 0 (folds 1 and 2 not run), to keep the GPU and the
  prover clocks clean for this test. The Austin-type generator rounds (P12) finished at 05:03.

**Test design.** Qwen3-0.6B, LoRA rank 32, 250 steps, batch 16, seed 0; fold 0; 300 test laws (at most 12 per
target); 8 proposals per law at temperature 1. Acceptance: exact first; every exact acceptance is confirmed by the
judge (queries A and B, 5 s); the judge (query B on the proposal plus the law, 1 s) also sees the proposals without an
exact certificate. Checks of a law stop at its first acceptance. One ledger in seconds: training + generation +
obstruction + exact checks + judge. Two readings of every run: acceptance as the user stated it (exact or judge), and
exact-only acceptance (cheaper, fewer acceptances). Arms: act (own obstruction), facts (the law only; separate
adapter, same rows, steps and seed), unrel (act adapter, another law's obstruction), frozen (base model, three worked
examples), randsys, randgen (8 random generalisation walks of 1 to 4 steps), grammar (one step, first accepted),
enum (grammar iterated to depth 2, exact-only), Vampire and Twee on the law alone at 10 s.
Deep residual: the test laws that the one-step grammar does not settle (the filter that defines the open targets).

**Prediction P13** (guesses; written before any training of this task).
- (a) act settles 15 % to 45 % of the 300 laws (45 to 135) and at least 10 of the about 40 targets.
- (b) Obstruction gap, act minus facts: inside ±4 points (±12 laws). I expect no gap, as in every test so far: the
  target is a function of the law alone and the critical pairs are consequences of the law. unrel equals act within
  ±4 points.
- (c) frozen: at most 3 % (9 laws). randsys: 0 to 2 laws. randgen: 5 % to 20 %.
- (d) grammar (one step): 25 % to 50 % of the laws, mostly those built with 1 or 2 steps.
- (e) Win condition on the whole test set. Exact-only reading: NOT met; the grammar settles more per second than the
  adapter by a factor above 3 (it pays no training and an exact check costs milliseconds). Reading with the judge:
  met with odds 55 % (the grammar pays up to 40 saturation calls for every law it fails on).
- (f) Deep residual: act settles at least 8 % of it; per second it beats enumeration to depth 2 with odds 50 %.
- (g) Vampire and Twee at 10 s settle under 40 % of the laws at more than 5 s per law, so fewer per second than the
  adapter.

## 2026-11-17 05:17:00 — P12 outcome (Austin-type generator, seed 0); wider automatic ledger: 54 open entries, 0 LoRA-only

**P12 outcome (`python -m p8.ausgen9 table`, all rows; SOLVER-accepted; one seed).**

| run | round | arm | distinct | new | judged | accepted | Austin-type | open matched | outside the 50 | total s | Austin-type / 1000 s | open / 1000 s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| r0_mut_s0 | 0 | random edits | 2,274 | 1,944 | 1,918 | 353 | 127 | 28 | 1 | 825 | 153.9 | 33.9 |
| r0_s0 | 0 | adapter | 83 | 34 | 34 | 14 | 12 | 1 | 0 | 176 | 68.1 | 5.7 |
| r1_mut_s0 | 1 | random edits | 2,847 | 2,515 | 2,489 | 397 | 207 | 20 | 2 | 1,132 | 182.9 | 17.7 |
| r1_s0 | 1 | adapter | 780 | 617 | 591 | 259 | 208 | 21 | 5 | 558 | 372.8 | 37.6 |
| r2_mut_s0 | 2 | random edits | 3,173 | 2,749 | 2,727 | 469 | 282 | 17 | 0 | 1,315 | 214.5 | 12.9 |
| r2_s0 | 2 | adapter | 1,384 | 1,035 | 1,008 | 466 | 399 | 22 | 2 | 1,019 | 391.7 | 21.6 |

Against P12: round 0 gave 12 new Austin-type artifacts (inside 5 to 80) but fewer per second than random edits
(68 against 154): the round-0 part of the prediction is WRONG for seed 0. After consolidation the adapter gives about
twice the Austin-type artifacts per second of total cost (373 against 183, 392 against 215) and the count per round
rose (12, 208, 399): that part held. Distinct open entries matched over the three rounds: adapter 31 in 1,753 s
(17.7 per 1,000 s), random edits 33 in 3,272 s (10.1 per 1,000 s). One seed; seeds 1 and 2 not run.

**Wider automatic ledger (`p8/openled9.py`, A6).** The instance check of the generator runs showed 5 open entries
outside the earlier 50, three of them matched only by adapter-written laws. Before reporting that I replaced the
check by the stronger exact one: complete every law on record (8,413 laws: lattice nodes, enumeration to 4 leaves,
random-edit runs, adapter runs) with `p8.kb9`; 1,643 completions end; an open entry is settled by a system when its
right side has the normal form x under ALL rules of the completed system (or its mirror image has). 1,643 systems
against 4,671 open entries, 121 s.
- Open entries with an exact system: 54 (hard tier 23, ALPS-open 31): 49 of the earlier 50, and 5 new ones.
- The 5 new ones: H0736 `x = ((y*z)*(y*y))*(x*(y*(y*y)))`, H1165 `x = (((y*y)*y)*x)*((y*y)*((z*y)*y))`,
  H1530 `x = (((y*y)*y)*x)*((y*y)*(z*y))`, H1606 `x = (((y*y)*y)*x)*((y*y)*((z*w)*y))`,
  O0457 `x = (((y*y)*y)*x)*((y*y)*(z*(x*y)))`. Every one of them is settled both by adapter-written systems
  (`x = ((y*z)*(w*w))*(x*(w*(w*w)))` of round 1, `x = (((y*y)*y)*x)*((y*y)*((z*w)*u))` of round 2) and by systems of
  the random-edit control (`x = (((y*y)*y)*x)*((z*z)*((w*u)*u))`, round 0). **LoRA-only: 0.** The apparent three
  LoRA-only entries were an artefact of the weaker instance check. All five are instances, or mirror images of
  instances, of the rule `x = (((y*y)*y)*x)*((y*y)*z)` that the completion derives.
- Status of the five: EXACT-CHECKED (completion, no prover) and SOLVER-accepted (judge queries A and B at 10 s:
  5 of 5, `runs8/tm/open_ledger_confirmed.json`). NOT kernel-checked yet (no Lean term model for this system).
  `tools/tt_check.py --ids`: "settled" for the four hard-tier entries (the tool answers "settled" for every hard-tier
  entry, so it does not discriminate); it does not take ALPS-open ids. Novelty: NOT established, not claimed.
- Trust base of the earlier 50: 49 now have an exact-checked system (39 of them also kernel-checked in Lean); one
  entry remains solver-accepted only.

**P13 first row (seed 0, fold 0, before the controls).** act: 114 of 182 test laws settled (the cap of 12 laws per
target leaves 182, not 300), 34 of 40 targets; by build steps 1..5: 50/70, 31/58, 28/36, 4/16, 1/2; cost 648 s
(training 289, generation 118, obstruction 43, exact checks 77, judge 120): 176 per 1,000 s; exact-only reading
112 in 532 s. Prediction (a) said 15 % to 45 %: the outcome 63 % is above the range (WRONG, too low a guess).

## 2026-11-17 05:42:47 — P13 outcome (seed 0 complete, seed 1 partly): win condition NOT met; kernel proofs for 45 open entries

**Table (`python -m p8.tm9 table`, every row on record; fold 0, 182 test laws of 40 held-out targets; times in
seconds; "per 1,000 s" = laws settled per 1,000 s of total cost, training included).** Acceptance as stated by the
user (exact or judge); last three columns: exact-only reading. Runs shared the CPU with other jobs of mine, so the
check times of different rows are not on equal clocks (the same control costs 182 s to 370 s over three seeds).

| run | settled | targets | by build steps 1..5 | train | gen | obst | exact | judge | total | per 1,000 s | exact-only: settled | s | per 1,000 s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| act s0 (own obstruction) | 114 | 34/40 | 50/70 31/58 28/36 4/16 1/2 | 289 | 118 | 43 | 77 | 120 | 648 | 176.1 | 112 | 532 | 210.6 |
| act s1 | 107 | 34/40 | 46/70 35/58 20/36 5/16 1/2 | 321 | 134 | 43 | 86 | 144 | 728 | 147.0 | 105 | 588 | 178.7 |
| facts s0 (law only) | 111 | 34/40 | 51/70 33/58 19/36 8/16 0/2 | 253 | 139 | 0 | 96 | 154 | 642 | 172.9 | 110 | 494 | 222.5 |
| unrel s0 (another law's obstruction) | 88 | 29/40 | 39/70 29/58 15/36 4/16 1/2 | 289 | 97 | 43 | 70 | 116 | 616 | 142.9 | 85 | 503 | 169.1 |
| frozen s0 (3 worked examples) | 3 | 2/40 | 1/70 1/58 1/36 0/16 0/2 | 0 | 298 | 43 | 58 | 102 | 502 | 6.0 | 2 | 399 | 5.0 |
| grammar (one step) | 173 | 40/40 | 68/70 55/58 34/36 14/16 2/2 | 0 | 0 | 0 | 262 | 91 | 353 | 489.7 | 169 | 268 | 630.6 |
| randgen s0 (8 random walks) | 56 | 25/40 | 23/70 19/58 9/36 4/16 1/2 | 0 | 1 | 0 | 182 | 226 | 408 | 137.2 | 54 | 192 | 281.2 |
| randgen s1 | 57 | 24/40 | 21/70 17/58 13/36 4/16 2/2 | 0 | 2 | 0 | 370 | 296 | 667 | 85.4 | 54 | 379 | 142.5 |
| randgen s2 | 65 | 25/40 | 23/70 21/58 14/36 7/16 0/2 | 0 | 2 | 0 | 288 | 242 | 531 | 122.3 | 63 | 301 | 209.6 |
| randsys s0 / s1 / s2 (random rule sets) | 1 / 1 / 2 | | | 0 | 0 | 0 | 401 / 394 / 232 | 310 / 382 / 305 | 712 / 776 / 537 | 1.4 / 1.3 / 3.7 | 0 / 0 / 1 | | |
| Vampire, law alone, 10 s | 10 | 8/40 | 1/70 6/58 1/36 2/16 0/2 | 0 | 0 | 0 | 0 | 1,742 | 1,742 | 5.7 | | | |
| Twee, law alone, 10 s | 0 | 0/40 | | 0 | 0 | 0 | 0 | 1,754 | 1,754 | 0.0 | | | |

Enumeration to depth 2 was stopped by me at 05:18 after 12 minutes without finishing (600 candidates per law, about
50 ms each); it is to be rerun on a subsample.

Deep residual = the 9 test laws the one-step grammar does not settle: act s0 4, act s1 3, facts s0 4, unrel 3,
randgen 2 / 0 / 0, frozen 0, randsys 0, Vampire 0, Twee 0. Nine laws: too few to conclude.

**Against P13.**
- (a) WRONG, too low: act settles 63 % (seed 0) and 59 % (seed 1), predicted 15 % to 45 %; targets 34 of 40 (held).
- (b) HELD: act minus facts = +3 laws (+1.6 points), inside ±4 points. But "unrel equals act within ±4 points" is
  WRONG: with another law's obstruction the act adapter loses 26 laws (-14 points). The adapter trained with the
  record reads it; the adapter trained without it does as well. So the record is used but not needed.
- (c) HELD: frozen 3 laws (1.6 %); randsys 1, 1, 2. randgen WRONG, too low: 31 %, 31 %, 36 % (predicted 5 % to 20 %).
- (d) WRONG, far too low: the one-step grammar settles 95 % (predicted 25 % to 50 %). A law built by up to five
  substitution steps is usually one grammar step from SOME system, because one step replaces every occurrence of a
  subterm at once and most intermediate generalisations already complete.
- (e) Win condition on the whole test set: NOT MET in either reading. With the judge: grammar 490 against act 176
  and 147 (the 55 % I gave to "met" was wrong). Exact-only: grammar 631 against 211 and 179, factor 3.0 and 3.5
  (predicted "above 3"). In the exact-only reading random walks (281, 143, 210) are level with the adapter too.
- (g) HELD: Vampire 5.5 % and Twee 0 % at 10 s per law: these laws are in the regime where direct provers fail.

**Reading.** On held-out families the cheap fixed grammar with the exact checker is the best arm per second and
settles almost everything; the adapter's own contribution is confined to what the grammar leaves (here 9 of 182
laws). The open list is by definition such a residue, so the next test (P14) is on a larger set of laws that the
ledger AND the one-step grammar fail on. This changes the test population after seeing seed 0; it is logged here as
a new test, not as a rescue of P13: P13's win condition stays "not met".

**Kernel proofs (05:28, 05:29).** `proofs/phase8/TermModelE14.lean`: a term model for
`x = (((y*y)*y)*x)*((y*y)*z)` (two rules; exit 0; axioms propext, Quot.sound). `python -m p8.leanreplay9 settle`
now tries every modelled law (direct and mirrored) for every confirmed ledger entry: `LedgerSettled.lean` has 45
theorems (lean exit 0; axioms propext, Quot.sound; sha256 142b8d28d9ef62f19a6515a600338ac916367bacd4502fa9d8272e549fd264e8):
the 39 of before, the five new entries H0736, H1165, H1530, H1606, O0457, and O0458 (an instance of
`x = (y*z)*(x*(z*(z*z)))` that the earlier registry missed). Open entries settled so far: 55 (23 hard tier,
32 ALPS-open). KERNEL-checked: 45 (all 23 hard-tier entries, 22 ALPS-open). EXACT-checked only: 9 (O0217, O0219,
O0916, O0952, O0999, O1561, O1563, O1570, O1616). SOLVER-accepted only: 1 (O0215).
None is LoRA-only; novelty not established for any.

**Open laws, direct exact completion (control, `python -m p8.tmopen9 prep`, 05:22).** Of the 4,617 open entries
without a system on record, the law's own completion ends for 0: 4,066 hit the rule limit (the completion keeps
adding rules), 402 the term size limit, 144 an unorientable equation, 5 the time limit.

## 2026-11-17 05:59:58 — Deep laws are rare; obstruction grammar (control); prediction P14 (before the run)

**Deep set (`python -m p8.tm9 deep --per 6 --minutes 6`, 05:48 to 05:54; a first builder was stopped by me at 05:48
after 23 minutes without output).** Draws: instances of exact systems, 3 to 7 substitution steps, at most 20 leaves.
Kept when the law's own completion, the ledger and EVERY one-step generalisation fail (exact) and a system of the
family proves the law. 10,803 draws examined in 361 s: 53 kept (0.5 %): fold 0: 26 laws (6 targets, 5 families),
fold 1: 8, fold 2: 19. **Finding: an instance of a known exact system is almost never more than one grammar step from
some exact system.** The regime "one-step grammar fails, a system exists" is thin among instances.

**Obstruction grammar (`p8/obgram9.py`; a fixed control, no learning).** For a law whose completion does not end,
take the rules that the failed completion derived (certified consequences of the law), generalise ONE of them by one
step (a subterm replaced by a fresh variable on both sides, or one variable occurrence split), and accept the
candidate g when the exact completion of {law, g} ends: then the law has a model with two elements. With the law
itself as the rule this contains the one-step grammar; with another derived rule it is "generalise the obstruction",
the repair of spec section 4.2 in rewriting terms. Check on the 26 deep laws of fold 0 (3 minute box): 19 examined,
2 settled, both from a DERIVED rule (D00030, D00047), 2,891 candidates, 1,118 CPU-seconds (1.8 per 1,000 s).
So generalising a derived rule reaches systems that no generalisation step of the law reaches, at a high price per
law. That is the place where a learned proposer could pay: it must name the derived rule's generalisation directly.
Started at 05:59: the same control on a slice of 200 open laws (9 minute box).

**Prediction P14** (the 26 deep laws of fold 0; the adapters of P13, seeds 0, 1, 2, trained before this set
existed; 8 proposals; same acceptance; guesses).
- (a) act settles 6 to 14 of the 26 per seed (the 9 deep laws inside P13 gave 4 and 3).
- (b) act minus facts: inside ±3 laws per seed, mean over three seeds inside ±2.
- (c) random walks 0 to 3; one-step grammar with the judge 0 to 3 (the filter was exact-only); enumeration to
  depth 2 (exact, 600 candidates) 6 to 16, at more than 10 s per law; Vampire and Twee 0 or 1.
- (d) Per second with the training charged in full to these 26 laws, the adapter is behind random walks whenever
  they settle 2 or more (odds 50 %). On marginal cost (training left out) the adapter is ahead of every control
  (odds 70 %). With 26 laws this test cannot settle the win condition; it measures the hit rates.

## 2026-11-17 06:17:30 — Three seeds of P13; P14 partial; open-law controls hit; lean proposer, prediction P15 (before the run)

**P13, three seeds (fold 0, 182 laws; `python -m p8.tm9 table --fold 0`).** act 114 / 107 / 113 settled (176 /
147 / 207 per 1,000 s); facts 111 / 101 / 105 (173 / 166 / 164); unrel 88 / 87 / 84; one-step grammar 173 (490).
Gap act minus facts: +3, +6, +8 laws (mean +5.7 laws, +3.1 points). Wrong obstruction: -26, -20, -29 laws.
Win condition on this set: NOT MET on any seed (grammar ahead by 2.4 to 3.3 times).

**How many guesses the adapter needs (act s0, exact acceptances by sampling order).** First guess 64 of 182 laws
(35 %), two guesses 83 (46 %), four 100 (55 %), eight 112 (62 %). In 31 of 112 acceptances only the first rule of
the proposal was used: the further rules of the target text add cost, not certified value.

**P14 so far (26 deep laws; adapters of P13).** act 10 / 8 / 8; facts 11 / 8 / 6 (gap -1, 0, +2); random walks
5 / 6 / 6. Per 1,000 s with the training charged in full to 26 laws: act 25.8 / 18.8 / 23.6, random walks 24.2 /
34.7 / 31.1: the adapter is NOT ahead (as predicted in (d)). On marginal cost (training left out) act 102 / 76 /
107 against 24 to 35. Grammar with the judge, Vampire, Twee, enumeration: still running.

**Controls on the OPEN laws (no adapter involved).**
- Obstruction grammar on a slice (131 of 200 laws examined in the 9 minute box, 4,178 CPU-seconds, 18,626
  candidates): 2 settled: H3321 `x = (y*(x*x))*((((y*z)*y)*(w*z))*y)` by the one-step generalisation
  `x = (y*(x*x))*((((y*z)*y)*w)*y)` of the law itself; H2127 `x = (y*((((x*x)*y)*(z*x))*x))*y` by a generalised
  DERIVED rule. 0.48 per 1,000 CPU-seconds.
- Law-only one-step grammar with the exact checker over all 4,617 open laws: started 06:10, 13 hits in the first
  2,784 laws (about 0.5 %). Every hit is a control hit (fixed grammar, exact completion): EXACT-CHECKED, not
  LoRA. Judge, automatic ledger over the whole list, Lean replay and record checks follow when the pass ends.

**Why a lean configuration.** One guess of the adapter costs one generation and one exact check; the grammar pays
up to 40 checks per law. With two guesses, a law-only target and exact-only acceptance the adapter's price per law
falls to a fraction of the grammar's, and the training cost is spread over the whole held-out fold instead of a
sample. This is the cost side of T12.3 (expected calls 1/q(V)) put next to the price of a call: the arm to run
first is the one with the highest ratio of hit rate to cost, not the one with the highest hit rate.

**Prediction P15** (lean rows: the target is the system's law only; 120 steps, batch 16, seeds 0, 1, 2; test: all
921 held-out laws of fold 0 that the ledger leaves, also read on the 278 laws with at most 60 per target; 2
proposals of at most 48 tokens; exact acceptance, each one confirmed by the judge; same cost ledger. Controls on the
same laws, same acceptance: one-step grammar; random walks with 2 and with 8 walks; frozen model on 150 laws;
Vampire and Twee as measured in P13).
- (a) act settles 38 % to 50 % of the 921 laws at 0.4 to 0.9 s per law with training: 450 to 1,100 per 1,000 s.
- (b) grammar: 90 % to 96 % at 1.2 to 1.9 s per law: 480 to 760 per 1,000 s.
- (c) act ahead of the grammar per second on the 921 laws on all three seeds: odds 50 %. On the 278-law subset:
  odds 35 %.
- (d) random walks, 2 walks: 10 % to 18 % of the laws, 300 to 600 per 1,000 s, below act on all seeds (odds 70 %).
- (e) act minus facts inside ±3 points.
If (c) holds on all three seeds the win condition of the directive is met in this configuration and the adapter
goes to the open laws that the law-only grammar leaves; if not, it does not.

## 2026-11-17 06:30:16 — Controls on the open laws settle 18 more entries (fixed grammar + exact completion; no adapter)

**Law-only one-step grammar with the exact checker, all 4,617 open laws without a system on record
(`python -m p8.obgram9 open --law-only`, 06:10 to 06:22; 6 workers).** 54,108 candidates, 4,482 CPU-seconds:
17 laws settled (3.8 per 1,000 CPU-seconds). With the hit of the obstruction-grammar slice (H2127, from a
generalised derived rule) that is 18 open entries and 15 distinct systems:

| entry | law | system written by the grammar |
|---|---|---|
| H3321 | `x = (y*(x*x))*((((y*z)*y)*(w*z))*y)` | `x = (y*(x*x))*((((y*z)*y)*w)*y)` |
| O0958 | `x = (y*(x*x))*((((y*z)*y)*(z*z))*y)` | the same |
| H2928 | `x = ((y*z)*(x*x))*(((y*y)*(w*x))*y)` | `x = ((y*z)*(x*x))*(((y*y)*w)*y)` |
| H1102 | `x = ((y*(x*z))*(x*x))*(((y*y)*w)*y)` | the same |
| H1822 | `x = ((y*(z*w))*(x*x))*(((y*y)*z)*y)` | the same |
| H1671 | `x = (((y*y)*(x*z))*(y*(y*(x*x))))*y` | `x = (((y*y)*z)*(y*(y*(x*x))))*y` |
| H1477 | `x = (y*(x*x))*((((y*x)*y)*(z*w))*y)` | `x = (y*(x*x))*((((y*z)*y)*(w*u))*y)` |
| O0994 | `x = (y*(z*(y*y)))*((x*x)*(x*y))` | `x = (y*(z*(y*y)))*((x*x)*(w*y))` |
| O0447 | `x = (((y*y)*x)*y)*((y*x)*z)` | `x = (((y*y)*x)*y)*((y*z)*w)` |
| O1316 | `x = y*((x*((z*x)*(x*x)))*((y*y)*y))` | `x = y*((x*(z*(x*x)))*((y*y)*y))` (one rule) |
| O0021 | `x = (((((y*y)*z)*x)*y)*y)*(x*y)` | `x = (((((y*y)*z)*x)*y)*y)*(x*w)` |
| O0673 | `x = ((y*(x*x))*((y*y)*(x*z)))*y` | `x = ((y*(x*x))*((y*y)*z))*y` |
| O0431 | `x = (((y*y)*((x*x)*z))*y)*(x*y)` | `x = (((y*y)*((x*x)*z))*y)*(x*w)` |
| O1086 | `x = (y*y)*((x*(x*x))*(((z*x)*y)*y))` | `x = (y*y)*((x*(x*x))*(z*y))` |
| O0859 | `x = ((y*(z*y))*(x*y))*(x*(y*(y*y)))` | `x = ((y*(z*y))*(w*y))*(x*(y*(y*y)))` |
| O0097 | `x = ((((y*y)*(x*z))*((x*x)*x))*y)*y` | `x = ((((y*y)*z)*((x*x)*x))*y)*y` |
| O0016 | `x = (((((y*y)*(x*z))*x)*y)*(y*y))*y` | `x = (((((y*y)*z)*x)*y)*(y*y))*y` (one rule) |
| H2127 | `x = (y*((((x*x)*y)*(z*x))*x))*y` | the law plus one generalised derived rule (six rules after completion) |

Status of the 18: EXACT-CHECKED (the completion of the system ends; no prover) and SOLVER-accepted (judge queries A
and B at 10 s: 18 of 18, `runs8/obgram/hits_confirmed.json`). NOT kernel-checked: none of the 15 systems has a
Lean term model yet. Credit: the fixed one-step grammar and the exact checker, NOT the adapter. Novelty: not
established and not claimed (`tools/tt_check.py` answers "settled" for every hard-tier entry).
Why these were not found before: the lattices of the earlier cycles were built over non-target laws only, and the
ledger matched open entries as instances of what those lattices contained; the grammar had not been applied to the
open laws themselves with the exact checker.

**Ledger after the rescan (`python -m p8.openled9 scan`, 06:25 to 06:27; 1,657 exact systems).** Open entries with
an exact system: 71 (hard tier 29, ALPS-open 42); with H2127 (two-equation system) and O0215 (solver-accepted only)
73 open entries are settled in some sense: 50 before tonight's exact work, 5 through generator and random-edit
systems, 18 through the grammar on the open laws. The new systems settle exactly their own targets (no further
entry). Adapter-only entries: 0. Judge on the 22 entries outside the first 50: 22 of 22 accepted at 10 s.

**Open laws left for any proposer:** 4,599 (4,617 minus 18): no system on record, own completion does not end, no
one-step generalisation completes. This is the target set of the directive's last step.

## 2026-11-17 06:42:37 — Lean term models written by a program: 67 open entries kernel-checked; rule for the clean P15 measurement

**Automatic term models (`p8/leanmodel9.py`, 06:36 to 06:41).** Input: a law whose exact completion ends with rules
whose right sides are variables. Output: a core Lean file: all binary trees, one decidable condition per rule ("the
pair is an instance of the left side"), product = the first rule that matches, else the node; the proof of the law
is found by symbolic evaluation, innermost product first: a rule applies (instance), cannot apply (no unifier, or an
earlier case assumption forbids it: closed by `grind` from size equations), or applies after refining variables
(`by_cases`, the positive branch substitutes the unifier). The program writes no rule; every step is checked by the
kernel; when a branch does not end in the law's left side or Lean rejects the file, the system gets no certificate.
- It reproduced the hand proof for `x = (((y*y)*y)*x)*((y*y)*z)` at the first attempt (2 rules, 3 splits, 3.6 s).
- Targeted at the open entries without a kernel proof (`python -m p8.leanmodel9 ledger`): 19 systems certified
  (1 to 4 rules, 0 to 24 case splits, 1 to 20 s each; a first broad pass had certified 5 more of the
  `x = (y*z)*(x*(z*(z*z)))` family). Not certified: O0021, O0431, O0999 (a rule with a non-variable right side),
  O1616 (a branch does not end in the left side: the one-step model is not a model there), H2127 (two-equation
  system with a non-variable right side).
- `python -m p8.leanreplay9 settle` with the registry: **`proofs/phase8/LedgerSettled.lean`: 67 open entries with a
  kernel proof of their Austin statement** (lean exit 0; axioms Classical.choice, Quot.sound, propext; sha256
  a029082239d383c5ba43e7b22e2c49ba08dada9fe0df878dfbe9ce4f4d270ec8): hard tier 29, ALPS-open 38.
- Trust table of the 73 settled open entries: KERNEL-checked 67; EXACT-checked only 5 (O0021, O0431, O0999, O1616,
  H2127); SOLVER-accepted only 1 (O0215). Credit: fixed grammar and ledger for 68, generator and random-edit
  systems together for 5; adapter-only: 0. Novelty: not established, not claimed.

**P15, first rows (all 921 laws; measured while other jobs of mine ran).** act s0 429 settled, 730 s (training
162, generation 64, obstruction 152, exact 255, judge 97): 588 per 1,000 s. act s1 362, 405 s (66, 65, 152, 115,
8): 893. facts s0 386, 412 s: 938. Grammar 897, 1,185 s: 757. Random walks (2): 144 / 144 / 125 at 514 / 395 / 479;
(8): 433 at 551. The same 120 training steps cost 66 s, 123 s and 162 s in three runs, and the same kind of check
115 s to 255 s: the clocks are contaminated by my own concurrent jobs (controls, Lean, ledger scans).

**Rule for the verdict, fixed now, before the clean runs.** P15 is decided on a sequential re-run on a quiet
machine: nothing else of mine running; one driver; training, generation and checks of every arm one after the
other; same rows, seeds, steps and proposals budget; names with the prefix Q. The contaminated rows above stay on
record and are not used for the verdict. The obstruction cost stays charged to the act arm (it is the price of the
record). The verdict is (c) of P15 as written: act ahead of every control per second on all three seeds.

## 2026-11-17 07:16:03 — P15 outcome (clean sequential run, 06:42 to 07:13); P14 final rows; 70 entries kernel-checked

**P15, clean run (`p8/tm_lean.ps1 -Quiet`; all 921 held-out laws of fold 0; lean rows, 120 steps, 2 proposals,
exact acceptance confirmed by the judge; nothing else of mine running; every row of
`python -m p8.tm9 table --fold 0 --prefix Q_`).**

| run | settled of 921 | train | gen | obst | exact | judge | total s | per 1,000 s | on the 278-law subset: settled, s, per 1,000 s | exact checks |
|---|---|---|---|---|---|---|---|---|---|---|
| act s0 | 430 | 55 | 47 | 152 | 148 | 9 | 411 | 1,045.5 | 116, 132, 879.4 | 1,440 |
| act s1 | 362 | 63 | 68 | 152 | 120 | 8 | 412 | 879.2 | 106, 129, 819.8 | 1,460 |
| act s2 | 474 | 57 | 48 | 152 | 114 | 12 | 381 | 1,242.9 | 118, 118, 998.8 | 1,418 |
| facts s0 | 386 | 48 | 53 | 0 | 134 | 13 | 247 | 1,562.1 | 111, 84, 1,324.1 | 1,463 |
| facts s1 | 405 | 50 | 45 | 0 | 175 | 10 | 279 | 1,452.8 | 102, 97, 1,050.5 | 1,463 |
| facts s2 | 365 | 45 | 46 | 0 | 165 | 17 | 274 | 1,333.2 | 105, 82, 1,282.0 | 1,498 |
| one-step grammar | 897 | 0 | 0 | 0 | | | 883 | 1,015.5 | 262, 311, 843.0 | 3,117 |
| random walks, 2 per law, s0 / s1 / s2 | 144 / 145 / 125 | | | | | | 224 / 226 / 204 | 642.1 / 641.1 / 612.2 | 37 / 39 / 26 laws | 1,767 / 1,760 / 1,777 |
| random walks, 8 per law, s0 | 433 | | | | | | 725 | 597.1 | 105, 286, 367.8 | 5,536 |

The obstruction cost of 152 s is the sum stored at build time, when other jobs of mine were running. Re-timed
alone at 07:15 (one process, the same 921 completions): 90.5 s wall, 88.6 s CPU. With 90.5 s the act rows are
350 s, 351 s and 320 s: 1,230, 1,033 and 1,481 per 1,000 s. Vampire and Twee at 10 s per law were measured in P13
on 182 of these laws: 5.7 and 0 per 1,000 s. The frozen model was not rerun (P13: 6 per 1,000 s).

**Against P15.**
- (a) HELD: act settles 47 %, 39 %, 51 % (predicted 38 % to 50 %; seed 2 just above); 879 to 1,243 per 1,000 s
  (predicted 450 to 1,100; seed 2 above).
- (b) grammar 97.4 % (predicted 90 % to 96 %: just above) at 0.96 s per law: 1,016 per 1,000 s (predicted 480 to
  760: WRONG, the grammar is cheaper on a quiet machine than I assumed).
- (c) as written, "act ahead of the grammar on all three seeds": **NOT MET with the stored obstruction cost** (seed 1:
  879 against 1,016). With the obstruction cost re-timed alone it is ahead on all three, on seed 1 by 1.7 %
  (1,033 against 1,016), which is no margin. On the 278-law subset act is ahead on seeds 0 and 2 only.
- **The adapter WITHOUT the obstruction is ahead of every control on all three seeds**, on the 921 laws
  (1,562 / 1,453 / 1,333 against 1,016: 1.31 to 1.54 times) and on the 278-law subset (1,324 / 1,051 / 1,282
  against 843). It settles fewer laws than the grammar (40 % to 44 % against 97 %); it is ahead per second because
  it spends 1.6 exact checks per law where the grammar spends 3.4 and the grammar's failing candidates run into the
  completion limits.
- (d) HELD: random walks with 2 per law 14 % to 16 % (612 to 642 per 1,000 s), below both adapter arms on all seeds.
- (e) WRONG as a per-seed statement: act minus facts = +44, -43, +109 laws (+4.8, -4.7, +11.8 points); paired: seed 0
  act only 181, facts only 137; seed 1 125 against 168; seed 2 211 against 102. Mean +37 laws (+4.0 points) with a
  spread between seeds larger than the mean: no stable gap; the short training makes seeds differ by up to 12 points.
- Of the 24 laws the grammar misses, act settles 2, 4 and 4.

**Verdict on the directive's win condition** ("the LoRA settles more held-out laws per unit cost than every control,
across 3 seeds"): MET by the adapter without the obstruction in the lean configuration, under the acceptance and
cost ledger declared before the run. NOT clearly met by the adapter with the obstruction (two seeds ahead, one
level or behind depending on which obstruction timing is used). Not met by either arm in the standard configuration
(P13). **Caveat, not yet measured:** the comparison depends on the checker's limits. The grammar's cost is mostly
failed candidates that run to the 1 s completion limit; the law-only grammar pass on the open laws ran with a
0.3 s limit at 83 ms per candidate. A control tuned that way could be cheaper than measured here. A sensitivity run
with the tight limits for both arms is queued after the open-law stage.

**Decision.** My own P15 text tied the open-law stage to (c) for the act arm, which failed as written. The
directive's condition is about "the LoRA"; it holds for the arm without the obstruction. I take the directive's
wording as the gate and run the open-law stage as one short cycle with both arms and the random-walk control,
prediction first (next entry). The reader who wants the stricter gate should read the open-law results as run
before it was passed.

**P14 final rows (26 deep laws).** act 10 / 8 / 8; facts 11 / 8 / 6; random walks 5 / 6 / 6; grammar with the judge
3 (1,538 s); Vampire 1; Twee 0; enumeration to depth 2 did not finish in 25 minutes and was stopped. Against P14:
(a) held; (b) held; (c) random walks WRONG (5 to 6, predicted 0 to 3), grammar with the judge held (3), Vampire and
Twee held, enumeration not measured; (d) held in both parts so far (with the training charged in full the adapter
is not ahead of random walks: 19 to 26 against 24 to 35 per 1,000 s; without it 76 to 107).

**Kernel count (06:50).** The term-model program now allows rules with a non-variable right side (the value is the
tree built from the matched pieces; the kernel decides) and closes direct size cycles by unfolding before `grind`.
Three more systems certified (O0021, O0431, O0999). `LedgerSettled.lean`: 70 theorems, lean exit 0, axioms
Classical.choice, Quot.sound, propext, sha256 3cb5c642182714ba5a0b52ef3d18036b5cceb2e513bcd5938f2826bd1d3bf925.
Hard tier 29, ALPS-open 41. Not kernel-checked: O1616 (the one-step product is not a model under four rule
priorities), H2127 (a `grind` step fails), O0215 (solver-accepted only). Correction to the entry of 06:42: the
registry then held 19 systems in all, not 19 plus 5.

## 2026-11-17 07:16:03 — Open-law stage: prediction P16 (before the run)

**Targets.** The 4,599 open entries (hard tier and ALPS-open) left by every control so far: no exact system on
record settles them (automatic ledger), their own exact completion does not end (0 of 4,617 ended), and no one-step
generalisation of the law completes (the law-only grammar settled 17, the obstruction grammar 1 more on its slice).
ALPS's own provers failed on all of them by the definition of the list. The adapter sees the law text and, in the
act arm, the obstruction of the law's own failed completion; it sees no other open entry. Nothing reads an answer
file. Every construction is the adapter's or a control's (A1).

**Runs (`p8/tm_open.ps1`, sequential, one seed first).** Lean adapters trained on ALL families (law-only target,
120 steps): act and facts; 4 proposals per law; exact acceptance (the completion of the proposal, or of the
proposal with the law, ends); every exact acceptance confirmed by the judge (queries A and B, 10 s). Control on the
same laws with the same acceptance: 4 random generalisation walks per law. Then every accepted system is completed
and checked against the WHOLE open list by normal forms (A6); an entry is LoRA-only when adapter systems settle it
and no control system, no system on record and no direct completion does. A hit is reported only after the judge,
the kernel replay (`p8/leanmodel9.py`), `tools/tt_check.py` and the public-record check.

**Prediction P16** (guesses).
- (a) The adapter arms together settle 0 to 15 of the 4,599 laws directly (my median: 4). The dev numbers do not
  transfer: there the one-step grammar already reaches 97 %, and on the laws it misses the adapter reaches a third;
  here the grammar has been through the whole list and found 17.
- (b) Random walks (4 per law) settle 0 to 8 (median 2).
- (c) LoRA-only entries after the ledger: 0 to 10 (median 2); at least one: odds 55 %.
- (d) Level 3 (an accepted system settles an open entry other than the law it was proposed for): at most 3 entries.
- (e) act minus facts on the laws settled: inside ±3.

## 2026-11-17 09:01:30 — Standby 07:23 to 08:58, machine on battery: no more jobs; P16 partial outcome (obstruction arm only)

**What happened.** Windows event log: "entering Modern Standby, reason: Lid" at 07:23:48; "exiting Modern Standby,
reason: Lid" at 08:58:49. Every job of mine was frozen for 95 minutes. At 08:59 `p8.common.on_ac()` is False
(battery discharging, 87 %). The remaining steps of `p8/tm_open.ps1` refused to start, as they must (exit 2: "on
battery"): the adapter arm without the obstruction and the random-walk control on the open laws. I start no further
GPU or CPU job while the machine is on battery (rule A8). Only table printing, writing and git since 08:59.

**P16, the part that ran (obstruction arm, one seed; lean adapter trained on all families, 120 steps; 4 proposals
per law).** Targets: the 4,617 open laws of `runs8/tmopen/tasks.json`. That file was written at 05:22, before the
grammar pass, so it still contains the 18 laws the fixed grammar settled later; they are counted separately below.
- 18,468 proposals, 13,822 distinct and parsable, written to `runs8/tmopen/act_s0/proposals.json` at 07:22:13,
  before any check. Exact acceptance: 11 laws; judge (queries A and B, 10 s): 11 of 11.
- The 11: H3321, H1671, H1822, O0447, O1316, O0021, O0673, O0431, O1086, O0097, O0016. **All 11 are among the 17 laws
  that the fixed one-step grammar had settled; the adapter wrote the same one-step generalisations. Laws settled by
  the adapter and not by the grammar: 0.** Of the grammar's other 6 laws the adapter wrote different
  generalisations that do not complete (for H2127 it wrote `x = (y*((((x*x)*y)*z)*x))*y`, which is a rule of the
  completed system the obstruction grammar found, but does not complete alone within the limits).
- Automatic check of the 11 accepted systems against the whole open list (A6, `python -m p8.tmopen9 harvest`): 16
  open entries. Five of them are not the law the system was proposed for: H1102, H2928 and O0994 hold in the model
  of the system proposed for H1822; H1477 and O0958 in that of the system proposed for H3321. That is Level 3 in
  the directive's sense, found automatically. All 16 entries are also settled by systems of the grammar control.
  **LoRA-only open settlements: 0.**
- Cost on record: training 55 s, generation 303 s, obstruction 627 s (stored values, taken under load). The exact-
  check time (46,620 s) contains the standby and is NOT usable. The grammar control settled 17 laws for 4,482
  CPU-seconds. No cost comparison is claimed for this stage.
- Against P16: (a) HELD (11, predicted 0 to 15, median 4). (b) not run. (c) 0 so far; the 55 % I gave to "at least
  one LoRA-only entry" did not happen for this arm. (d) WRONG by two: 5 entries through a system proposed for
  another law (predicted at most 3); none of them new. (e) not measured.

**Not run, because of the battery (commands for a machine on AC power, to be run one after the other):**
- the arm without the obstruction and the random-walk control on the open laws:
  `powershell -File p8\tm_open.ps1 -Seeds 0 -K 4 -NoTrain` runs both arms again and the control; the facts adapter
  `artifacts/phase8/tmL_facts_fall_s0` was not trained (drop `-NoTrain` to train both).
- the sensitivity of P15 to the checker's limits: `powershell -File p8\tm_fast.ps1` (same adapters, 0.3 s limit for
  every arm; about 15 minutes). Until it has run, "the adapter without the obstruction is ahead of every control
  per second" holds for the declared limits only.
- seeds 1 and 2 of the open-law stage; the frozen model in the lean configuration.

**Public record (web search at 07:25; the two abstracts and titles only).** ALPS (arXiv 2608.15979): 3,080 laws
proven trivial, 262 Austin laws in 195 classes, 4,141 unresolved; the strongest model tested solves none on the
construction side. Trace-Tree (arXiv 2609.05690): by its title, 28 new order-five Austin classifications; the paper
was not opened. Lab record (INVARIANTS): 4,027 of ALPS's finite-model-free laws form the hard tier that its
prover portfolio did not resolve. The 30 hard-tier entries settled here have 8 to 10 leaves. No source was found
that lists them, or the 43 ALPS-open entries, as resolved. That is the absence of a finding in a short search, not
a novelty claim.

**The three numbers at the end of the night.**
1. LoRA against the best control, held-out laws per 1,000 s of total cost: lean configuration, clean run, adapter
   without the obstruction 1,562 / 1,453 / 1,333 against 1,016 for the one-step grammar (three seeds; declared
   limits; sensitivity run pending); adapter with the obstruction 1,046 / 879 / 1,243 (1,230 / 1,033 / 1,481 with
   the obstruction re-timed). Standard configuration: 176 / 147 / 207 against 490: the grammar is ahead.
2. With minus without the obstruction: +3, +6, +8 laws of 182 (standard); +44, -43, +109 of 921 (lean); -1, 0, +2 of
   26 (deep). No stable gap. A wrong obstruction costs 20 to 29 laws of 182.
3. LoRA-only open settlements that survive the checks: 0.
Open entries settled in any way: 73; kernel-checked 70; none by the adapter alone; novelty not established.

## 2026-11-17 21:35:48 — Second machine: the rewrite-system adapter runs on the AMD Strix Halo box (user's request)

**Access.** The user's Linux box (Ryzen AI Max+ 395, Radeon 8060S, ROCm; an LXD container, Ubuntu 26.04.1) is driven
from this PC through one SSH connection the user logged in to (WSL ControlMaster). No agent, key or service on the
box. Every command is a script under `D:\Claude\Project_LoRA\strix_audit\`, sent by `run_remote.ps1` in a visible
terminal tab and logged in `strix_audit\logs\` (commands.log has script, hash, time, exit code).
Sent to `/home/user/strix_lora`: lab code (p8, src, protected/phase5, compat), `runs8/tm/tasks.json` and the lean
rows, and Qwen3-0.6B (1.5 GB, 190 s). The frozen open list was NOT sent.

**Port (backward compatible; laptop behaviour unchanged).** `src/qwen5.py`: model folder from `MDLAB_MODELS`; on ROCm
the math kernel of scaled_dot_product_attention is forced (the default kernels fail with hipErrorInvalidValue in a
four-line test on this GPU); the fp16-accumulation switch is optional. `p8/common.py`: the power check and the
priority calls are Windows-only (the box has no battery). New: `p8/strix_check.py` (exact acceptance without torch),
`p8/strix_bench.py` (train, propose, exact checks on a CPU pool while the GPU generates, hardware sampled each second).

**Run 1 (`run1_replica.sh`, log `run1_replica_20261117-213200.log`): the lean configuration of P15, no-obstruction
arm, seed 0, on the box.** Qwen3-0.6B bf16, rank 32, 120 steps, batch 16, gradient checkpointing OFF (the laptop
trainer has it on). Training 44.1 s (0.36 s per step, 43.6 rows/s, 2,498 tokens/s; GPU busy 93 % mean, 114 W, 64 C,
peak 5.9 GiB). Proposals for the 921 held-out laws, 2 each: 60.8 s; 1,679 exact checks, 119 CPU-seconds on 28
workers, finished 0.9 s after the generation. Settled 473 of 921 (51.4 %), 29 of 40 targets. The laptop's three
clean seeds of the same arm: 386 / 405 / 365. Not the same trainer (no checkpointing, other batch order), one seed.

**Run 2 (`run2_batch_sweep.sh`): does a bigger batch turn memory into throughput? No.**

| micro-batch | s/step | rows/s | tokens/s | peak GiB | GPU busy % | W |
|---|---|---|---|---|---|---|
| 8 | 0.20 | 39.4 | 2,223 | 3.6 | 53 | 88 |
| 16 | 0.38 | 41.7 | 2,346 | 5.6 | 92 | 124 |
| 32 | 0.87 | 36.9 | 2,153 | 10.2 | 100 | 127 |
| 64 | 1.93 | 33.1 | 1,910 | 17.9 | 100 | 121 |
| 128 | 3.98 | 32.2 | 1,840 | 34.3 | 100 | 115 |

The GPU is compute-bound from batch 16 on; more memory in use gives no more rows per second. Memory grows by about
0.26 GiB per row. What the 64 GiB buys is a larger model, not a larger batch. No larger model is on the box yet.
﻿
## 2026-11-17 21:58:59 — Strix Halo box: memory ceiling measured, Qwen3.5 path, detached 27B run started

- Run 3 (`run3_mem_probe.sh`): 60 GiB of 4 GiB blocks went onto the GPU, the next failed at a hard 64 GiB; the
  driver's shared memory stayed at 0.1 GiB and system RAM available stayed at 58.7 GiB. Two fixed pools (64 GiB GPU,
  61 GiB system); ROCm does not spill.
- `p8/strix_q35.py`: the same task through Unsloth for Qwen3.5 (the lab runtime loads Qwen3 only). Run 4 on the cached
  Qwen3.5-2B: 69 steps in 60 s (1,098 tokens/s, peak 8.9 GiB), loss 1.23 to 0.14; 200 held-out laws, 2 proposals:
  31.8 s, 66 settled (33 %). Generation falls back to slow reference kernels (flash-linear-attention and
  causal_conv1d are not installed on the box; not installed by me).
- User approved the download of Qwen/Qwen3.5-27B (55.6 GB, Apache-2.0 per the repo card; 33 GB of disk remain).
- The laptop's battery is nearly empty. At the user's request the rest runs DETACHED on the box (tmux session
  `strix_lora`, `~/strix_lora/pipeline.sh`, log `~/strix_lora/logs/pipeline.log`): finish the download; then
  Qwen3.5-27B bf16 LoRA rank 32, 15 minutes of training on `rowsL_facts_f0.json`; then 2 proposals per law for 150
  held-out dev laws and then the 4,599 open laws left by every control, for at most 90 minutes, each proposal
  checked exactly on 28 CPU workers. No prediction was written for this run: it was launched in haste before the
  laptop died. Its results are NOT yet checked against the frozen open list (that check lives on the laptop).
﻿
## 2026-11-18 09:55:57 — Detached 27B run on the Strix Halo box: trained, then out of GPU memory before any proposal

Log `~/strix_lora/logs/pipeline.log` (box), digest in `strix_audit\logs\log_digest_*.log`.
- Download of Qwen/Qwen3.5-27B: 06:58 to 08:23 UTC, 11 files, 55,586,166,412 bytes (about 11 MB/s on average).
- Load: 129 s, 51.0 GiB on the GPU; LoRA rank 32 on the seven projections: 159.4 M parameters.
- Training, 900 s box: 110 steps of batch 16 (micro 4), 7.4 s per step after a 93 s first step, 117 tokens/s,
  1.95 rows/s; loss 1.07 (first 3 steps) to 0.14 (last 3); peak 58.9 GiB allocated, 61.4 GiB in use on the GPU;
  GPU 92 % busy on average, 114 W mean, 132 W max, **temperature up to 90 C**. Adapter saved
  (`runs8/strix/r5_q35_27B/lora`, 638 MB).
- Proposals: none. The first generation batch (32 laws x 2 samples) ran out of GPU memory at 08:41:06 inside the
  gated-delta-rule kernel: the optimizer state and gradients of training were still on the GPU (62.5 GiB allocated).
  My error: the script did not free them before generating. The pipeline then ended (exit code 1); nothing of mine
  is running on the box. No law was proposed for, so there is no result on development or open laws.
- The process using one CPU core on the box (pid 25504, 99.7 % for 18 h 40 min) is the stuck notebook kernel seen
  on 2026-11-17, not this job.

## 2026-11-19 00:14:08 — Why the 27B adapter settles dev laws and no open law; new task: completion repair; prediction P17 (before the run)

**Run 6 on the box (2026-11-19 08:00 to 08:39 UTC, read from the user's terminal; the user ran every command).**
Qwen3.5-27B with the adapter trained on 2026-11-18 (110 steps, `runs8/strix/r5_q35_27B/lora`), no new training,
2 proposals per law, 20 minutes of proposing: 896 laws reached (30 held-out dev laws, then 866 open laws), 19 settled.
The user printed the win file: all 19 are dev laws (19 of 30, 63 %); **open laws settled 0 of 866**. Two crashes
before it ran, both from my launch settings on the box's new stack (torch 2.14 + ROCm 10.1): hipBLASLt on
(segfault), then `HSA_OVERRIDE_GFX_VERSION=11.5.0` (rocPRIM kernel not found). Fixed with hipBLASLt off and the
override at 11.5.1 (the GPU's own model). My prediction for the open laws was 0 to 2 candidate wins: held at 0.

**Diagnosis (aggregates of files on record; no open law was read).**
- The open targets have 6 to 9 leaves (5 / 452 / 1,896 / 2,264 laws). Their own exact completion fails by DIVERGING:
  rule limit 4,066 of 4,617, term size limit 402, unorientable 144, time limit 5.
- The adapter's training tasks are instances of exact systems: 4 to 16 leaves, median 11, and the target is the
  system's law, a GENERALISATION of the task law. The adapter learned to undo instantiation. On the open laws that
  menu has been walked by the one-step grammar (17 settled); P16's adapter wrote the same 11 of them and nothing else.
- So the open laws ask a different question from the one the adapter was trained on: not "which law is this an
  instance of" but "which extra rule makes this diverging completion end". That is finding A16 (spec section 4.2 in
  rewriting terms), the one place where the record of the failure is needed to state the answer; its fixed grammar
  found 1 repair on 131 open laws, and no adapter was built for it.

**Task from now on: completion repair.** Input: a law L whose completion does not end, and the trace (the rules the
failed completion derived, all certified consequences of L). Output: an equation g. Accepted exactly when the
completion of {L, g} ends (terminating, confluent, contains L: a model of L with two elements; p8.kb9, no prover).
g is a conjecture and need not follow from L.

**Statements to test (new to this lab; classical sources named).**
- R1 (anti-unification repair). When a completion diverges through a family d_n whose members differ in a growing
  context, the least general generalisation lgg(d_n, d_n+1) replaces the growing part by one variable and subsumes
  the family (Thomas and Jantke 1989; Hermann 1990, crossed systems). As a candidate class it has at most
  C(8,2) = 28 members per law against about 150 for one-step generalisations of every derived rule.
- R2 (the positive class is closed under backward rewriting). For a complete system R the laws x = T that hold in
  its normal-form model are exactly those with T ->* x, so they are generated from x by backward rewrite steps
  (r sigma replaced by l sigma). Instances of the system's law are the depth-1 part of this class; the one-step
  grammar inverts only that part. Laws at backward depth 2 or more are certified training tasks whose repair is a
  rule of R and is NOT a generalisation of the task law.

**Prediction P17 (repair landscape; `python -m p8.repair9 land --split train`).** 546 development laws of the open
list's population (order 6 and 7, status HARD, split train, firewall applied); per law the trace (at most 8 rules)
and, for each class, the first candidate whose completion with the law ends (0.3 s per candidate).
- (a) the law's own completion does not end for at least 95 % of the laws;
- (b) law1 (one-step generalisation of the law): 0 to 2 % of the laws (open list: 0.4 %);
- (c) der1 (one-step generalisation of a derived rule): 0.5 to 4 %, median guess 1.5 %;
- (d) lgg: 0.5 to 5 %, median guess 1.5 %, and at least 3 times der1's repairs per CPU-second;
- (e) some class: 1 to 7 % (5 to 40 certified repairs, the first real training rows for the repair adapter).

## 2026-11-19 00:30:14 — P17 outcome (repair landscape on development laws); tiny-equation probe; prediction P18 (before the run): Level-3 harvest of every proposal on record

**P17 outcome** (`python -m p8.repair9 land`, 00:14 to 00:29, 12 workers, 915 s wall; file
`runs8/repair/land_train.jsonl`). 546 development laws (order 6 and 7, HARD, split train).

| class | laws repaired | share | candidates per law | CPU s | repairs per 1,000 CPU s |
|---|---|---|---|---|---|
| lgg (anti-unification of two derived rules) | 26 | 4.8 % | 16.0 | 435 | 59.8 |
| law1 (one-step generalisation of the law) | 28 | 5.1 % | 11.5 | 93 | 300.0 |
| der1 (one-step generalisation of a derived rule) | 27 | 5.0 % | 101.1 | 10,086 | 2.7 |
| some class | 32 of 545 | 5.9 % | | | |

Own completion: ends for 1 law; does not end for 545 (rule limit 445, unorientable 62, term size 28, time 10).
Repaired by one class only: law1 2, der1 1, lgg 0. Beyond law1: 4 laws (0.7 %).
- (a) HELD (99.8 % do not end). (b) WRONG: law1 repairs 5.1 %, I said 0 to 2 %. The development pool was never
  filtered by a one-rule confluence check; the open list was (0.4 % there). For a population like the open list the
  development laws must first lose the law1-repairable ones. (c) der1 5.0 % in all, but 0.7 % beyond law1, close to
  the 1 of 131 on the open laws. (d) lgg reaches 22 times der1's repairs per CPU-second (HELD, I said at least 3)
  and repairs NO law that law1 or der1 does not: R1 gives a cheaper route to the same repairs, not new ones.
  (e) HELD (5.9 %).
- Tiny-equation probe (scratch script, 60 development laws with no fixed-class repair, all 1,945 orientable
  equations whose left side has at most 4 leaves, 0.2 s each, 1,413 CPU s): 1 law repaired, by one equation
  (`((x*x)*x)*y = (y*x)*x`). So a small extra equation repairs about 1.7 % of such laws at 23.5 CPU s per law.
- Reading: on laws like the open ones, each fixed repair class settles about 1 % at 20 to 30 CPU-seconds per law.
  Certified repairs exist but are rare and expensive to enumerate; that is the regime of T12.3 where a proposer
  with mass on the right repair pays (rank of the first certified repair), and where real training rows are scarce.

**Synthetic repair tasks (R2), smoke test.** `p8.repair9` builds laws by backward rewriting from an exact system
and keeps those whose own completion does not end: 51 tasks from 344 draws in 24 s; but 44 of 51 have a model with
two elements (the laws that follow from a system are much weaker than the system). 389 of the 473 systems on record
have no model up to size 3; the tasks must be filtered the same way to resemble the open population.

**Gap found in the Level-3 check.** The directive asks that every certified artifact be checked against the whole
frozen open list. Only proposals that settled their OWN target went through it (11 systems of P16; the grammar's
hits). On record and never scanned: 51,240 adapter proposals (arms act, facts, unrel; 26 runs on development and
open laws), 1,456 of the frozen model and 80,954 of controls. A proposal that fails its own target can still be a
complete system, hence a certified artifact, and may settle another open entry.

**Prediction P18** (`python -m p8.harvest9 scan`: exact completion of every distinct proposal alone, 1 s limit; scan
of each complete system against the 4,671 open entries by normal forms; attribution by writer).
- (a) 20 to 50 % of the distinct adapter proposals are complete systems;
- (b) open entries that hold in some harvested system and are not among the 73 settled before: 0 to 15, median 3;
- (c) of these, settled only by adapter-written systems: 0 to 6, median 1; at least one: odds 45 %.
Any such entry is a CANDIDATE until the judge, the kernel replay and the record checks have run.
## 2026-11-19 00:50:28 — P18 outcome (Level-3 harvest: nothing new); two dead ends closed; prediction P19 (before the run): anti-unification control on the open laws

**P18 outcome** (`python -m p8.harvest9 scan`, 00:30 to 00:49, 12 workers; `runs8/harvest/scan.jsonl`).
50,121 distinct proposals of 48 runs completed alone (1 s limit): 3,505 complete systems (7.0 %; written by an
adapter 1,930, by a control 1,831, by the frozen model 32; some by more than one). Not complete: unorientable
equation 25,664, rule limit 11,925, time limit 6,583, term size limit 2,441, step limit 3.
Open entries that hold in some harvested system: 62;
settled before: 62; **new: 0; adapter-only: 0.** Against P18: (a) WRONG, far fewer proposals are complete systems
than the 20 to 50 % I guessed (about 7 %); (b) 0, inside 0 to 15 but below my median of 3; (c) 0: the 45 % I gave
to "at least one adapter-only entry" did not happen. The gap in the Level-3 check is closed: every proposal on
record has now been through it, and it holds nothing new.

**Dead end 1: synthetic repair tasks by backward rewriting (R2).** 1,261 tasks without a model up to size 3 came
from 97 systems but have only 11 distinct targets; 1,146 of them have the target `x = (y*x)*(x*z)` (4 leaves, one of
the enumerated tiny systems). Reason: a law with at most 10 leaves can hold two nested instances only of a rule
with at most about 5 leaves. R2 is true and useless at the size of the open laws: stopped (job killed at 00:39).

**Dead end 2: a wider term order.** What stops a completion as "unorientable"? Sample of 1,500 adapter proposals
for open laws (P16), completed alone: collapse (a variable equals another variable or a term without it) 49.8 %;
rule limit 16.6 %; variable condition 9.1 %; equal size and not orientable by Knuth-Bendix with lexicographic
tie-break 8.9 %; time limit 7.4 %; unparsable 3.9 %; term size 2.9 %; complete 1.2 %; equal size and orientable
with the lexicographic tie-break 0.2 %. Order-8 development laws, own completion (600): rule limit 46.7 %, collapse
16.2 %, variable condition 15.0 %, time 13.2 %, permutative 4.5 %, term size 3.3 %, complete 0.8 %, lexicographic
0.3 %. A lexicographic tie-break in p8.kb9 would rescue 0.2 to 0.3 %: not worth changing the trusted checker.
**Half of what the adapter proposes for an open law is an over-generalisation that collapses.**

**Order-8 development pool** (`python -m p8.repair9 pool`): ALPS-style extensions of the 1,154 order-7 development
laws with status MODEL or HARD; own split train; no firewall class; no model up to size 3: 16,452 laws
(`runs8/repair/pool8_train.json`). Mining with lgg and law1 started 00:42 (first 806 laws: law1 1.9 %, lgg 1.1 %,
repaired by lgg and not by law1: 0).

**Prediction P19** (CONTROL, no adapter: `python -m p8.repair9 land --set open --classes lgg,law1`; law texts and ids
only). On the 4,617 open targets of `runs8/tmopen/tasks.json`:
- (a) law1 reproduces the grammar's 17 settlements (15 to 19; the candidate generator is p8.obgram9's, as then);
- (b) lgg repairs 15 to 45 laws in all;
- (c) laws repaired by lgg and not among the 73 entries settled before: 2 to 30, median guess 10. Basis: 0.55 % of
  the order-7 development laws had such a repair, 0 of 806 order-8 laws so far, 1 of 131 open laws for der1.
Whatever this control settles is a CONTROL settlement; it is the baseline the repair adapter has to beat.
## 2026-11-19 00:54:40 — First certified repairs on OPEN laws by the anti-unification control (partial); repair adapter v1; prediction P20 (before the runs)

**P19, partial at 00:53 (543 of 4,617 open targets examined; the run continues).** Repaired 7: by lgg 6, by law1 4.
Four were settled before (H3321, O0994, H2928, O0447: systems on record). **Three are not among the 72 entries
settled before tonight: O1490, H2641, O1018, each repaired by lgg only** (completed systems of 6, 5 and 2 rules;
the added rule has 28, 18 and 18 leaves). Exact acceptance by p8.kb9; judge and kernel replay not yet run.
These are CONTROL settlements: no adapter wrote them. They come from statement R1 (written at 00:14).

**Certified repairs of development laws so far** (`python -m p8.repair9 rows2 --from train,pool8_train`): 172
repairs on 133 laws (order-7 split train, all three classes; 4,167 of the 16,452 order-8 laws, lgg and law1):
140 are one-step generalisations of the law, 32 are not ("family"). A tenth of the laws held out by id (16 laws, 3
with a family repair). Training rows: family repairs 3 times, law repairs once, each with its mirror image: 414 rows
per arm. Arms: trace (law and derived rules in the prompt) and facts (law only).

**Repair adapter v1.** Qwen3-0.6B, rank 32, 150 steps of batch 16 on these 414 rows; 8 proposals per law; a proposal
is accepted when the exact completion of the law with it ends (1 s).

**Prediction P20.**
- (a) held-out repaired development laws (16): trace arm settles 5 to 11; facts arm at least 2 fewer.
- (b) order-7 development laws, split search (about 300, never mined): lgg and law1 repair about 5.5 %; the trace
  arm settles 6 to 14 laws, 0 to 2 of them not repaired by lgg or law1.
- (c) open targets (4,617, 8 proposals each): the trace arm settles 8 to 30 laws; not settled before tonight: 2 to
  15; not settled by tonight's lgg control either: 0 to 4, median guess 1.
With 414 rows this is a first reading of the task, not a trained proposer: I expect it to copy the law-type repairs
and to write few generalised derived rules.
## 2026-11-19 01:06:19 — Anti-unification repair settles new open entries (CONTROL, partial); Level 3 through repair systems; first kernel certificates; no headroom for nearby menus; laptop GPU capped

**P19 so far (2,368 of 4,617 open targets examined at 01:05; the run continues under `p8/repair_night.ps1`).**
- Own-target repairs not settled before tonight: O1490, H2641, O1018, H1920, H2704, H1829, H1198, O0444 (8 at
  1,440 laws; 0.56 %), all by lgg (the least general generalisation of two rules of the law's own failed
  completion), none by law1. Exact acceptance (p8.kb9): the completion of the law with the added rule ends.
- **Level 3** (`python -m p8.repair9 l3`, 01:03; the 77 distinct repair systems on record, from development laws
  and from open laws, against all 4,671 open entries by normal forms): 76 entries hold in some repair system; 47
  were settled before tonight; **29 are new**. 8 are the own targets above; **21 hold in a system made for another
  law**: 19 hard-tier entries (H0016, H0280, H0499, H1200, H1566, H1620, H1768, H1936, H2364, H2771, H2872, H2966,
  H3000, H3226, H3339, H3376, H3430, H3487, H3768) in the 5-rule system found for H1198 and H1829, and O0455 and O0456 in a 6-rule system found for two
  DEVELOPMENT laws (order-8 pool law 3134 and order-7 law train:305). The last two are Level 3 in David's sense:
  an artifact made for a law that is not a target settles open entries, detected automatically.
- **Attribution: every one of the 29 is a CONTROL settlement** (fixed rule lgg; for the development-law system
  also der1). No adapter wrote any of them. Adapter-only open settlements tonight: 0.
- Kernel replay (`python -m p8.repair_lean run`; p8.leanmodel9 writes the term model of the completed system, Lean
  4.35 checks the law in it): O1490 OK (6 rules, 17 case splits, 123 s), O1018 OK (2 rules), H2704 OK (10 rules);
  H2641 no certificate (a `grind` step fails), H1920 no certificate (timeout at isDefEq). The others are in the
  queue. Until an entry has its Lean file it is EXACT-checked only. Judge (Vampire under WSL) not run: the project's
  permission rules now deny me `wsl` commands; the user can run `python -m p8.obgram9 harvest`-style confirmation.
- Trace-Tree and public-record checks: not done. No novelty is claimed.

**P19 against the prediction (interim).** (c) I guessed 2 to 30 new own-target repairs, median 10; 8 after 31 % of
the list points to about 25. Not predicted at all: the Level-3 yield of the repair systems (21 more entries).

**Headroom beyond lgg (development laws; `land --set train --classes lggd,lgg2,lgg1 --skip train`).** 192 order-7
development laws that no fixed class repairs: lgg over a 14-rule trace 0; lgg of an lgg candidate with a third rule
0; one-step generalisations of lgg candidates (112 per law) 0. So around the anti-unification repair there is
nothing for a proposer to add on these laws: the fixed rule already takes what that neighbourhood holds.

**Laptop GPU.** `python -m tools.gpu_preflight` at 00:56: capped (power limit 33 W, 375 MHz, P5). By the lab rule I
start no GPU work and change no power setting. The repair adapter v1 (P20) is therefore NOT trained; P20 stands
unrun. CPU work only since 00:54.
## 2026-11-19 08:33:14 — P19 final (anti-unification control on all open targets): 47 new open entries, 20 kernel-checked; repair rows; prediction P21 (before the box run)

The driver `p8/repair_night.ps1` ran from 01:06 to 01:33 (log `runs8/logs/repair_night.log`); all steps exit 0.

**P19 outcome, all 4,617 open targets** (`runs8/repair/land_open.jsonl`, finished 01:20):

| class | laws repaired | share | candidates per law | CPU s | repairs per 1,000 CPU s |
|---|---|---|---|---|---|
| lgg | 43 | 0.9 % | 14.3 | 5,724 | 7.5 |
| law1 | 17 | 0.4 % | 11.7 | 2,718 | 6.3 |
| some class | 47 | 1.0 % | | | |

Repaired by lgg only 30, by law1 only 4. Own completion of the targets: rule limit 3,609, term size 485, time 342,
unorientable 181; none ends. Against P19: (a) HELD (law1 17). (b) HELD (lgg 43, I said 15 to 45). (c) the lgg
repairs not settled before number 30, the top of my range (2 to 30, median guess 10).

**Level 3 after the full run** (`python -m p8.repair9 l3`, 01:33; 136 distinct repair systems from open and
development laws): 97 open entries hold in some repair system; 50 were settled before tonight; **47 are new**:
30 own targets and 17 through a system made for another law (16 hard-tier entries in the 5-rule system of H1198,
H1566 and H1829; O0455 in the system of O0456 and of development law p8t:11778). Entries settled in any way: 72
before tonight, 119 now. **All 47 are CONTROL settlements (fixed rule; no adapter). Adapter-only: 0.**

**Kernel replay** (`p8/repair_lean.py`; own targets with the law in the system, and every new entry as a theorem in
the system on record, entry or mirror image): kernel certificates for 20 of the 47: H0280, H1198, H1566, H1768,
H2704, H2771, H3226, H3887, O0019, O0094, O0095, O0242, O0443, O0444, O0456, O1005, O1018, O1097, O1490, O1536.
The other 27 are EXACT-checked only (p8.kb9): the program's one-step product is not a model under any of the four
rule priorities, or a `grind` step fails, or Lean times out at isDefEq, or more than 150 case splits. Judge,
Trace-Tree and public-record checks: not run. No novelty is claimed.

**Order-8 development pool, mined** (16,452 laws; lgg and law1): repaired 357 (2.2 %): lgg 282, law1 343, lgg only 14.
**Training rows** (`rows2`, 01:33): 499 certified repairs on 389 development laws (58 are not a one-step
generalisation of the law); 41 laws held out (4 with such a repair); 1,104 rows per arm with mirror images.
Prompt 134 tokens median (186 max) with the trace, 48 without; target 14 median (69 max). The control's repairs
on open laws have 29 tokens median, 81 max.

**Box run 7 (the user runs it; decided by the user at about 08:30: "Use the box").** Qwen3.5-2B through Unsloth,
rank 32, at most 300 steps or 7 minutes on the 1,104 rows; 4 proposals per law, exact acceptance (completion of
law + proposal ends, 1 s); laws: the 41 held-out development laws, then the 4,617 open targets in a fixed random
order, 50 minutes of proposing at most. Then the facts arm (no trace in the prompt) on the first 1,041 laws.
Afterwards on the laptop: Level 3 of every accepted system, comparison with the fixed rule, kernel replay.

**Prediction P21.**
- (a) held-out development laws (41 with a known repair): trace arm settles 15 to 30; trace minus facts between
  -3 and +6 (37 of the 41 have a repair that generalises the law itself, which needs no trace).
- (b) open targets reached: the trace arm settles 10 to 35; of these, not settled before tonight 4 to 20; **not
  settled by the fixed rule either: 0 to 4, median guess 1.**
- (c) new open entries through adapter-written systems only (Level 3 included): 0 to 5; at least one: odds 40 %.
- (d) per second the fixed rule stays ahead on the open laws (it cost 8,442 CPU s for 47 laws: 5.6 per 1,000 s).
## 2026-11-19 08:36:32 — Box run 7 changed by the user: short, large model only; prediction P21 replaced

User, just before 08:36: "only doing short quick runs with the large model from here on". The 75-minute 2B plan of P21 is
withdrawn before it ran. New run 7 (`strix_audit/run7_repair_27b_short.sh`): Qwen3.5-27B, trace arm only, 6 min of
training (micro-batch 2; about 45 steps of 16 rows, less than one pass over the 1,104 rows), 4 proposals per law,
64 new tokens at most, 15 min of proposing: 16 held-out development laws, then open targets in a fixed random order.
Hard limit 30 min.

**Prediction P21' (replaces P21).** Generation of the 27B at 4 proposals of up to 64 tokens: about 0.15 to 0.3 laws per
second, so 130 to 270 laws reached. (a) development laws: 5 to 12 of 16. (b) open laws reached: the fixed rule repairs
about 1 %, so 0 to 4 settled, and **0 to 1 not settled by the fixed rule (median 0)**: a run this short is a
check that the 27B learns the repair task, not a fair shot at an adapter-only win.
## 2026-11-19 08:41:49 — Run 7q: a quick experiment of the repair task on the 27B (user, 08:40: "a quick ~3-5 min experiment"); prediction P22

Script `strix_audit/run7q_repair_27b_quick.sh` (the user pastes it; package `strix_out/repair_pkg.tgz`, strix_q35.py
md5 114a362d...). Qwen3.5-27B, trace arm, LoRA rank 32. Training: 150 s time box, steps of 4 rows (micro-batch 1),
learning rate 3e-4 with 2 warm-up steps (new option `--warmup`) and a cosine over 24 steps. Proposing: 120 s time box,
4 proposals of at most 64 tokens per law, 8 laws per batch; 16 held-out development laws first, then open targets.
Hard limit 11 min. The 27B load (about 3 min) and the first-step compile (about 1.5 min, run 5) are fixed costs: the
whole run takes about 8 to 9 minutes, of which about 4.5 are training and proposing.

**Prediction P22.**
- (a) the run ends without running out of GPU memory: training peak 56 to 60 GiB, generation peak 54 to 58 GiB;
- (b) training: 10 to 16 steps (40 to 64 rows, about 5 % of the 1,104); loss of the last 3 steps under half that of
  the first 3;
- (c) laws reached: 30 to 50 (16 development, the rest open);
- (d) development laws settled: 2 to 8 of 16;
- (e) open laws settled: 0 (0 to 1). This run tests that the path works and that the 27B starts to learn the task.
## 2026-11-19 09:14:45 — P22 outcome (run 7q on the box: 0 open again); why; prediction P23 (before the run): is there anything beyond the fixed classes?

**Run 7q** (box log `~/strix_lora/logs/run7q.log`, read from the user's terminal; box clock 17:54 to 18:02 UTC).
Load 129.5 s, 50.99 GiB. Training: 12 steps (time box 150 s; first step 99.9 s with compile, then 4.9 s per step;
42 tokens/s), loss 0.651 (first 3) to 0.144 (last 3), peak 57.33 GiB; 51.7 GiB after freeing the optimizer.
Proposing: 135 s, 40 laws (16 development, 24 open), 138 exact checks, generation peak 58.37 GiB. **Settled 11, all
development (11 of 16); open 0.** Exit code 0: the path works end to end on the 27B.
Against P22: (a) training peak HELD (57.3; I said 56 to 60), generation peak 58.4 just above my 54 to 58; (b) HELD
(12 steps; loss down to 22 %); (c) HELD (40 laws); (d) WRONG, better: 11 of 16 (I said 2 to 8); (e) HELD (0 open).
**Every one of the 11 is a one-step generalisation of the law** (the class the one-step grammar has exhausted on the
open laws). Of the 16 development laws, 15 had only that kind of repair on record and 1 (p8t:12281) had another kind;
the adapter did not settle p8t:12281. The training rows are 441 such repairs against 58 others, and the 58 others are
themselves members of fixed classes (lgg, der1). **So the adapter learned to imitate the fixed classes; whatever it
writes there, a control has already written. On the open laws it cannot win this way, however long it trains.**

The user's verdict (received before 09:11:55): "we ended with 0 open again... your fix from last night didnt actually solve anything".
Correct for the adapter: LoRA-only open settlements are still 0. Last night's 47 new open entries are all control.

**The real question: is there anything beyond the fixed classes at all?** On the development laws so far: wider menus
around lgg 0 of 192; equations with a left side of at most 4 leaves 1 of 60. If single-rule repairs outside the
classes are that rare, no proposer can win on the open laws with this certificate; if they exist at a useful rate,
that region is where an adapter must be trained (by certified self-training, since no supervised rows exist there).

**Prediction P23** (`python -m p8.repair9 explore --set train`; 240 order-7 development laws that lgg, law1 and der1
all fail on; per law up to 1,000 random edits (1 or 2 of: cut a subterm occurrence, generalise all occurrences,
identify two variables, grow a variable into a product, graft a small subterm of the trace) of its class
candidates, edits that fall back into a class not counted, exact check 0.3 s; and its lgg candidates again with 25
rules, 800 steps, 1.5 s):
- (a) random edits repair 1 to 6 % of these laws (median 2.5 %), at 0.2 to 2 laws per 1,000 CPU s;
- (b) larger limits on lgg candidates repair 0 to 3 %.
If (a) is under 1 %, the single-rule region beyond the classes is close to empty and the next step is a wider
certificate (two-rule repairs or ordered completion), not more adapter training.
## 2026-11-19 09:33:37 — P23 outcome: the region beyond the fixed classes exists (about 2 %), and brute force pays dearly for it

`python -m p8.repair9 explore --set train` (09:14 to 09:33, 12 workers, 18-minute time box; file
`runs8/repair/explore_train.jsonl`). 93 order-7 development laws that lgg, law1 and der1 all fail on.

| probe | tried | laws repaired | CPU s | laws per 1,000 CPU s |
|---|---|---|---|---|
| random edits (1 or 2) of class candidates, 0.3 s each | 92,976 | 2 (2.2 %) | 11,881 | 0.17 |
| lgg candidates with 25 rules, 800 steps, 1.5 s | | 0 | 414 | 0 |

Repairing edits by kind (tried / repairing): graft 24,692 / 1; ident 21,575 / 1; grow 26,154 / 0; cut 11,115 / 0;
all 9,440 / 0. The two repairs: train:522 `x = (y*((y*x)*z))*(x*w)` (graft then cut; completed system 6 rules) and
train:533 `x = (y*x)*y` (ident; 10 rules, at the rule limit). Both are SMALL laws added to the law.
Against P23: (a) HELD on the share (2.2 %; I said 1 to 6, median 2.5) and WRONG on the cost (0.17 per 1,000 CPU s;
I said 0.2 to 2); (b) HELD (0).

**Reading.** Single-rule repairs outside the fixed classes exist at about 2 % on these development laws, but blind
search pays about 5,900 CPU s for each one (about 1,000 edits per law). That is the regime where a proposer that has
learned where repairs lie can win per unit cost: a few guesses instead of a thousand. Bigger completion limits do
not help (0 of 93). With 2 examples there is nothing to train on yet: certified beyond-class repairs have to be
mined first on development laws (CPU), then the adapter trained on them and tested on held-out development laws
whose only known repairs are beyond the classes, against the random-edit control at matched cost.
## 2026-11-19 10:28:38 — The user's correction: the LoRA must not be stuck at one-step work; the repair becomes a multi-step loop; prediction P24 (before the run)

User (after P23): "Thats bad LoRA engineering if we are making it get stuck at one step work!" Agreed. Every adapter
so far was trained to write ONE answer that must finish the job alone (one system, or one added rule). Completion is
itself a multi-step process, and David's mechanism is a loop: certified obstruction -> proposed repair -> the checker
returns the NEW obstruction -> next repair. The adapter belongs inside that loop.

**Multi-step repair (the task from now on).** State: the law L, the rules G = (g_1, ..., g_t) added so far, and the
trace of the failed exact completion of L + G (the rules it derived). Action: one more rule g_{t+1}. The checker
(p8.kb9) answers exactly: the completion of L + G + g ends (certificate: a model with two elements), or it collapses
(the state is dead: a certified failure), or it derives a new trace (next state). Training rows (I7): every step of
a chain that ends in a certificate, on development laws. Controls: the same loop with the fixed classes (lgg, law1,
der1) at every step, beam search, and random edits. Why this is where an adapter can win: the number of chains
grows as (menu size)^depth, so a control must cut the beam, while a proposer that has learned the step needs a few
guesses per step.

**First question: do chains repair laws that no single step repairs?** `python -m p8.repair9 chain --set train`:
the order-7 development laws that no single fixed-class rule repairs (513); at every step the fixed classes on the
current trace; beam 30 (states that are still deriving rules first, then the least explosive); depth 3; 0.3 s per
completion. A hit at depth 2 or 3 is a certified multi-step repair; when its last rule alone also repairs the law it
is counted apart (a single-step repair outside the classes that the chain found).

**Prediction P24.** (a) chains repair 1 to 8 % of the 513 laws (median 3 %); (b) of these, the last rule alone
suffices for 30 to 60 %; (c) depth 3 adds less than depth 2.
## 2026-11-19 10:44:24 — P24 outcome: chains of fixed-class steps repair 0.9 % more; half of all conjectured steps collapse

`python -m p8.repair9 chain --set train` (10:28 to 10:43, 12 workers, 15-minute time box; `runs8/repair/chain_train.jsonl`).
466 of the 513 order-7 development laws that no single fixed-class rule repairs (own completion: rule limit 379,
unorientable 59, term size 21, time 7). Beam 30, depth 3, the fixed classes on the current trace at every step.

| | count |
|---|---|
| laws repaired by a chain | 4 (0.9 %): depth 2, genuinely two-step 3; depth 2 with the last rule alone sufficing 1; depth 3 0 |
| completions checked | 735,595 (1,579 per law) |
| dead states (the added rules collapse the theory) | 387,241 (52.6 %) |
| open states by depth | 10,228 / 164,595 / 173,208 |
| CPU | 10,613 s: 0.38 laws per 1,000 CPU s |

The four: train:485, train:162, train:282 (two steps each) and train:522 (`x = (y*((y*x)*z))*(x*y)` then
`x = (y*x)*(x*z)`; the random edits of P23 found another repair of the same law).
Against P24: (a) WRONG, low (0.9 %; I said 1 to 8, median 3); (b) 1 of 4 (I said 30 to 60 %); (c) HELD.

**Reading.** Multi-step repairs exist where single steps fail, but a beam over fixed menus finds few of them, at
about 2,600 CPU s each. The loop is right; its steps must come from a learned proposer that is not tied to the
fixed menus. There are no supervised rows for that: such a proposer has to be trained by certified self-training
(propose, check exactly, learn from its own certified chains, and from the certified failures: 387,241 collapses on
record here). That needs many thousands of proposals per round. The 27B on the box writes about one per second in
short runs, so the rounds belong on the laptop GPU with a small model, which `tools.gpu_preflight` reports as
capped (09:11, after the restart).
## 2026-11-19 10:50:28 — First round of the step policy (small model, laptop GPU at 33 W); prediction P25 (before the run)

The user (about 10:45): "done, be quick, i am in class and the fans are annoying". `tools.gpu_preflight` at 10:46
still reports a cap (enforced power limit 33 W, P5, about 280 MHz; AC power on, Windows scheme High performance).
**Deviation from the lab's power rule, logged here:** the user asked for a quick run now, and a 0.6B model runs
acceptably at 33 W (11.5 TFLOPS bf16 measured by the preflight); timings of this run are NOT comparable with uncapped
runs and are not used in any per-second comparison with earlier results.

**Round 0 of the step policy.** Qwen3-0.6B, LoRA rank 32, 120 steps of 16 rows on `rows2_trace.json` (1,104 rows of
certified single-step repairs of development laws, none of them a law of the test set below); training started
10:47:44, about 4.1 s per step. Then `python -m p8.repair9 policy`: 240 of the 466 order-7 development laws that no
single fixed-class rule repairs (the laws of P24); depth 1: 16 proposals per law; depth 2: the 2 best open states
per law (still deriving first, then least explosive), 8 proposals each; exact check 0.3 s.
Every depth-1 hit is a single-step repair beyond the fixed classes; a depth-2 hit is a two-step repair.

**Prediction P25.** (a) laws solved: 0 to 6 of 240 (median 2); (b) more than 40 % of the proposals collapse the theory
or do not parse; (c) per checked proposal the hit rate is at least that of random edits (2 per 92,976 = 0.002 %).
## 2026-11-19 11:04:58 — P25 outcome: round 0 of the step policy solves 0 of 240; the sample is too small to compare with random edits

`python -m p8.repair9 policy` (`runs8/repair/pol0_0p6_s0`; depth 1 generated 10:55 to 10:59, a bug in building
the depth-2 prompts for an empty trace stopped the first start; fixed, and the second start (11:01 to 11:04) reused
the depth-1 proposals on file). GPU capped at 33 W throughout; idle since 11:04.

| | depth 1 | depth 2 |
|---|---|---|
| states | 240 | 421 |
| distinct proposals checked | 1,777 | 1,691 |
| laws solved | 0 | 0 |

In all: 7,208 proposals (3,468 distinct), 1,225 dead states (collapse; 35 % of the checked), 105 unparsable;
generation 431 s (about 17 proposals per second at 33 W), checks 55.7 CPU s. Training: 120 steps, dev loss 0.116.
Against P25: (a) 0, inside 0 to 6 (median 2); (b) WRONG by a little: 38 % collapse or unparsable (I said over 40 %);
(c) NOT DECIDED: at the random-edit rate (2 per 92,976 checks) 3,468 checks give 0.07 expected hits, so 0 hits says
nothing about whether the adapter is better or worse than random edits per check. Telling a tenfold advantage apart
needs about 50,000 distinct checks, about 100,000 proposals: about 100 minutes at 33 W.
## 2026-11-19 11:30:03 — New win criterion; run 8: quick box runs of the two-proposer repair loop; prediction P26

**Criterion (user, after talking with the professor and the lab partner, just before this entry):** a win need not be
LoRA-only; it must come from David's system, with the LoRA as a major component. Results are reported per component.

**Run 8** (`strix_audit/run8_quick.sh`, package `strix_out/repair_pkg2.tgz`). The 27B repair adapter of run 7q
(loaded, no training) writes a rule for an open law; if the completion of law + rule neither ends nor collapses, the
fixed classes (lgg, law1, der1) are applied to the NEW trace and checked exactly (`p8.repair9._check_chain`, 6 CPU s
per proposal). Laws: `runs8/repair/open_fresh.json`, the 4,552 open targets that nothing has settled (119 entries
settled so far are left out), fixed random order; each run takes the next 50 (slice argument). 4 proposals per law,
110 s of proposing, hard limit 330 s. Local test: the chain check recovers all four two-step repairs of P24 from their
first step (0.05 to 1.75 s).

**Prediction P26.** Per run: 35 to 50 laws reached; settled 0 to 2 (median 0); over five runs 0 to 5 (median 1).
## 2026-11-19 12:42:21 — Run 8 slice 0: 0 settled; diagnosis; seeded CPU search (run 9); prediction P27

**Run 8 slice 0** (box 21:28 to 21:33 UTC, read from the user's terminal): load 135.6 s; adapter 0 unexpected keys;
110 s of proposing reached only **24** open laws (0.22 laws/s, 10 new tokens/s; the first batch includes about 50 s of
warm-up); 81 distinct checks used **8.9 CPU s** of about 3,000 available on 28 workers; settled 0. User: "0 settled!
That is your engineering failure mode to fix!" Diagnosis: (1) the GPU writes too few rules in a short run; (2) the CPU
side did almost nothing, because most of the LoRA's rules collapse or do not parse, so the anti-unification step had
no open state to work on. A run of that size had a median of 0 by my own prediction P26.

**Fix: every LoRA rule seeds a CPU search** (`p8.repair9._check_seed`): a collapsing rule is a certified failure and,
by the cone lemma, so is every generalisation of it, so only its instances are tried (identify variables, grow a
variable, graft a trace subterm); every open state gets lgg / law1 / der1 on its new trace and random edits of those.
Local tests on development laws (scratch scripts): (a) seeded search, 60 hard order-7 laws, 233 rules of the 0.6B
policy, 20 s each: 1 law settled (train:533, a weakened LoRA rule `x = (y*x)*y`), 628 CPU s: about 10 CPU s per law,
against about 128 for blind edits with a similar hit rate. (b) Broadcasting 600 distinct LoRA rules as the extra rule
for all 466 hard laws: 1 law (train:522 by `x = (y*x)*(x*z)`, written for another law), 1,935 CPU s.

**Run 9** (`strix_audit/run9_seeded.sh`, package `repair_pkg3.tgz`): 27B adapter of run 7q, 3 rules per law, 48 new
tokens, 10 laws per batch, 100 s of proposing, seeded search 20 s per rule; next 40 fresh open laws per slice.
**Prediction P27.** Per run 30 to 45 laws reached, settled 0 to 1 (expected about 0.2); over five runs 0 to 3.
## 2026-11-20 00:51:36 — Run 9 slice 0: 0; the clause channel is where the system's yield is; run 10 (27B LoRA + clause checker); prediction P28

**Run 9 slice 0** (box 21:44 to 21:48 UTC): 40 open laws, 105 checks, 125.6 CPU s, settled 0. User: "still 0 settled.
can you do MUCH stronger LoRA and other engineering ... This is a powerful station".

**Measurements tonight (laptop CPU; law texts and ids only):**
- Phase-5 engine (unfailing completion with inter-reduction, KBO and LPO both ways, 40 rules) on 140 fresh open
  laws: 0 (every run stops on the term-size limit within a few steps). A stronger completion does not help.
- The archive holds what the term-model work missed: the symbolic clause sweep of 2026-11-16 (masks + greedy repairs,
  3 s per law) accepted clause programs for **995 of 4,016** hard-tier targets; 1,437 more were killed by its time
  limit. The phase-7 hunt's clause LoRA (Qwen3-8B, L2c-8B) wrote checker-accepted programs for 63 of the 206 hard-tier
  laws checked (31 %). None of these is kernel-checked; clause models have no automatic Lean replay yet.
- Budget probe (`runs8/sweep/budget_probe.jsonl`): 56 time-capped hard-tier laws, 400 calls / 40 s: **7 accepted
  (12.5 %)**, about 340 worker-seconds each.
- ALPS-open laws without a finite model, never clause-swept (`runs8/clause/open_probe.jsonl`): 42 laws, 30 s each:
  **10 accepted (23.8 %)**, 1,212 worker-seconds; every program passes 200 random concrete tests.

**Run 10** (`strix_audit/run10_clause.sh`, `strix_out/clause_pkg.tgz`; module `p8/clausebox.py`). Training rows:
353 certified programs of 238 non-open laws (phase-6 archive; 17 rows dropped as firewall classes, incident B2;
every stored program models the law as written: checked on 160 rows). The 27B LoRA is trained in quick rounds
(`run10.sh train`, 150 s each, continued from the previous round). Each quick run: 4 programs per law from the
LoRA; per law one checker process (LoRA programs first, both orientations, then the symbolic arm), 35 s / 50 s wall.
Targets (`runs8/clause/targets.json`): 7 check laws, then 1,234 ALPS-open laws, then 2,064 time-capped hard-tier laws.

**Prediction P28.** Per propose run of about 30 to 40 laws: accepted 4 to 12; the 7 check laws of slice 0 all
accepted; LoRA-written share of the acceptances 20 to 60 %.
## 2026-11-20 01:01:21 — Run 10 training round 0: out of GPU memory at step 4; fix

Box log (09:54 to 09:59 UTC): load 133.7 s; 353 rows (mean 86.1 tokens, max 274); steps 1 to 3 fine (loss 1.85, 1.14,
0.81; 5.4 s per step after a 95.7 s first step; peak 59.7 GiB); step 4 drew the longest rows: out of memory with a
micro-batch of 4, then 2, then 1 (62.6 GiB allocated at the end). Two faults of mine: (1) a fixed number of rows per
micro-batch lets a 274-token row with three others exceed memory; (2) the clean-up after an out-of-memory error ran
INSIDE the except block, where the exception's frames still hold the activations of the failed pass, so nothing was
freed and every retry failed. Fix: micro-batches by a budget of 320 padded positions (rows x longest row; steps 1 to 3
used up to about 480), rows over 160 tokens dropped (10 of 353), clean-up outside the except block with garbage
collection, and every micro-batch's logits and loss released before the next.

## 2026-11-20 11:54:27 — Run 10 round 1 and slice 0: 9 accepted (8 symbolic, 1 LoRA); O1593 new to the lab, symbolic; outcome P28

**Training round 1** (box 10:03 to 10:08 UTC; log in `runs8/clause/r10_s0_box_result.txt`): the fix held. 343 rows
(10 over 160 tokens dropped); the 150 s time box stopped it after 23 of 40 steps (first step 25.3 s, then 5.6 s per step);
loss 1.37 over the first 3 steps, 0.19 over the last 3; peak 58.8 GiB; exit code 0. Adapter `runs8/strix/r10_train1/lora`
(on the box).

**Slice 0** (box 20:16 to 20:22 UTC). Load 123 s. The 90 s generation time box ended after 16 laws, not 40 (129 s,
22 new tokens/s). The LoRA sampled 64 programs. Identical samples are merged before the check (`dict.fromkeys` in
`clause_job`); after that, 17 programs parse for the law as written, and 33 distinct checks ran over both
orientations. Checker 365.5 CPU s; 2 laws killed at the wall. Full table (box terminal):
- H0455, H0488, H1803, H2308, H2560, H3521: symbolic mask. These are check laws: the laptop budget probe accepted them
  before (`runs8/sweep/budget_probe.jsonl`).
- H1066: written by the LoRA. Also a check law: the LoRA's text is identical to the mask program the budget probe
  found in 3.2 s.
- O0798: symbolic mask, the same program the laptop open probe accepted this morning (`runs8/clause/open_probe.jsonl`).
- O1593 `x = y*(x*(y*((z*x)*((x*(w*y))*y))))`: symbolic mask
  `S(z,x,h1) & S(w,y,h2) & S(x,h2,h3) & S(h3,y,h4) & S(h1,h4,h5) => C(y,<x,<y,h5>>,x)`. NEW to the lab: the open
  probe killed it at 45 s.
- Not accepted: O0172, O1554, O1509, O0354, O0178, O0810, O0229.

**Vetting on the laptop** (`python -m tools.vet_clause_r10 all 3000`, records in `runs8/clause/r10_s0_vet.jsonl`).
- `clause6.check_law` re-accepts all 9; O1593 alone takes 25 to 28 s.
- `clause6.semantic_test`: 1,000 of 1,000 for each.
- New independent evaluator `p8/clausever.py`. It has its own parsers, its own unifier with occurs check, and its own
  SLD solver for the least fixed point. It shares no code with protected/phase5 or phase6. An undecided answer counts
  as a failure.
- Evaluator result: PASS for all 9, with 0 failures, 0 undecided and 0 cycles. Inputs: every assignment of trees with
  at most two internal nodes over two atoms (234,256 for four variables); 3,000 random assignments from a pool that
  holds clause-firing trees; and 474 to 1,496 targeted assignments per law in which an inner product of the law
  receives a firing pair.
- This is evidence; the proof is the checker's case analysis. No Lean.

**What this settles.** ALPS (frozen extract) lists O1593 and O0798 as OPEN. Our finite sweep (sizes 2 and 3
exhaustive, affine family, local search on sizes 4 to 8) found no finite model for either.
- A nontrivial infinite model shows the law is not trivial: it does not imply x = y. In ALPS's labels: OPEN to
  satisfiable.
- Whether a nontrivial finite model exists stays open, so this is NOT an Austin classification.
- Novelty against the Trace-Tree repository is undetermined: `tools.tt_check` gives the same verdict for every ALPS
  entry, and the quarantine stands. Public-record check not done.
- Credit: the symbolic arm (control). LoRA-only open settlements: still 0.

**Outcome P28.**
- Accepted 9 (predicted 4 to 12): held.
- The 7 check laws all accepted: held.
- LoRA share 1 of 9 = 11 % (predicted 20 to 60 %): REFUTED.
- The premise of 30 to 40 laws per run failed. Generation, not the checker, limits a run to about 16 laws, and the
  28 CPU workers idle during the 129 s of generation.
- 17 parsed programs from 64 samples. This count comes after duplicates were merged, so it does not separate parse
  failures from repeated samples. The raw samples are in `proposals.jsonl`, on the box.

## 2026-11-20 12:22:25 — 20-agent swarm on the three objections (Austin, kernel, novelty); predictions P29

**Request (user, after slice 0).** "Can we make this a much more serious engineering feat? ... a 20 subagent swarm.
Each agent contributes meaningful engineering work and code ... all agents may work in parallel ... All agent use
ultrathink and are Opus 5.5 with Max reasoning." This explicitly lifts the standing no-swarm preference for this task.

**Facts that shape the plan (checked 12:10 to 12:20).**
- Hard-tier entries (H, 4,027 on the frozen list) are "admissible and unresolved in the ALPS release of 2026-08-16".
  ALPS's admissibility means a machine-checked proof that every finite model is trivial, so a nontrivial model of an H
  entry is an Austin classification.
- ALPS-OPEN laws (O) lack that proof, so O1593 needs a finite-collapse proof of its own.
- The 2026-11-16 symbolic sweep already holds 995 checker-accepted H programs (994 masks, 1 greedy repair). With 7
  budget-probe programs, these are about 1,000 Austin candidates, none kernel-checked, novelty against Trace-Tree
  undetermined.
- The GPU preflight passes again (12:16, 162 W).

**Roles (two workflows of ten, all concurrent).**
- A1: equational finite-collapse prover with Mathlib certificates.
- A2: SMT-guided ground finite-collapse proofs.
- A3: exact finite-model hunter.
- A4: theory of finite collapse.
- B1: certificate-driven Lean replay of clause models.
- B2: reflective (one-theorem) Lean replay of masks.
- B3: Lean replay of the exact-only term models.
- B4: candidate ledger and independent re-verification.
- C1: models beyond the single mask.
- C2: mask-hardness certificates.
- C3: public-record check.
- C4: ALPS judge integration.
- D1: fast mask engine.
- D2: box run 11 package.
- D3: serendipity scan of clause models and TRIVIAL alarms.
- E1: LoRA mask proposer trained on certified-valid sets.
- E2: controls and attribution.
- E3: LoRA proof proposer for finite collapse.
- F1: mathematics of masks.
- G1: complete Austin certificate format.

Shared conventions: MASK FORMAT `<L|D>:<bits>` over post-order non-root inner nodes; HELD-OUT RULE: first hex digit of
sha256(str(class_key)) in 0-3. Reports: `research/swarm_20261120/<ROLE>.md`; data: `runs8/swarm/<ROLE>/`; no agent
edits existing files or runs git.

**Predictions P29** (written before launch; guesses).
- Kernel replay of clause models (B1 or B2): at least one route verifies 80 % or more of a 100-program sample of the
  995 H masks; O1593 may fail on proof size.
- Finite collapse (A1, A2, A4, E3):
  - 6 or more of the 10 public Austin laws proved;
  - 30 % or more of an H sample re-proved;
  - 0 to 2 of the 11 ALPS-OPEN laws with models proved;
  - 0 proofs on HAS_FINITE_MODEL controls (any proof there is a soundness bug).
- A3 finds finite models for 0 to 2 of the 11 ALPS-OPEN laws and for none of the H candidates.
- C2: 50 % or more of the term-model entries are mask-hard.
- C3: no public record settles any candidate; Trace-Tree status stays undetermined for the agents.
- D3: 10 or more Level-3 settlements beyond the laws the programs were made for; 0 TRIVIAL alarms.
- D1: 5 times or fewer CPU-seconds per acceptance on the budget-probe laws.
- E1: the LoRA's first 4 masks contain a valid one on 40 % or more of held-out laws; the symbolic order's first 4 on
  15 % or fewer.
- G1: one fully kernel-checked Austin certificate for a public law.

## 2026-11-22 03:20:56 — Objective derived: certified coverage per charged cost; cost and separation theorems; predictions P30 to P33 (no run yet)

**Request (user, 02:42).** An equation for the LoRA's objective, not for its mechanics, meeting 16 specs; the key
items are a cost theorem (spec 5) and a separation from per-node and nearest-neighbour rankers (spec 6).
Full text: `research/PHASE8_COVERAGE_OBJECTIVE.md`. Lean: `proofs/phase8/CoverageObjective.lean`, exit 0, 42
theorems, standard axioms only, sha256 41164E92067108C2BCBC3C5BEC2E51D440CA012F4B4F9CCD248BCC0810AABB3E.

**Equation.** Units u = open entries modulo trivial closure (maximal elements outside the closure of record and
home law), weight w(u) = 1 + ν·MH(u); S_u(L) = proposals certified to earn u under prompt L; Q_u(L) = q_θ(S_u(L)|L).

    𝒥(θ) = Σ_u w(u)·(1 − Π_L (1 − Q_u(L))^{N_L}) / (C₀ + Σ_L N_L·c̄_L)

**Proved.**
- Kernel: the numerator is the expected number of distinct certified units (`expected_yield`);
  (1 − 1/e)·min(1, N·Q) ≤ 1 − (1−Q)^N ≤ min(1, N·Q); the Bonferroni bound; enumeration by mass per cost pays at most
  c(a)(1 − q(V))/q(a) before the first valid object (`prefix_cost_sharp`, EffortSharp is c = 1).
- Kernel: a per-node ranker orders masks by a linear score; rank(m) ≥ 2^{k(m)} (`strictly_above_ge`); two masks at
  Hamming distance d have rank sum ≥ 2^d + 1 (`far_pair_rank`).
- Kernel: on the composition family, a sequential proposer that maximises the two-draw coverage on training words
  containing every ordered letter pair puts mass 1/2 on each certified object of every word (`chain_generalises`).
- Paper: r-local per-node rankers have mean valid mass ≤ 2^{−⌊k/(4r+3)⌋} on that family; retrieval succeeds with
  probability ≤ |T|·2^{−(k−1)}; the coverage optimum is unique and spread; the first-hit objective only sharpens.

**Negative results of the derivation (equal prominence).**
- The literal shape has five defects (expectation of a ratio; entropy of strings; double counting; zero signal on
  the mask archive with α = 0; enumerable format). Each has a counterexample in the file.
- Theorem 0: in the mask format the registered LoRA-only count is exactly 0 at the measured costs (128 masks ×
  4 CPU-s = 512 cs < 972.8 cs on set D).
- Spec 10 is not obtained by proof. Necessary condition for ≥ 31 of 253: on the laws where every control fails, the
  certified fraction within N draws must average ≥ 31/192 = 0.16 (mean valid mass ≥ 0.043 at N = 4).
- No theorem separates the adapter from every simple model (lookup tables). A tabular sequential model solves the
  composition family too and must join the registered controls.

**What it changes in the LoRA.** Training script unchanged. Rows are resampled each round with weight
w(L)·N·(1 − Q̂_L)^{N−1}·q_t(p|L); target text is the program in the full grammar, never mask bits.

**Predictions (written 03:20, before any run).**
- P30 (theorems): family A = {0,1,2,3}, J(x,y) = ⌊y/2⌋ ⊕ (x mod 2)(y mod 2), k = 24, 32 random training words.
  Per-node logistic control on (j, c_{j−1}, c_j, c_{j+1}): mean valid mass on held-out words ≤ 0.125. Retrieval: 0
  held-out words settled.
- P31 (hypothesis H_AR): the adapter trained on those 32 rows (both objects per word, N = 4 weights) proposes a
  valid mask within 2 distinct proposals on ≥ 90 % of 500 held-out words, both objects within 4 on ≥ 80 %. Tabular
  AR-LOGREG ≥ 95 %. Refuted below 50 %.
- P32: mask-format LoRA-only laws on D: exactly 0.
- P33: no format goes to the registered test unless its certified fraction within 4 draws, on held-out development
  laws where every control fails, has a 95 % lower bound above 0.16.

**Three numbers (rule of 2026-11-17).** LoRA vs best control per unit cost: no new measurement. Gap with vs
without the obstruction: no new measurement. LoRA-only open settlements: 0 (unchanged).

## 2026-11-22 11:11:45 — Test of two outside derivations, one at a time (user's request); predictions P34 to P38 before the runs

**Request (user, 10:5x).** Two models wrote mathematics for the project. Integrate each in turn, test quickly on the
laptop (not the box) whether none, one or both help serendipitous discovery, then propose one quick box run. Do not
spend the time on proofs.
- **Model 1** ("extension compiler"): on B × F_2^d, (a,u)·(b,v) = (a∘b, Λ_ab u + Ω_ab v + c_ab); a law holds iff the
  base law holds, the coefficient matrices agree, and a linear system C_H c = 0 holds; cocycles c separate models;
  plus acceptance statistics (e-values, a 64-law audit gate).
- **Model 2** (the coverage objective of the entry above, written in this lab on 2026-11-22 03:20).

**What I checked before any run (reading and one self-test, no target touched).**
- Model 1's formulas are correct: `python -m p8.extcomp selftest` (new file `p8/extcomp.py`): criterion (A2) agrees
  with the brute-force table on 1,500 of 1,500 random extensions (199 satisfy their law); its audit-gate fraction
  (D3) is exact (2253007456380413968/318277228574947925647 < 1/120).
- Two elementary facts decide what Model 1 can do here (module docstring). (i) c = 0 always solves C_H c = 0, so the
  cocycle part never helps to satisfy a law. (ii) The base B is a quotient of the extension, so B itself satisfies
  the law; a law with no small nontrivial model forces B trivial, and the family is the linear one
  u·v = Λu + Ωv on F_2^d: a FINITE model. Every hard-tier entry has only trivial finite models (ALPS), so Model 1
  settles no hard-tier entry and no Austin question on the infinite side. Its "countermodels to e" (M ⊨ H, M ⊭ e)
  answer implication questions; the frozen list holds none (every entry asks for a nontrivial model of one law).
  What is left to measure: finite models of ALPS-OPEN laws (a law with one is not Austin).
- Already in the lab: the finite sweep of 2026-11-17 (`runs8/fin/open_all.jsonl`: 407 of 1,702 ALPS-OPEN classes have
  an affine model over Z_n, n ≤ 30, or GF(4), GF(8), GF(9)); the infinite linear channel over the bicyclic and
  polycyclic rings (`p8/linmodel.py`, 2026-11-13: 0 hits on 330 Austin-type laws, and an obstruction: a ring with a
  finite quotient gives no model of a law without finite models).

**Arms (frozen in `p8/extcomp.py` SETTINGS before any target).** M = Model 1's own family, every matrix pair over
F_2, d = 2, 3, 4. C = control, scalars of every field GF(q), q ≤ 256 (the lab's existing family with more fields).
X = the matrix family in odd characteristic (F_3 d ≤ 3, F_5 and F_7 d = 2; not in Model 1's text).
Acceptance: exact integer re-evaluation of the identities and the full table by `p8.finmodel.check_table`
(plus the plain-Python checker when small): "checker-accepted, nontrivial finite model".

**Predictions (written 11:11, before the development run and before any target).**
- P34 (development, 300 ALPS HAS_FINITE_MODEL and 300 TRIVIAL classes off every list, ten public Austin laws):
  M finds a model for 40 to 65 % of the positives, all arms together 60 to 85 %; 0 hits on the TRIVIAL classes and
  on the ten Austin laws in every arm (a hit is a bug).
- P35 (targets, ALPS-OPEN, 1,702 classes). Of the 407 with a model in the old sweep: C finds all 407. Of the 1,295
  without: C finds a model for 150 to 450; M for 5 to 60; M with no model over GF(2), GF(4), GF(8), GF(16) (the part
  that is Model 1's own) for 0 to 5; X beyond C for 0 to 10.
- P36 (controls on targets): 0 hits on a fixed sample of 300 hard-tier entries (a hit contradicts ALPS's certificate:
  alarm) and 0 hits on the 70 order-five entries.
- P37 (Model 2, gates P30 and P31 of the entry above, Qwen3-0.6B on the laptop). P30 holds. P31 (valid mask within
  2 proposals on ≥ 90 % of 500 held-out words): my estimate is 35 % that it holds when the word is written first and
  the mask after it, 75 % when letter and bit alternate; expected value 20 to 70 % in the first format.
- P38 (Model 2, the sampling rule against plain sampling of the same certified rows, same steps): the rule of
  section 7 is not better on held-out valid mass (difference within ± 0.1) and starts more slowly; training on one
  object per word gives a similar first proposal and a lower "both objects within 4".

**Outcome, Model 1 (11:33; every number from `python -m p8.extcomp table` and `python runs8/extcomp/analyze.py` over
`runs8/extcomp/{dev,open,e,hneg}.jsonl`; settings frozen 11:17:14, `runs8/extcomp/settings.json`).**

| set | laws | any arm | C: fields ≤ 256 | M: F_2 matrices, d ≤ 4 | X: odd matrices | matrix model and no field model |
|---|---|---|---|---|---|---|
| development positives (ALPS HAS_FINITE_MODEL) | 300 | 296 | 281 | 106 | 221 | 15 |
| development negatives (TRIVIAL) and ten Austin laws | 310 | 0 | 0 | 0 | 0 | 0 |
| ALPS-OPEN, model in the 2026-11-17 sweep | 407 | 407 | 407 | 37 | 105 | 0 |
| ALPS-OPEN, NO model before | 1,295 | **159** | 156 | 24 | 19 | 3 |
| order-five entries of the frozen list | 70 | 0 | 0 | 0 | 0 | 0 |
| hard-tier entries (fixed sample) | 300 | 0 | 0 | 0 | 0 | 0 |

- P34: negatives 0 (held). Positives: all arms 98.7 % (predicted 60 to 85 %: too low); M 35.3 % (predicted 40 to
  65 %: slightly below).
- P35: C re-finds 407 of 407 (held). New classes with a nontrivial finite model: C 156 (predicted 150 to 450: held,
  at the low end), M 24 (predicted 5 to 60: held), M without any field of characteristic 2: 2 (predicted 0 to 5:
  held), matrices of any characteristic without any field: 3 (O0996 on F_2^3, 8 elements; O0043 on F_2^4 and F_3^2;
  O1029 on F_3^2, 9 elements). 22 of M's 24 are GF(16), a field.
- P36: 0 hits on 300 hard-tier entries and on the 70 order-five entries (held).
- Acceptance: 0 hits refused. Of the stored first models of the 159 new classes, 213 passed the identities and both
  table checkers, 45 the identities and the numpy table checker (table too large for the plain-Python one).
  Label: checker-accepted, not Verified (no Lean file). New to this system; no record check was run.
- Inside the family one structure serves several laws: 21 structures are the first model of 2 or more new classes
  (largest: 8 classes).
- For the lab's 76 ALPS-OPEN classes with an infinite model on record: 5 now have a finite model (3 before); among
  the eleven with clause models, O0920 has one over GF(43), so O0920 is not Austin. O1593 and the other nine have no
  model in any arm (a bounded fact).

**Reading (Model 1).** The mathematics is right and its exact compiler works. For this lab's question it reduces to
finite linear models: it cannot touch the hard tier or the infinite side (0 of 300, as its own structure predicts),
its cocycle and countermodel part has no entry to answer here, and its training rule keeps uncertified samples with
positive weight, which rule A3 forbids. What it gives: a finite-side filter for ALPS-OPEN laws. 159 more classes are
settled as "has a nontrivial finite model, not Austin"; 156 of them by the lab's own affine family with more fields
(control), 3 by the matrix idea. All of it is symbolic; no LoRA took part. Credit: control.

**Prediction P39 (written 11:41, before the runs; the first adapter results of P37 are in: Qwen3-0.6B, word-then-mask
format, 300 steps, memorises the 32 words and has valid mass 0.0065 on held-out words).** Scale trend on the laptop
with the script prepared for the box (`p8/strix_fam.py --loader hf`: plain sampling of the 64 rows, word-then-mask
format, r 32, lr 4e-4, batch 8, three rounds of 20 steps = three quick box rounds, 60 held-out words scored after
each round): held-out bit accuracy after round 3 rises with model size (0.6B 0.50 to 0.70, 1.7B 0.55 to 0.80, 4B 0.60
to 0.90, 8B 0.65 to 0.95); no model reaches mean valid mass 0.5 within the three rounds (my probability that the 8B
does: 20 %). In a long run (300 steps) the largest model that fits reaches valid mass ≥ 0.8 with probability 45 %.

**Outcome, Model 2 (11:47; `python -m p8.covfam table` over `runs8/objective/covfam/`). Stopped early: at 11:43 the
user asked to drop Model 2 and to keep only Model 1's contribution. P39 was not run; the alternating format was not
run.**
- P30 held: per-node rankers reach mean valid mass 2.9e-7 (bound 0.125); retrieval settles 0 of 500 held-out words;
  the tabular sequential control gets a valid mask within 2 proposals on 100 %.
- P31 failed on Qwen3-0.6B in the word-then-mask format (plain sampling, 300 steps): the adapter memorises the 32
  training words (valid at the first proposal on 32 of 32) and has valid mass 0.006 on held-out words, bit accuracy
  0.80, a valid mask within 2 proposals on 1 % of 200 (needed 90 %; below 50 % refutes). One model size, one format,
  one seed.
- P38: the sampling rule of section 7 is worse than plain sampling, not merely no better. Its weights collapse onto
  one row at a time (effective rows 15.5 of 64 at the start, 1.0 to 1.1 from step 60 on); after 300 steps it has
  learned 6 of 32 training words and nothing on held-out words. Training on one object per word memorises too and
  gives valid mass 0.000 on held-out words.

**Lean (11:39 on).** `runs8/extcomp/lean_some.py`: kernel certificates (core Lean, `decide +kernel`, no axioms) for
the finite models of O0996 (8 elements), O0043 (9), O1029 (9) and O0920 (43); sha256 in `runs8/extcomp/lean.jsonl`.
`runs8/extcomp/lean_all.py` is compiling the smallest model of each of the 159 new classes
(`runs8/extcomp/lean_all.jsonl`); counts go into the next entry.

**Box run 11, prepared (user runs it; I do not connect).** The clause channel of run 10 (27B LoRA first, symbolic
arm after it) on the ALPS-OPEN laws that pass the finite-model filter: `runs8/clause/targets_r11.json`, 1,059 laws
(`python -m tools.make_targets_r11`: of 1,225 open laws left on run 10's list, 157 now have a finite model and 9
already have an infinite model on record), installer `strix_audit/run11_clause.sh`, 16 laws per run of about 5.5
minutes with the adapter trained in run 10.
- P40 (written 11:47, before the run): slice 0 accepts 2 to 6 of 16 laws (run 10: 2 of 9 open laws; the laptop
  probe: 24 %); programs written by the LoRA among them: 0 or 1; every accepted program is a single mask.

**Three numbers (rule of 2026-11-17).** LoRA vs best control per unit cost: no new measurement on laws. Gap with vs
without the obstruction: no new measurement. LoRA-only open settlements: 0 (unchanged).