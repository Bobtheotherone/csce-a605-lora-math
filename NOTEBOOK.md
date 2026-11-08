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
