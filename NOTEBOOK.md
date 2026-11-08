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
