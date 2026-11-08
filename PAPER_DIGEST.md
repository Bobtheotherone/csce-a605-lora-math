# Paper digest for the lab (main guide: ../mathematical_discovery_final.pdf, ../work/blueprint.md)

Reload after every compaction: `../work/blueprint.md` (all results), this file, `state.json`, tail of `NOTEBOOK.md`.

## What each lab track tests

| Track | Paper anchor | What is measured here | Status of the claim in the paper |
|---|---|---|---|
| R (repair proposer) | Def. 6.3 (R1–R3), Thm. 6.4 (countermodel pruning), D12.1 (q over candidate actions), **T12.3** (mass ⇒ effort: rank ≤ ⌊1/max_V q⌋, E ln rank ≤ E ℓ_CE), D12.8 ℓ_repair | MLR = mean ln(rank of first certified repair) on held-out clusters; T12.3 bound violations (must be 0) | T12.3 [K]; learning claim = C3-type [C] |
| T (transfer) | **C2** transfer conjecture | same metric on WORD8, never trained on | [C] |
| R counterfactual | **T12.4** PairAcc ≤ ½ + ½·Sens, BothCorrect ≤ Sens; D12.8 ℓ_cf; C3 (Sens > 0 under changed axioms) | Sens / PairAcc / BothCorrect on pairs with the same (P, Q), different axiom, disjoint certified sets | T12.4 [K]; C3 [C] |
| F (paraconsistent) | Def. 5.1, **T5.2** (no explosion, no theorems, monotone, classical restriction); R5.3 (⊨₄ is bookkeeping, acceptance stays classical) | FDE eval/entail accuracy, explosion probes, depth generalisation | T5.2 [K]; learnability [C] |
| F retention | **T11.7** exact retention by activation-null-space LoRA (A U = 0); T11.9 margin certificate; C4 | max \|Δ logit\| on old prompts, old-task metric drift, new-task gain | T11.7 [K]; C4 [C] |
| S (symbolic) | T12.3(b) and any paper equation | GP-discovered bounds/predictors, validity checked exactly on real + adversarial samples, then proved | discovery |

## Exactness of the benchmark
- Families (`protected/families.py`) enumerate complete finite universes: REL3 (512 relations), FUN4 (256 maps),
  GRAPH5 (1024 graphs), ENDO24 (299 maps x↦ax on ℤ/n), WORD8 (256 words, held out). Certified repair sets are
  exhaustive model checks over the stated universe: entailment ⊨_U for that universe only (paper T2.5) — status [E].
- Every certified repair is false at the countermodel (T6.4), checked in `protected/test_protected.py`.

## Constants to remember
- Baselines on search fold B (1979 tasks): random 1.766, zero-shot Qwen3-0.6B 1.795, T6.4 pruning + random 1.171 (= incumbent P0).
- Sharpened form of T12.3(b) used as a test oracle in the S track: rank ≤ 1 + (1 − q(V)) / max_V q (pessimistic ties).
