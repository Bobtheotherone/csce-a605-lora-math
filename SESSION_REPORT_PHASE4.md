# Session report — phase 4 (one useful serendipitous discovery by the LoRA proposer)

Status: IN PROGRESS (this file is filled from stored results only; numbers are copied from the files named).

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
(to be filled)

## 4. Ladder: gate4 → confirm4 (pair 1) → replicate (pair 2)
(to be filled)

## 5. Decisions D4 / Y4
(to be filled: protected.phase4.decide4)

## 6. Vetting of the discovery
(to be filled: independent re-check, Lean Tier A, literature/Mathlib, label, usefulness numbers)

## 7. Negative results and limitations
(to be filled)
