# Phase 8 findings: equations and results for a LoRA inside David's design

Deliverable asked for in `LORA_PHASE_DIRECTIVE.md`. Written by the lab agent on 2026-11-17; every number has its
run, file and clock time in `NOTEBOOK.md`; derivations are in `PHASE8_CONE_CALCULUS.md`.
Proof status: **Lean** = compiled here, no sorry, standard axioms only; **paper** = proved in the note;
**exact** = checked by exact computation; **measured** = a number from a run. Literature status is "new to this
lab" for every item; related known work is named, and nothing here is claimed to be new to mathematics.

## A. Equations and findings

### A1. The repair menu has two certified cones, and the certified set is convex
- **Statement.** In the menu of D6.5 (H_S = forall x not AND S, S a set of diagram literals): sufficiency (R1) is
  inherited by stronger hypotheses, non-vacuity (R2) and nontriviality (R3) by weaker ones with the same witness
  models; the certified set is order-convex; one certified failure decides a whole cone (a countermodel refutes
  every hypothesis it satisfies; a failed R2 or R3 kills every stronger hypothesis). For magma laws under
  instantiation: a model with two elements passes to every instance, a collapse passes to every generalisation.
- **Proof status.** Lean: `proofs/phase8/ConeLemmas.lean` (`certified_convex`, `r1_fail_weaker`,
  `r2_fail_stronger`, `refuter_prunes`, `ng_mono`, `nontrivial_down`, `collapses_up`, `cone_disjoint`).
- **Evidence.** 18,268 stored certified verdicts, 25,486 comparable pairs, 0 violations. In the lattice to depth 3
  above 2,188 non-target laws, 15,108 of 18,839 new nodes (80 %) were labelled by cone inference with no checker
  call.
- **Change to the LoRA.** The search system filters by cones on both sides, so the adapter is trained and scored
  only on what the cones leave open; after a first certified repair, moving to a weaker hypothesis needs one new
  certificate, not three.
- **Literature.** Boundary sets of version spaces (Mitchell 1982); borders of theories (Mannila and Toivonen 1997).
  The paper has the first cone only (T6.4, P6.12).

### A2. E5: the exact effort of search with certified cones
- **Statement.** Menu = poset, V certified, Z certified failures (an up-set), U undecided, proposer q, Q = q(V),
  D_a = q(Z at or below a). Cone search (draws above a checked failure are skipped at no checker cost) has
  `E[calls] = 1 + sum_{a in U} q(a)/(q(a)+Q) + sum_{a in Z} q(a)/(Q+D_a)`. With memory of tried points only, D_a is
  replaced by q(a); with no memory E[calls] = 1/Q (T12.3(a)). Hence 1 <= cones <= points <= 1/Q <= exp(CE).
- **Proof status.** Paper (exponential clocks). Exact: equal to the protocol's recursion as rational numbers on 400
  of 400 random cases. Lean (Mathlib): the chain of inequalities (`proofs/phase8/ConeEffortBounds.lean`:
  `cones_le_points`, `points_le_inv_mass`). The identity itself is not formalised.
- **Evidence.** For four real proposers (frozen model and three adapters) simulated cone searches differ from the
  closed form by at most 0.004 checker calls on average over 128 held-out states.
- **Change to the LoRA.** Effort of a proposer is computed from its menu probabilities in closed form, before any
  search is run; the same formula is the training loss (A4).
- **Literature.** Order of first draws by exponential clocks is classical; T12.3 and the lab's `EffortSharp.lean`
  bound effort by mass. The cone formula was not found in the sources read.

### A3. Productive failures, and what a recorded obstruction is worth
- **Statement.** (i) If the trace F of certified failures is on record, E[calls] drops by exactly
  `sum_{a in cone of F} q(a)/(Q+D_a)`. (ii) `dE/dq(b) = (Q+D_b-q(b))/(Q+D_b)^2 - sum_{a in Z, a>b} q(a)/(Q+D_a)^2`:
  for a minimal failure b this is negative iff the proposer's mass in the cone above b outweighs Q/(Q+q(b))^2;
  then putting mass ON the failure lowers the expected number of checker calls.
- **Proof status.** Paper (from E5).
- **Evidence.** Stored one-step menus, uniform proposer: cones 3.36 calls, points 3.68, none 5.35. Adapters:
  see A4 and A5.
- **Change to the LoRA.** The loss rewards cheap, informative failures and ignores cone-protected ones; plain
  cross-entropy does neither.

### A4. The cone cost as the training loss
- **Statement.** `l(theta; s) = ln( E5(q_theta; s) + eps / q_theta(V(s)) )`: expected checker calls plus eps per draw
  (one budget, D9.1). Computed from certified repairs, certified failures and spent calls only (I7).
- **Evidence (Qwen3-0.6B, 200 steps, seed 0, 32 held-out laws, 96 states with a trace; expected checker calls of
  cone search):** frozen 4.69; plain LoRA with cross-entropy 1.93; certified-mass loss 1.58; cone cost 1.38. Paired,
  bootstrap over laws: cost against cross-entropy -28.9 % [-0.96, -0.26 calls]; cost against mass -13.1 %
  [-0.43, -0.03]. Seeds 1 and 2, the point-memory and no-memory variants of the loss, and Qwen3-1.7B: see section C.
- **Change to the LoRA.** This is the loss.

### A5. C14.1 is a sum of a filter term and a proposer term
- **Statement.** `ln E(q_none; no record) - ln E(q_act; F on record) = I_filter + I_infer`, with I_filter >= 0 given
  in closed form by A3(i) and I_infer the part the adapter adds by reading the failure.
- **Proof status.** Paper.
- **Evidence.** As systems, the actual obstruction beats the same facts without the failure record for every adapter
  (cross-entropy 1.93 against 2.19 calls; mass 1.58 against 1.79; cost 1.38 against 1.51). Behind the same filter
  the gap is zero within noise: on this channel the whole C14.1 effect is the checker's cone filter; the adapters
  do not learn to use the trace.
- **Change to the LoRA.** Report C14.1 in three rows (arms as systems, same filter, point memory). A LoRA claim
  needs I_infer > 0.

### A6. E6: on a monotone chain, effort is cross-entropy plus two, not its exponential
- **Statement.** On a chain of the menu (nested literal sets, or successive generalisations) with certified side a
  down-set and failures an up-set, a proposer that predicts the cut point with cross-entropy h bits finds the
  maximal certified element in at most h + 2 expected checker calls (alphabetic search).
- **Proof status.** Paper (Gilbert and Moore code lengths; one threshold question per code bit). Exact on random
  instances: the bound held on 2,000 of 2,000 chains.
- **Evidence.** Random chains with mismatched predictors: 4.5 calls, against 8.1 for guessing in decreasing
  probability and 17.0 for linear ascent. Not yet run on stored lattices or with an adapter.
- **Change to the LoRA.** Predict how far a repair can be weakened and bisect, in place of enumerating by rank.
- **Literature.** Alphabetic codes (Gilbert and Moore 1959); searching in posets. The use for T12.3 is new to this lab.

### A7. Cover lemma and closure: the empty menu has a certificate
- **Statement.** Every proper generalisation of a law lies above one of its upper covers (a split of one variable's
  occurrences into two blocks, or the fold of a product of two variables that occur nowhere else). If every upper
  cover collapses, no proper generalisation of the law has a nontrivial model.
- **Proof status.** Paper (substitutions factor into elementary ones) plus the Lean cone lemma. Exact: all 37,107
  stored lattice nodes lie above an upper cover of their law.
- **Evidence.** Of 1,485 dev laws without a certified generalisation, 466 (31.4 %) are certified closed with a
  median of 11 covers; 3 gained a certified cover; 1,016 have an undecided cover. My forecast of 70 % was wrong.
- **Change to the LoRA.** The coverage clause of T12.3 becomes a typed, certified verdict; no proposal budget is
  spent on closed laws.

### A8. Level 3: yield is monotone, the ledger carries it
- **Statement.** A certified artifact settles its whole down-cone; yield can only grow under generalisation, so the
  L3-optimal artifacts are the maximal certified ones; the first certified artifact a search finds is distributed
  as q on V, so its expected yield is sum_V q(v) Y(v) / q(V).
- **Proof status.** Paper, from the Lean lemmas.
- **Evidence.** 167 of 284 first-level artifacts settle a dev law they were not made for (mean 8.8 other laws);
  maximal artifacts settle 12.4 (factor 1.40); 88 dev laws whose own saturation never ended are settled by an
  artifact of another law (8 of them in the pool drawn from the open list's population).
- **Change to the LoRA.** Yield weights on certified data and the loss "cost per settled law" (section C).

### A9. Negative results
- Clause-repair channel: the repair is a copy of the failing branch (held-out cross-entropy 0.8 nats per repair);
  the actual-against-none comparison is not informative there; breadth-first CEGIS settles 0 of 2,969 targets.
- Reach: on the 1,485 unsettled dev laws three proposers (cone-cost adapter, plain adapter, frozen model) settle
  none; 98 to 99 % of the adapters' valid proposals are decided by stored verdicts or cones without a checker call.
- `tools.tt_check` returns the same verdict for every entry of an ALPS open set, so novelty against Trace-Tree is
  undetermined for all ALPS entries.

## B. Certified serendipitous discoveries

**By the LoRA: none.**

**By the fixed generalisation grammar plus the automatic ledger check (no LoRA):** 50 entries of the frozen open
sets are substitution instances (of the law or its dual) of certified nontrivial laws found while repairing OTHER,
non-target laws: 19 hard-tier entries and 31 ALPS-OPEN entries, 14 distinct artifacts. Checker: ALPS's construction
judge as reproduced by `p8.saturate8` (Vampire 5.1.0: (A) E |- entry, (B) E plus two distinct elements saturates
under a complete strategy); all 50 accepted, at most 0.11 s. Per entry: artifact, source law and verdicts in
`runs8/cone/ledger_confirmed.json`. Status: checker-accepted by the benchmark's ATP judge; not Lean-verified; open
on the frozen ALPS record; novelty against Trace-Tree undetermined (A9); Twee stops without a proof of collapse on
all 14 artifacts, which is consistent but not an independent certificate. For a hard-tier entry the certificate
means "Austin" only together with ALPS's own result that the entry has no nontrivial finite model.

## C. Open items of this phase

Filled in as the queued runs finish: seeds 1 and 2; the point-memory and no-memory variants of the loss; the
"cost per settled law" loss; the variant in which the cones of the trace are not free (can the adapter learn the
cone lemma from the trace text); law generators with yield weights against random edits; Qwen3-1.7B.
