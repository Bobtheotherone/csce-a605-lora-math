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

### A10. An exact certificate that a law has a model with two elements (no prover)
- **Statement.** A finite set of rules l -> r over one binary operation in which every rule lowers the size and no
  variable occurs more often in r than in l is terminating. If in addition every critical pair has equal normal
  forms, the set is confluent, and its ground normal forms over two constants are a magma with two distinct
  elements in which every rule holds; a law whose two sides have equal normal forms holds there.
- **Proof status.** Paper; classical (Knuth and Bendix 1970; the critical pair lemma, Huet 1980; Newman 1942).
  Implemented in `p8/kb9.py` (completion in the unit-weight Knuth-Bendix order). Cross-checks: the Lean kernel
  accepts a term model built from the same rules for 28 distinct systems (A12); the judge accepted every exact
  system put to it (22 of 22 ledger entries, 18 of 18 grammar hits).
- **Evidence.** 8,427 laws on record, 1,657 completions end. Of 4,451 solver-accepted laws 473 complete (10.6 %);
  3,896 stop on an equation this order cannot orient and stay solver-accepted.
- **Change to the LoRA.** Only rows with this certificate train the rewrite-system adapter (I7). A proposal is
  accepted or rejected exactly, in milliseconds, before any prover is called.
- **Literature.** Classical. ALPS's own `confluence_cert.py` covers the case of one rule.

### A11. The automatic ledger by normal forms (A6, strengthened)
- **Statement.** An open entry x = T holds in the normal-form model of a completed system as soon as T, or its
  mirror image, has the normal form x under ALL rules of the system. This contains the instance check and is
  strictly wider, because a completion can derive a rule more general than the law it started from (the law
  `x = ((y*z)*(w*w))*(x*(w*(w*w)))` derives `x = (y*(z*z))*(x*(z*(z*z)))`).
- **Proof status.** Paper (A10). Exact computation; kernel replay per entry through A12.
- **Evidence.** 1,657 systems against 4,671 open entries in two minutes: 71 open entries have an exact system. The
  wider check removed a false positive: three entries looked adapter-only under the instance check; systems of the
  random-edit control settle them through derived rules.
- **Change to the LoRA.** Every accepted system of any arm is checked against the whole open list this way; an entry
  counts for the adapter only when no control system settles it.

### A12. Term models written by a program and checked by the kernel
- **Statement.** For a completed system whose rules have variables as right sides: carrier = all binary trees;
  product = value of the first rule whose left side the pair matches, else the node. The proof of the law is found
  by symbolic evaluation, innermost product first: the pair is an instance of a left side, or cannot be one (no
  unifier, or an earlier case assumption forbids it), or becomes one after refining variables (case split, the
  positive branch substitutes the unifier).
- **Proof status.** Lean, per system: `p8/leanmodel9.py` writes the file, the kernel checks it; axioms propext,
  Classical.choice, Quot.sound. No general theorem is claimed: when a branch does not end in the law's left side or
  Lean rejects the file, the system gets no certificate.
- **Evidence.** 22 systems certified by the program (1 to 5 rules, 0 to 54 case splits, 1 to 32 s), among them one
  that was proved by hand before and three with a rule whose right side is not a variable; with the 7 hand-written
  models, 28 distinct systems have a kernel-checked model. Failures: one system where the one-step product is not a
  model under any of four rule priorities (O1616); one two-equation system where a `grind` step fails (H2127); a
  first untargeted pass also stopped on many laws of one family at the limit of 60 case splits (limit now 150, not
  rerun on those).
  `proofs/phase8/LedgerSettled.lean`: 70 open entries with a kernel proof of their Austin statement
  (sha256 3cb5c642182714ba5a0b52ef3d18036b5cceb2e513bcd5938f2826bd1d3bf925).
- **Change to the LoRA.** A system proposed by any arm that settles an open entry gets its kernel replay without a
  hand-written proof (the directive's "step done by hand").

### A13. The adapter that proposes rewrite systems (directive of 04:41)
- **Task.** Input: a law whose own completion does not end, with or without the obstruction (the two shortest
  critical pairs of the failed completion whose normal forms differ). Output: rules. Accepted when the exact
  completion of the proposal (or of the proposal with the law) ends and the law has equal normal forms; every
  acceptance is confirmed by ALPS's judge. Training rows: 4,726 exact-checked (law, system) pairs built as
  instances of 473 exact systems; whole families (131, by instantiation and mirror image) held out.
- **Evidence, standard configuration** (Qwen3-0.6B, 250 steps, 8 proposals, 182 held-out laws, seeds 0/1/2; laws
  settled per 1,000 s of total cost, training included): adapter with obstruction 114 / 107 / 113 laws (176 / 147 /
  207); without 111 / 101 / 105 (173 / 166 / 164); with another law's obstruction 88 / 87 / 84; frozen model with
  three worked examples 3; one-step grammar 173 (490); 8 random generalisation walks 56 / 57 / 65 (137 / 85 / 122);
  random rule sets 1 / 1 / 2; Vampire at 10 s 10 (5.7); Twee at 10 s 0. **The win condition of the directive is not
  met in this configuration: the fixed grammar is ahead by 2.4 to 3.3 times.**
- **Obstruction.** With minus without: +3, +6, +8 laws of 182 (+3.1 points); on the 26 deep laws -1, 0, +2. A wrong
  obstruction costs 20 to 29 laws. The record is read but not needed: every critical pair of a law's completion is
  a consequence of the law, so the record carries no information the law does not carry; what is measured is help
  with computation only. C14.1 is not supported on this channel either.
- **Guesses needed.** First guess 35 % of the laws, two 46 %, four 55 %, eight 62 %.
- **Deep laws** (the ledger and every one-step generalisation fail; 26 laws): adapter 10 / 8 / 8, without
  obstruction 11 / 8 / 6, random walks 5 / 6 / 6, grammar with the judge 3, Vampire 1, Twee 0. Per second with the
  training charged in full to 26 laws the adapter is not ahead of random walks; without the training it is ahead
  about threefold.
- **Lean configuration** (law-only target, 120 steps, 2 proposals, all 921 held-out laws of the fold; sequential
  run on a quiet machine; laws settled per 1,000 s, training included): adapter WITHOUT the obstruction 386 / 405 /
  365 laws in 247 / 279 / 274 s: **1,562 / 1,453 / 1,333**; adapter with the obstruction 430 / 362 / 474 laws:
  1,046 / 879 / 1,243 with the obstruction cost stored at build time (152 s), 1,230 / 1,033 / 1,481 with that cost
  re-timed alone (90.5 s); one-step grammar 897 laws in 883 s: **1,016**; 2 random walks per law 642 / 641 / 612;
  8 random walks 597. **The adapter without the obstruction is ahead of every control on all three seeds (1.31 to
  1.54 times the grammar), also on the subset with at most 60 laws per target. The adapter with the obstruction is
  ahead on two seeds and level or behind on the third.** It settles fewer laws than the grammar (40 % to 51 %
  against 97 %) and is ahead per second because it spends 1.6 exact checks per law against 3.4.
  Caveats: (i) seeds differ by up to 12 points after 120 steps, and with minus without the obstruction is +44, -43,
  +109 laws; (ii) the result depends on the checker's limits, since the grammar's cost is mostly failed candidates
  that run to the 1 s completion limit (see section C for the sensitivity run).
- **Change to the LoRA.** Two guesses, law-only output, exact acceptance, short training; the obstruction is left
  out unless it pays for the completion that produces it.

### A14. Which arm goes first: hit rate over price
- **Statement.** For one law and arms that succeed independently with probabilities p_i at costs c_i, trying the
  arms in decreasing order of p_i / c_i minimises the expected cost up to the first success. T12.3 gives
  E N = 1/q(V) calls for one arm; with prices the quantity to compare across arms is q(V)/c, not q(V).
- **Proof status.** Paper (exchange of two neighbours: a before b is cheaper iff p_a/c_a >= p_b/c_b). Classical.
- **Evidence.** A13: the grammar has the highest hit rate (95 % to 97 %); which arm has the highest ratio depends on
  the configuration and is what the clean run of the lean configuration measures.

### A15. Instances of known systems are almost never deep
- **Finding (measured).** Of 10,803 instances of exact systems (3 to 7 substitution steps, at most 20 leaves) whose
  own completion does not end, 53 (0.5 %) defeat the ledger and every one-step generalisation. One grammar step
  replaces every occurrence of a subterm, and most intermediate generalisations already complete.
- **Consequence.** A held-out test built from instances cannot show an advantage "at depth"; the open list is the
  population where the one-step grammar fails (it settled 17 of 4,617 there).

### A16. Generalising the obstruction (the repair of spec section 4.2 in rewriting terms)
- **Statement.** For a law whose completion does not end, generalise by one step a rule that the failed completion
  derived (a certified consequence of the law); accept the candidate g when the exact completion of {law, g} ends.
  With the law itself as the rule this is the one-step grammar.
- **Proof status.** The acceptance is exact (A10). No claim about how often a candidate exists.
- **Evidence (fixed grammar, no learning).** 26 deep dev laws, 19 examined: 2 settled, both from a derived rule,
  1.8 per 1,000 CPU-seconds. Open laws: law-only pass over all 4,617: 17 settled (3.8 per 1,000 CPU-seconds); full
  version on 131 laws: 1 more (H2127, from a derived rule), 0.48 per 1,000 CPU-seconds.
- **Change to the LoRA (not built).** Name the generalisation of the derived rule directly. This is the one place
  found tonight where the record is needed to state the answer.

### A17. Generator of Austin-type laws with consolidation (a deviation from section 4.2, logged at 04:04)
- **Evidence (one seed, three rounds).** New artifacts without a finite model per 1,000 s of total cost: adapter 68,
  373, 392 against random edits 154, 183, 215. Distinct open entries matched: adapter 31 in 1,753 s, random edits
  33 in 3,272 s. Seeds 1 and 2 were not run.

## B. Certified results on the frozen open list

**By the adapter alone: none.** No open entry is settled only by an adapter-written system.

**73 entries of the frozen open sets (ALPS hard tier and ALPS-open) are settled in some sense. Novelty is NOT
established and not claimed** (`tools/tt_check.py` answers "settled" for every hard-tier entry and does not
discriminate; the Trace-Tree quarantine was not opened).

| source of the system | entries | hard tier | ALPS-open |
|---|---|---|---|
| fixed grammar on non-target laws + automatic ledger (earlier cycles) | 50 | 19 | 31 |
| systems written by BOTH the generator adapter and the random-edit control | 5 | 4 | 1 |
| fixed one-step grammar applied to the open laws, exact checker | 17 | 6 | 11 |
| fixed obstruction grammar (generalised derived rule) | 1 | 1 | 0 |

| trust level | entries |
|---|---|
| KERNEL: Austin statement proved in `proofs/phase8/LedgerSettled.lean` | 70 (29 hard tier, 41 ALPS-open) |
| EXACT only (completion, no prover; judge accepts) | 2: O1616, H2127 |
| SOLVER only (judge) | 1: O0215 |

For a hard-tier entry the kernel statement is "a magma with two distinct elements satisfies the law"; "Austin"
follows only together with ALPS's own result that the entry has no nontrivial finite model.
Level 3 in the sense of the directive (an artifact made for one target settles another open entry): the 50 + 5
entries of the first two rows were settled by artifacts made for non-target laws or for no law at all; the 18
entries of the last two rows were targets of the control that settled them.

**The adapter on the open laws (P16; obstruction arm only, one seed, 4 proposals per law, 4,617 laws).** 11 laws
settled (exact, judge 11 of 11), all of them among the 17 the fixed one-step grammar settles; laws settled by the
adapter and not by the grammar: 0. The 11 accepted systems settle 16 open entries by normal forms; 5 of these are
not the law the system was proposed for (H1102, H2928, O0994 through the system proposed for H1822; H1477, O0958
through that proposed for H3321): Level 3 in the directive's sense, detected automatically, and all 16 are also
settled by systems of the grammar control. **LoRA-only: 0.** The arm without the obstruction and the random-walk
control did not run: the machine went into standby at 07:23 (lid) and was on battery from 08:58, and no job is
started on battery. No cost comparison is claimed for this stage (the recorded check time contains the standby).

## C. Open items of this phase

- **Sensitivity of A13's lean result to the checker's limits: not run** (`p8/tm_fast.ps1`, about 15 minutes on AC
  power). The grammar's cost is mostly failed candidates that run to the 1 s completion limit; with 0.3 s for every
  arm the order of the adapter and the grammar per second may change. Until then the lean result holds for the
  declared limits only.
- Open-law stage: the arm without the obstruction, the random-walk control and seeds 1 and 2 were not run
  (`p8/tm_open.ps1`).
- Seeds 1 and 2 of the cone-cost loss (A4) and of the generator rounds (A17) were not run.
- A proposer for A16 (generalise the derived rule) is not built; the fixed version costs about 32 CPU-seconds per
  open law and has been run on 131 of 4,617.
- The term-model program (A12) fails on two systems (O1616, H2127) and was not rerun on the family that hit the
  old case-split limit.
- The exact checker uses one term order; 3,896 solver-accepted laws stay outside it.
- Public-record check of the 73 entries: only the two papers named in the notebook were consulted.
