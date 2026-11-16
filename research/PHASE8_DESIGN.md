# Phase 8 design: the lemma-proposer system in the framework of Rathbun and Mercado-Barbosa

Written 2026-11-13 22:21:40 (system clock, inserted by `runs8/agents/design-doc/stamp_doc.py`) by the agent `design-doc`.
No code is defined here. No LoRA run exists at this time, so this document states **no result**: it fixes
definitions, estimands, controls and labelling rules before the first run.

**Status.** Sections 4 and 5 are a pre-registration *proposal*. They become binding when the integrator commits this
file; the commit hash and commit time are the stamp. No proposer arm may run on the collection C1 (section 4.1) or on
the frozen list before that commit. Until then anything may be amended; afterwards an amendment is a dated entry
appended at the end, never an edit.

**Sources.** Framework labels (`T12.3`, `D6.9`, ...) refer to `handoff/framework/blueprint.md`; `D6.13`, `P6.14`,
`D9.10`, `D9.11` and the conditions (E1)-(E5) of `D9.8` are not written out in blueprint.md, and are used here only as
described in `handoff/framework/lora_discovery_specification.md` sections 5-6 and `mathematical_audit.md` section 6.
Rules `A1`-`A9` and invariants `I1`-`I8` are those of `handoff/INVARIANTS.md` Part A. Every number carries a tag
`[Nxx]` that points to a row of the table in the appendix; each row is a path into
`runs8/agents/design-doc/numbers.json`, written by `runs8/agents/design-doc/collect_numbers.py` from stored non-target
files. `tests8/test_design_doc.py` checks the table against that file. Numbers that do not exist yet are marked
**NOT MEASURED**.

---

## 1. The system in the paper's terms

### 1.1 Objects

| paper | phase 8 | code |
|---|---|---|
| theory, sequent | signature: one binary operation; a law `L` of the form `x = T`; the sequent `{L} |- forall x y, x = y` | `protected/phase5/terms5.py`, `p8/tptp.py` |
| candidate action `a` (D12.1) | one equation `W` (a candidate lemma, called a *cut* once proved) | `p8/chain.py: norm_eq` |
| proposer `q_theta(a | s)` (D12.1) | Qwen3 + LoRA adapter sampled on the prompt `p8step-v1` | `p8/steps8.py`, `p8/arm8.py`, `src/qwen5.py` |
| filter (untrusted) | one Vampire call per *leg* with the conjecture `W1 | ... | Wk | x = y` | `p8/chain.py: legs`, `p8/tptp.py: multi_problem, proved_goal` |
| kernel `K` (I1, T12.2) | the Lean 4.35 kernel on a core-only file that proves ALPS's `Problem.TrivialGoal` | `p8/lean_cert.py`, `p8/arm8.py: certify` |
| model checker `MC` | Austin side only: the clause-model checker plus a Lean proof of `Problem.AustinGoal` (symbolic in phase 8) | `protected/phase6/clause6.py`, `proofs/phase6/` |
| `FirstVerified` (T6.7) | the leg (batched form, section 1.4) | `p8/chain.py: legs` |
| `Disc_B` (D6.13) | one arm run on one law with per-law budget `B` (section 1.5) | `p8/arm8.py: run` |
| certified data `D_t^cert` (D12.1) | lemma sequences of clean Vampire proofs of non-target trivial laws | `runs8/data/proof_rows.json`, `step_rows.json` |
| search system and cost (D9.1) | section 1.7 | `states.json` of a run |

### 1.2 The proposer `q_theta` (D12.1)

- **State.** The search state of a law is `s = (L, cuts proved so far, seconds charged, legs used)`. The proposer sees
  a lossy view of it: the prompt `p8step-v1` shows the law and only the three most recent cuts
  (`p8/steps8.py: prompt`, `known[-3:]`). The prover uses all cuts.
- **Action set.** A sampled line of text over the fixed alphabet (`steps8.ALPHABET`, enforced by masked decoding) is
  mapped by `chain.norm_eq` to an equation or rejected (unparsable, identical sides, variable = variable). The arm
  then drops equations that are larger than `--max-size` (default 45), equal to the law or to a known cut, or repeated
  within the round. The resulting set is a finite grammar in the sense of `D6.1`/`L6.2`: equations over one binary
  operation with bounded size.
- **Law of the proposer.** `q_theta` in every statement below is the *sampling law actually used*: the model's
  next-token distribution at temperature `T`, truncated by top-p 0.95 and by the alphabet mask, cut at the first
  line, pushed forward through `norm_eq` and the arm's filters. It is not the untruncated distribution that the
  training loss scores (threat V15).
- **Settings of the prepared first run** (`p8/queue8.ps1`): model Qwen3-4B, k = 32 [N20] samples per law and round,
  8 [N21] rounds, leg time b = 2 [N22] s per strategy, per-law budget 120 [N23] prover seconds; adapter trained for
  1000 [N24] steps at batch 32 [N25].
- **Soundness does not depend on theta** (`T12.2`, `T8.6`): whatever the adapter proposes, a law is settled only by a
  Lean-accepted proof.

### 1.3 The kernel `K`, the filter, and the two typed channels

- **Trusted acceptor.** `K(pi, {L} |- x = y) = 1` iff the generated file compiles under core Lean 4.35.0 with no
  `sorry`/`admit`/`native_decide` and `#print axioms` within {propext, Classical.choice, Quot.sound} (A2). The
  statement is ALPS's `Problem.TrivialGoal`:
  `forall (M : Type) (op : M -> M -> M), Problem.Law op -> forall a b : M, a = b`.
- **Untrusted parts.** Vampire (both strategies), the proof parser, `proved_goal` (which disjunct was proved),
  and the certificate generator `lean_cert.py` are *not* in the trusted base. A leg acceptance is
  "checker-accepted" (A2), never "verified". An error in any of them can waste budget but cannot produce an
  accepted false claim.
- **Trusted base, complete list.** (i) the Lean kernel; (ii) the map from the law text to the Lean statement
  (today generated by `lean_cert.py`, "ALPS's own format"; it must be compared with the statement that
  `external/ALPS/judge/answer_spec.py` generates, see threat V6); (iii) for a public claim, ALPS's judge as the
  independent acceptor (A7).
- **Ledger status (D5.4, T5.5, I2).** A law is `VERIFIED` (trivial) only through a Lean-accepted file. `solved = True`
  in `states.json` is *not* a ledger promotion. Budget expiry and a stalled search leave the law `UNKNOWN`; they never
  suggest "Austin" (`R5.9`, `T2.5`/I5: "not proved within b by prover P" is a bounded fact).
- **Two typed channels (I4).** For `lambda := (forall x y, x = y)` and corpus `{L}`:
  `TrivialGoal(L)` is `Valid` in the sense of `D6.9` (a kernel proof of `lambda` from `L`), and `AustinGoal(L)` is
  `CertNovel_{L}(lambda)` (a checked model of `L` and not `lambda`; the law has no nontrivial finite model, so the
  model is infinite and is certified by a Lean proof, not by table evaluation). A law without a nontrivial finite
  model has exactly one of the two statuses. Trivial-side lemmas are consequences of `L`; Austin-side clause models are countermodels. They are stored
  in separate typed stores and a trivial-side proof never imports an Austin-side object.
- **Cuts are conservative (`T5.10`, cited in the specification, section 5).** A cut is added as an axiom of later legs
  only after a leg proved it from `L` and earlier cuts. The dependency graph of a chain is the linear order of the
  cuts, hence well founded (`T5.6`, I3). The final Lean file re-derives every cut, so nothing is assumed.

### 1.4 `FirstVerified` (T6.7): what carries over and what does not

`T6.7` is stated for a finite list checked one element at a time, each with its own budget. A phase-8 leg is a
*batched* variant: one prover call receives all remaining candidates of the round as a disjunction, together with
`x = y`, and returns the first disjunct it manages to prove; `chain.legs` repeats this on the remaining candidates
(at most `--sub-legs`, default 6, times per round).

- **Soundness part: carries over.** Every returned element was derived by the prover from `L` and the cuts, and the
  claim counts only after `K` re-checks the whole chain. (`MD.Search.firstVerified_sound` is about the abstract
  checker; here the checker of record is `K`.)
- **Completeness part: does NOT carry over as stated.** The hypothesis of `T6.7`, "the cumulative budget covers all
  preceding checks plus it", is about per-element budgets. In a batched leg the b seconds are shared by all
  disjuncts, and the negated disjunction changes the prover's search. A candidate that a single call would prove
  within b can be missed in the batch, and conversely. The conditional completeness of `T6.7` therefore holds only
  for a sequential variant (one prover call per candidate), which the lab has not built. **NOT MEASURED:** how many
  candidates the batch loses or gains against the sequential variant.
- **Order.** The batch does not return the first candidate in proposal order, so "position <= it" has no meaning for
  a leg. Rank is therefore defined on the sample stream (section 2), not on prover order.

### 1.5 The discovery operator `Disc_B` (D6.13)

Per the specification, `Disc_B` is FirstVerified over the `q_theta`-sorted candidates with the checks
`Valid`, `Nontrivial`, `CertNovel`, and the typed failures `EXHAUSTED_BUDGET` and `NO_CANDIDATE`. In phase 8:

`Disc_B(L; arm, seed)` = run the arm on `L` until one of the following, and return the typed value:

| value | condition in `p8/arm8.py` / `p8/chain.py` | ledger |
|---|---|---|
| `CERT(pi)` | `solved` and `arm8 certify` reports `lean_ok` with standard axioms | `VERIFIED` |
| `CHECKER_ACCEPTED` | `solved` but the Lean file fails or was not built | `UNKNOWN` (A2: checker-accepted only) |
| `EXHAUSTED_BUDGET` | `secs >= budget`, or all `--rounds` used | `UNKNOWN` |
| `NO_CANDIDATE` | `stalled`: `--patience` (default 2) consecutive rounds without a new cut, or a round with no admissible candidate | `UNKNOWN` |

`states.json` stores `solved`, `stalled`, `secs`, `legs`, `tried` and a per-round `history`; the typed value is
derived from them (the code does not write it). The three predicates of `D6.9` for a *cut* `W` proposed on law `L`:

- `Valid(W)`: `W` is a `have` of a Lean-accepted chain for `L`.
- `Nontrivial(W)` with base theory `A0 = {}` (no axioms): `W` is not an identity of the empty theory, i.e. its two
  sides are different terms. `norm_eq` enforces this syntactically. (A finite countermodel always exists for two
  different terms: the subterms plus one sink element. The lab has not written this checker; the syntactic test is
  exact for `A0 = {}`.)
- `CertNovel_K(W)` for a corpus `K` that contains `L`: **impossible by construction when `L` is trivial**, because
  a trivial law has only one-element models and every equation holds there. Semantic novelty relative to the law
  is degenerate on the trivial channel. Section 5 therefore uses the budget-indexed predicate of `D6.9`,
  `Triv_{A0}(lambda) := A0 |-_B lambda`, with the budget and the prover written out, and records it as a bounded
  fact (I5).

### 1.6 Training terms of `D12.8`: used and not used

One loss is implemented (`p8/lora8.py`): token-mean cross-entropy on the target tokens of the rows in
`runs8/data/step_rows.json`.

| term | status in phase 8 | detail |
|---|---|---|
| `l_step` | **used** | row = (law, up to three thinned earlier lemmas) -> a later lemma of a clean Vampire proof of that law. 16366 [N02] rows on 2812 [N01] laws; 1956 [N04] held-out rows on 329 [N03] laws. |
| `l_law` | **used only in a degenerate form** | the action is an equation of the grammar, so the same rows are (trace, certified law) pairs with an *empty obstruction component*: the prompt carries no failure trace (no failed legs, no saturation statistics). The obstruction-conditioned `l_law` of `D12.8` is not implemented. |
| `l_refute` | not used | the Austin side is symbolic in phase 8 (phase 7 trained a clause-program adapter; it is not part of this system). |
| `l_repair` | not used | no repair grammar `NG` (`D6.5`) in this domain. |
| `l_cf` | not used | no counterfactual pairs are built; hence no `PairAcc`/`Sens` statement (`T12.4`) can be made. |
| `l_route` | not used | one adapter, no bank and no router (`D11.1`); the parameter-matched controls of `T11.3` do not apply. |
| `l_transfer` | not used | |
| `l_ret` | not used | no retention constraint; phase 7's retention results were null (INVARIANTS B3). |
| `l_res` | not used in the loss | resources enter only as budget caps of the search. |
| RL objective `J` | not used | no REINFORCE; `P12.9` is not invoked. |

**Certification status of the training targets (I7, A3).** Every target is an equation that Vampire derived from a
non-target law in a proof it completed: 3141 [N05] laws, 31931 [N06] lemmas (the final `x = y` included); the firewall
assertion is recorded in `runs8/data/step_rows_info.json`, and the stored hashes match the files [N07][N08]. The
targets are *checker-accepted*. Kernel acceptance of these proofs is established only for the samples the notebook
reports ("40 of 40 non-target trivial laws compile", "11 of 11 solved chains", entries of 2026-11-13 17:11:16 and
17:27:26). **NOT DONE:** compiling all 3141 proofs with Lean, which is what `D12.1` ("steps of kernel-accepted
trajectories") strictly requires.

**Self-generated data (expert iteration).** Chains that an arm finds on non-target laws may be added to the rows once
Lean accepts them (A3). This is the loop of `D12.1`. It is not implemented. If improvement across rounds is ever
claimed, the rounds and gates are fixed first (`D12.6`, `P12.7`).

### 1.7 Search system and cost (`D9.1`)

For an arm `a`, a law `i` and a seed `xi`: the policy is the proposal law, the transition is `chain.legs`, `Acc` is
"Lean accepts the chain", `Halt` is a typed failure of section 1.5. The cost `c_t` of a step is the sum of

1. the law's share of the GPU seconds of the round (`gen_secs` of `texts_r<k>.json`, divided equally among the laws
   that were live in that round),
2. the prover seconds of its legs as `tptp.prove_many` charges them (summed over the strategies),
3. the Lean seconds of its certificate.

`tau = sum of c_t up to acceptance`, `Y_B = 1[tau <= B]`, `C_B = min(tau, B)` (`D9.1`, `P9.2`). Setup consumption
`D` is defined in section 3.

**Defect to fix before any claim (I6).** `arm8.run` accumulates `gpu_secs` in a local variable that is never written,
and its budget test `s["secs"] < a.budget` counts prover seconds only; Lean seconds are not recorded per law. The
GPU share can be reconstructed afterwards from `gen_secs` and the per-round `history`, so no stored run is lost, but
the budget cap of a model arm is currently looser than that of a symbolic arm by its GPU time. Patch: add
`s["gpu_secs"] += gen_secs / len(live)` per round, test `s["secs"] + s["gpu_secs"]` against the budget, and store the
Lean seconds in `lean_report.json`.

---

## 2. `T12.3` for lemma chains

### 2.1 Definitions (fixed here)

Let `s` be a proposer state and `q(. | s)` the sampling law of section 1.2. All "valid sets" below are *bounded*
facts: they depend on the prover build, the strategies, the leg time b and the machine load (I5).

- `V_step(s)`: admissible equations `W` that a leg proves from `L` and the cuts of `s` within b. Hitting `V_step`
  yields a cut.
- `V_close(s)`: those `W` in `V_step(s)` after which `x = y` is proved from `L`, the cuts of `s` and `W` by legs that
  receive no further proposals, within the remaining budget. Hitting `V_close` settles the law.
- `V_chain(L)`: finite sequences `(W_1, ..., W_m)` with `W_j` in `V_step(s_{j-1})` and `W_m` in `V_close(s_{m-1})`.
  `m = 0` means the prover closes the law alone.

**Rank** (the paper's `rank`), per law and arm, read from `texts_r<k>.json` in stored order:
- `r_first`: 1-based index, in the stream of raw samples of the law, of the first sample that became a cut;
- `r_close`: number of raw samples drawn up to the end of the round in which the law was settled (a multiple of k);
- both are infinite when the event does not happen within the budget.

**Effort** is `tau` of section 1.7, in budget seconds. The paper's "cost <= c_max * rank" becomes
`tau <= ceil(r_close / k) * c_round`, with `c_round <= g_k + 24.0` [N26] budget seconds, where 24.0 = 2 strategies x
6 sub-legs x b and `g_k` is the GPU time of k samples for one law (**NOT MEASURED** for Qwen3-4B; the only stored
figure is the smoke run with Qwen3-0.6B on 6 [N28] laws at k = 16 [N29]: 5.2 [N56] s for the second round; the
first round, 14.2 [N27] s, includes loading the model, because `arm8.run` starts its clock before the load). A law
receives at most 256 [N30] samples in the prepared run.

### 2.2 What the theorem gives

- **(a) One state.** Within a round the k samples are i.i.d. given `s`. The number of samples to the first element
  of a valid set `V` is geometric with mean `1 / q(V | s)`, and `1 / q(V | s) <= exp(CE(theta; s, a*))` for every
  `a*` in `V` (`T12.3(a)`).
- **(b), (c) Chains.** Take the composite action `c = (W_1, ..., W_m)` with `q(c | L) = prod_j q(W_j | s_{j-1})`.
  Under decreasing-probability enumeration of chains the first element of `V_chain(L)` has rank at most
  `floor(1 / max_{c in V_chain} q(c | L))`, and `E ln rank <= E sum_j CE(theta; s_{j-1}, W_j*)`: the *chain
  cross-entropy* (sum over the cuts of a valid chain) bounds the mean log rank (`T12.3(b),(c)`; sharpened by the
  lab's `EffortSharp.lean`: `rank <= 1 + (1 - q(V)) / max_V q`).
- **Scope.** (i) The implemented search is not that enumeration: it samples in rounds and keeps every proved cut
  (no backtracking, which is sound by `T5.10`). So (b),(c) bound an idealised search; (a) applies to the
  implemented one, state by state. (ii) The bound is vacuous on a state whose valid set is empty (specification,
  section 5). On the development set this is the normal case for a law that is in fact Austin: no chain exists.
  (iii) Depth: the stored clean proofs contain a median of 6 [N09] lemmas per law (90th percentile 21 [N10],
  maximum 72 [N11]); 844 [N12] of the 3141 laws have at most three. These are the prover's own inference steps, not
  the number of cuts a chain needs, which is **NOT MEASURED** on laws the prover fails on.

### 2.3 The prediction that can fail

`T12.3` is a theorem and cannot fail. What can fail is the hypothesis that connects training to the valid set that
matters. Training lowers the cross-entropy towards `a*` = "a lemma of a proof that plain Vampire already finds within
5 s". The claim of phase 8 needs mass on `V_close` for laws that plain Vampire does **not** settle. Three
observable statements, in increasing strength, each evaluated on C1 (section 4.1):

- **H-A (mass on certified targets).** Held-out token cross-entropy on the 1956 [N04] held-out rows is lower for the
  adapter than for the base model. Precondition only; it says nothing about search.
- **H-B (mass on `V_step`).** The mean of `ln r_first` (censored at the sample cap) is lower for the LoRA arm than
  for the untrained model and for random equations.
- **H-C (mass on `V_close`).** `E Y_B` is higher for the LoRA arm than for every control of section 4.3.

**The failure this design is built to detect is "H-B holds and H-C fails":** the adapter has learned what the
prover derives anyway (cuts are accepted at a high rate) but its cuts do not make any new law provable, so the set
of settled laws equals that of the saturation-lemma and plain-prover arms. In that case `T12.3` was applied to
`V_step` while the discovery needed `V_close`, and the result is reported as negative with the same prominence
(A7). A second, independent failure is **collapse**: INVARIANTS B3 records 4.2 distinct programs out of 256 samples
after fine-tuning in phase 7; an adapter that concentrates on a few candidates outside `V_close` has rank infinity
whatever its loss. The number of distinct admissible candidates per law and round (`distinct_valid` in `history`)
is therefore reported next to every rank.

---

## 3. Break-even (`T9.3`)

`E[C0_N - Clambda_N] = N (mu_0 - mu_lambda) - D_lambda`; amortised training pays iff `mu_0 > mu_lambda` and
`N > D_lambda / (mu_0 - mu_lambda)`. Status K+P+H: the hypothesis is `mu_0 > mu_lambda`.

**Terms in phase 8.** `mu_a = E C_B` of arm `a` per law in budget seconds (section 1.7); `mu_0` is the best control
at equal budget. `D_lambda = D_data + D_train`:

| component | value | source |
|---|---|---|
| `D_data`: prover seconds of the clean proof pass that produced the training material | 840.9 [N13] s over 6306 [N14] prover runs (6252 [N15] proofs) | `runs8/data/prove_clean_t5.jsonl` |
| `D_data`, earlier pass `prove_t10.jsonl` | **NOT COUNTED** (file not read by this agent); it adds to `D` | |
| `D_train`: GPU seconds of the Qwen3-4B adapter, 1000 steps | **NOT MEASURED** | to be read from the training log of `p8.lora8` |
| proxy only: Qwen3-8B clause adapter, 300 steps, phase 7 | 1,989.1 s | notebook 2026-11-12 13:17:27 [N31] |
| proxy only: Qwen3-0.6B smoke, 50 steps | 90 s | notebook 2026-11-13 17:27:26 [N32] |
| `mu_0`, `mu_lambda` of the chain arms | **NOT MEASURED** (no arm has run) | |

**What the stored numbers already fix.**

1. *The plain prover is cheap where it succeeds and gains almost nothing from time.* On the 244 [N16] development
   laws with ids below L0300, Vampire's portfolio mode proves 31 [N17] within 3 s (median 0.03 [N18] s) and 1 [N19]
   more within 20 s. So on about 12.7 % of the laws (0.127 [N33]) no proposer can save anything: a model round costs
   more than the whole proof. All of a possible saving comes from laws on which the control spends its full budget
   and fails.
2. *Therefore the break-even is a statement about one unknown, the share `p` of laws that only the LoRA arm
   settles.* The saving per such law is at most `B`; on every other law the LoRA arm saves nothing or loses. With
   `B = 120` [N23] s the campaign must satisfy `p >= D_lambda / (N B)` at the very least:

   | `D_lambda` assumed | N = 194 (C1) | N = 438 (all dev) | N = 4027 (ALPS hard tier, INVARIANTS B2) |
   |---|---|---|---|
   | 840.9 s (data only) | p >= 0.03612 [N34] | p >= 0.016 [N35] | p >= 0.00174 [N36] |
   | 2830.0 s (data + the 8B proxy) | p >= 0.12156 [N37] | p >= 0.05384 [N38] | p >= 0.00586 [N39] |

   These are *necessary* shares under the most favourable assumption (each LoRA-only law saves the full budget, and
   the LoRA arm costs nothing extra elsewhere). The true thresholds are higher. With `D_lambda = 2830.0` s and a
   saving of at most B per law, `T9.3` cannot be met by fewer than 24 [N40] laws.
3. *Reading.* On the frozen list the training cost is small against the campaign (a share below one percent
   suffices in the favourable case); on C1 it is not (about 12 %). So `T9.3` is expected to be decided on C1 by `p`
   alone, and the honest prior from phases 3-7 (INVARIANTS B3) is `p = 0`.

**The prediction that can fail:** `mu_0 > mu_lambda`. If the LoRA arm settles no law that the best control misses,
then `mu_lambda >= mu_0` (it pays for generation on every law) and there is no break-even for any N.

---

## 4. Estimands and controls, fixed in advance

### 4.1 Collections

- **C0 (development).** The 244 [N16] laws of `runs8/sets/dev.json` with ids below L0300 (file sha256 [N41]).
  Everything may be tuned on C0: prompt, k, b, rounds, checkpoint choice, control settings.
- **C1 (Q1, untouched).** The 194 [N42] laws of the same file with ids from L0300 up. No proposer arm has run on
  them (the only stored arm run is the 6-law smoke run, which uses the first laws of the file). They were processed
  by the plain-prover probe (`p8/probe_triv.py`); that is a control, and the choice of the two clean strategies was
  made with those probe results in view (disclosed, threat V18). C1 is run **once** per arm, after C0 work is frozen.
- **C2 (Q2, the frozen list).** `research/hunt_open_list.json`, sha256 as in `p8/common.py: OPEN_LIST_SHA` and in
  the notebook entry of 2026-11-12 11:06:36 [N43]. This agent has not opened it.
- Laws of the training rows and C2 are disjoint by duality class (`steps8.cmd_rows` asserts the firewall). **C0 is
  NOT disjoint from the training rows:** 7 of the 244 C0 laws have the duality class of a training law, 3 of them
  with the same text, and 14 C0 laws have a trivial training law as a substitution instance (so they are settled by
  retrieval of that law plus one instantiation); all 14 are also proved by the plain prover
  (`runs8/agents/design-doc/c0_overlap.json`; `runs8/agents/redteam/rerun_20261116/leak_result.json`, keys
  `dev_class_in_training`, `dev_laws_with_a_TRIVIAL_training_law_as_instance`). Amendment A1 (2026-11-16) fixes the
  consequence for C1 (section 8).

"Known answers" (A7, Q1): the laws of C1 are non-target, and success is defined by a kernel certificate, so no
label is needed in advance. Their true status (trivial or Austin) is unknown for most; an arm can only score on
the trivial ones.

### 4.2 The budget unit (I6)

One **budget second** = one second of one prover process, or one second of GPU wall time, or one second of one Lean
process. The three are added at the rate 1 : 1 : 1 (a convention, fixed here; the three components are also
reported separately). Each second is charged once:

- per law (`tau`): GPU share of generation, prover seconds of all legs including failed ones and cross-application
  legs (section 5), Lean seconds;
- per campaign (`D`): prover seconds that produced the training material, GPU seconds of training (all steps run,
  including discarded checkpoints and restarts), and the construction cost of the retrieval index and of the cut
  library for those arms.

**Equal budget** for a control means the per-law cap `B_eq = B + D_lambda / N`, where N is the size of the
collection the comparison is made on: the LoRA's setup cost is handed to the control as search time (A7,
"counting the LoRA's training cost"). **Ten times** means `10 * B_eq`. `B = 120` [N23] budget seconds unless
amended before the C1 run. Wall-clock limits make the unit load-dependent (threat V3).

### 4.3 Arms

Every proposer arm uses the same `chain.legs` call, the same strategies, b, `--sub-legs`, size filter, rounds and
patience; only the proposal law differs. This is the comparability condition this design imposes (it is meant to
implement (E1)-(E5) of `D9.8`, whose text was not available to this agent).

| arm | proposal law | information set | exists in code (as read 2026-11-13) |
|---|---|---|---|
| **L1** LoRA | Qwen3-4B + adapter, prompt `p8step-v1`, k per round | law, last three cuts, adapter weights | `arm8 run --adapter` |
| **L0** untrained base | the same model, prompt and sampler, no adapter | law, last three cuts | `arm8 run` without `--adapter` |
| **Srand** random small equations | uniform random equations, at most 3 operations per side, 3 variables | none | `arm8 run --symbolic rand` |
| **Ssat** saturation-lemma restart | the positive unit equations the prover itself derives from the law (and cuts) in a short saturation, smallest first, k per round, then restart with them as cuts | law, prover derivations | not in `arm8.py` |
| **Sret** retrieval | lemmas of the nearest training laws (canonical distance), proposed as text, k per round | law, training rows | not in `arm8.py` |
| **Slib** static cut library | one fixed list: the most frequent canonical lemmas of the training proofs, the same for every law, in frequency order | training rows | not in `arm8.py` |
| **P1** plain provers, equal budget | no proposals: Vampire `--mode casc`, and each clean strategy, each with the full `B_eq` | law | `p8/probe_triv.py` (casc tiers) |
| **P10** plain provers, ten times | as P1 with `10 * B_eq` | law | same |

- A law counts as settled by P1 or P10 if *any* of its provers settles it; each prover gets the full cap. The plain
  arms thus receive up to three times their nominal budget. This bias is against the LoRA arm, on purpose.
- Arms with randomness (L1, L0, Srand) run with seeds 0, 1, 2. For L1 the primary result is seed 0. A control
  counts as settling a law if any of its seeds does.
- A7 names three mandatory controls: the untrained base model (L0), the best symbolic or enumerative search (the
  best of Srand, Ssat, Slib, P1), and retrieval of the training programs (Sret).
- Three arms are not in `arm8.py` as this agent read it; other agents of this push are building controls. Their
  exact proposal laws must be written into this table (as an amendment before the stamp) once they exist.

### 4.4 Q1: held-out non-target laws

- **Unit:** a law of C1. **Outcome per arm:** `Y = 1` iff `Disc_B` returns `CERT` within the arm's cap
  (`B` for L1, `B_eq` for equal-budget controls, `10 * B_eq` for P10 and for the symbolic arms at ten times).
- **Primary estimand:** `Delta_1 = min over the seven controls c of E[Y_L1 - Y_c]` (paired on laws).
- **Pre-stated margin and decision rule.** For each control c let `a_c` = laws settled by L1 and not by c, and
  `b_c` = laws settled by c and not by L1. Q1 **passes** iff for every one of the 7 [N44] controls the exact
  one-sided sign test on the discordant laws rejects at level 0.05 / 7 = 0.007143 [N45]. Minimal `a_c`:

  | `b_c` | 0 | 1 | 2 | 3 |
  |---|---|---|---|---|
  | `a_c` at least | 8 [N46] | 10 [N47] | 12 [N48] | 14 [N49] |

  Q1 **fails** otherwise. There is no third outcome and the bar is not lowered afterwards (A7).
- **Reported next to it (I8, `T10.1`, `C10.2`):** the simultaneous one-sided Hoeffding lower bound for each paired
  difference. With n = 194 and 7 comparisons its half-width is 0.2257 [N50]: a positive bound needs a net advantage
  of at least 44 [N51] laws over a control. This is stated in advance so that a negative Hoeffding bound next to a
  passed sign test is not read as a contradiction: the collection is too small for `T10.1` at small effects
  (`P10.4`: 989 [N52] laws would be needed for a half-width of 0.10).
- **Secondary, descriptive only:** `E C_B` per arm (for section 3), `ln r_first`, `r_close`, distinct candidates per
  round, cuts per settled law, the share of settled laws with zero cuts.
- **Cost of the plain arms on C1:** 6.47 [N53] prover hours at B = 120 for one prover, 64.67 [N54] at ten times,
  before the `D_lambda / N` term.
- **Adaptivity (`P10.6`).** Nothing is selected on C1. If a bug forces a second C1 run of an arm, both runs are
  reported.

### 4.5 Q2: the frozen list

- **Unit:** an entry of C2 that is open under A7 on the day of the claim.
- **Estimand:** the number of such entries with a Lean-accepted certificate (`TrivialGoal` or `AustinGoal`) that
  is **LoRA-made** in the sense of section 4.6. Q2 passes iff this number is at least 1.
- **Controls** are specified by sections 4.2-4.3 and run on every candidate entry "once a candidate exists" (A7).
  Independently, P1 at equal budget and the symbolic clause sweep (`p8/sweep8.py`, already a control arm) are run on
  the whole list, because control discoveries are reported with equal prominence.
- **Before a hit is reported (A7):** the Trace-Tree status check (order-five entries), ALPS's judge as independent
  acceptor, and the label "lab checker + ALPS judge accepted" or "lab checker accepted; ALPS judge did not certify".
- **Wording:** "new to this system" until the record check of that day; never "new to mathematics" before it.

### 4.6 The operational rule for the label "LoRA-made" (A7)

A certified settlement of a law `B*` by arm L1 with chain `(W_1, ..., W_m)` is **LoRA-made** iff all hold:

1. **Produced by the adapter (provenance, A5).** `prov.json` names the adapter and its sha256; for every cut `W_j`
   the raw text is in a `texts_r<k>.json` of an L1 run whose `written` time precedes the leg file that proved it.
   `m >= 1`.
2. **The cuts carry the proof (`D8.7`, `P8.8`).** `Dep = 1`: at least one LoRA-proposed cut occurs in the
   un-normalised Lean proof of the final link, directly or through later cuts (read from the refutation core of the
   closing leg). A settlement with `m = 0`, or with `Dep = 0`, is credited to the prover.
3. **Necessity at matched budget.** With the LoRA-proposed cuts removed, the same legs with the same b do not prove
   `x = y` (a bounded fact; it is what P1 and Srand test from two sides).
4. **No matched control** (L0, Srand, Ssat, Sret, Slib, P1; any seed) settles `B*` within `B_eq`.
5. **No classical or symbolic arm at ten times** (P10; Srand, Ssat, Slib at `10 * B_eq`) settles `B*`.

If 1-3 hold and 4 or 5 fails, the credit is **shared** (or goes to the control when it is cheaper), reported with
equal prominence. If 1, 2 or 3 fails, the result is not a LoRA result at all. Human-written machinery is credited
next to every result (A1): the prompt `p8step-v1`, the chain driver, the two prover strategies, Vampire, the
certificate generator.

---

## 5. What counts as serendipitous (`D6.9`, level L3; A6)

`D6.9`: L1 = reproduction; L2 = certified derivation of a withheld `lambda` with `CertNovel` relative to the
supplied corpus; L3 = L2 and `lambda` not specified in advance and `Nontrivial` and `LCB(utility) > 0`.

**The object.** The entry to be settled is specified in advance (it is on the frozen list), so "the law is
trivial" can never be the unspecified object. The unspecified object is the **cut**: an equation `W` that no human,
prompt, library or control named, certified as a consequence of the law, whose utility is that an open entry
becomes settled.

**Levels in phase 8.**
- **L1:** a certificate for a law that the plain prover also settles within `B_eq`, or whose chain has `Dep = 0`.
- **L2:** a Lean-certified chain for a law that was withheld from the training rows (C1, or a frozen-list entry
  that is not open), with at least one cut that passes S2 and S3 below. `CertNovel` is read in the budgeted form of
  section 1.5, because its semantic form is degenerate for trivial laws.
- **L3:** L2 on an entry that is open under A7, plus S4.

**The predicate, fixed here.** A cut `W` on an entry `B*` is a serendipitous discovery iff:

- **S1 certified.** `W` is a `have` of a Lean-accepted file for `B*` with standard axioms; ALPS's judge accepts the
  file (A7).
- **S2 nontrivial.** (a) `W` is not an identity of the empty theory; (b) budgeted: the plain provers do not prove
  `x = y` from `B*` within `10 * B_eq` (recorded as "not proved within ... by ...", I5); (c) `W` is not itself
  `x = y` or a renaming of the law.
- **S3 not specified in advance.** The canonical form of `W` (variables renamed in order of first occurrence, the
  two orientations identified; duality is *not* identified, because the dual of a consequence is in general not a
  consequence of the same law) is in none of: the prompt of that round; the targets and "Derived" lines of
  `runs8/data/step_rows.json`; the library of Slib; the proposals of Ssat, Sret, Srand and L0 for `B*` at equal
  budget; any text written by a human or an agent for `B*` (A1). The membership test is run by a script on stored
  files and its output is stored with the hit.
- **S4 useful.** `Dep = 1` and necessity (4.6, items 2 and 3), and `B*` is open on the day (A7). The utility is the
  number of open entries whose certified settlement depends on `W`. It is a count of certified events, not a
  sample mean: its lower bound equals the count, and the uncertainty lies in the record check, which is dated.
- **S5 LoRA-made** (4.6), for the label; a serendipitous hit of a control arm is reported with equal prominence
  under the control's name.

**Transfer of a cut from law A to law B (the serendipity channel proper, A6).** Every Lean-certified cut of any law
is offered automatically, as a candidate, to every entry of the frozen list, not only to the entry it was proposed
for. A *transfer* is a hit in which `W` was sampled on a prompt for law A (provenance: the text file of A's round)
and the settled entry is `B* != A`. In the paper's terms this is transfer by search guidance with causal use
(`D7.5`, `Dep = 1`); `P7.6` warns that none of the weaker kinds implies it, so S4 is required. Since both laws are
trivial, `W` is semantically a consequence of both; the content of the transfer is that the prover reaches `W` from
`B*` within b *and* `W` then closes `B*`. Cross-application legs are part of the arm's search system: their prover
seconds are charged to the entry they run on, and the control arms get the same channel (their own cuts are
cross-applied in the same way). The cost is one leg per (entry, batch of cuts); it is **NOT MEASURED** and must be
capped before the run. No driver for this channel exists in `p8/` as this agent read it.

**What is not serendipity:** a settlement by the prover alone (`m = 0`); a cut that the saturation arm also
produces at equal budget; a cut found in the training targets (that is retrieval); a hit on an entry that turns out
to be settled in a public record.

---

## 6. Threats to validity, and the check for each

| # | threat | check |
|---|---|---|
| V1 | Target or near-target laws in the training rows or prompt (A1, A3). | `steps8.cmd_rows` firewall assertion on duality classes; `tools/check_invariants.py`; re-assert that no law of `dev.json` or of the frozen list has its class key in `step_rows.json`; stratify every hit by canonical distance to the nearest training law; Sret arm. |
| V2 | The base model remembers the answer. | L0 arm (same prompt, no adapter); A7 record check on the day. The release date of the Qwen3-4B checkpoint in use is not recorded in the files this agent read (INVARIANTS B2 records it for Qwen3-8B only); it must be written to `prov.json` and compared with the dates of the public records. |
| V3 | Time limits depend on machine load, so arms run at different times face different provers. | Run L1 and its controls interleaved on the same machine state; record load; replicate seeds; P10 absorbs small timing effects; a hit must be re-proved by a fresh leg before it is reported. Instruction limits instead of time limits: **untested** under WSL2. |
| V4 | The disjunctive conjecture changes the prover's search even when no candidate matters ("zero-cut" or irrelevant-cut solves). | Rule 4.6 items 2-3 (`Dep`, necessity); Srand arm (same number of disjuncts, no information). |
| V5 | `proved_goal` names the wrong disjunct, so a non-lemma becomes an axiom of later legs. | `Y` is defined by Lean acceptance, never by `solved`; report `solved` minus `lean_ok` per arm. |
| V6 | The Lean statement is not ALPS's statement for that law. | Generate the statement with ALPS's `answer_spec.py` and compare text; run ALPS's judge on every claimed hit. |
| V7 | The law is Austin, so no chain exists. | Costs budget only; cannot create a false positive (`T12.2`). Reported as `UNKNOWN`, never as evidence for Austin (I2, I5). |
| V8 | Adaptivity on the evaluation data (`P10.6`). | C0/C1 split of section 4.1; one C1 run per arm; this file committed before any C1 run. |
| V9 | Unequal budgets: GPU time uncharged (section 1.7), training cost ignored, parallel strategies. | Section 4.2; the patch of section 1.7; `B_eq` includes `D_lambda / N`; prover seconds summed over strategies. |
| V10 | Diversity collapse after fine-tuning (INVARIANTS B3). | Report distinct admissible candidates per law and round for L1 and L0; H-B/H-C of section 2.3. |
| V11 | The entry is not open (A7; phase 6 lost six claims this way). | The five-source record check on the day; Trace-Tree status check; ALPS repository state after 2026-08-16. |
| V12 | The cut is in the training data or the library, so the hit is retrieval. | S3 membership script; Sret and Slib arms. |
| V13 | Candidate identity: `arm8` deduplicates on printed text, so renamings count as distinct. | Wastes budget, cannot be unsound. Novelty tests (S3) use the canonical form defined there, not the printed text. |
| V14 | Seed luck. | Seeds 0-2 for random arms; a control wins with any seed; L1's primary seed is fixed in advance. |
| V15 | The loss scores the untruncated distribution, the sampler uses top-p 0.95. | `T12.3` statements use measured ranks and empirical acceptance rates, not the loss; the loss enters only H-A. |
| V16 | Checkpoint or hyperparameter selection on evaluation laws. | Selection on C0 only; the selected checkpoint's sha256 written to `prov.json` before the C1 run. |
| V17 | Human-written machinery mistaken for the LoRA's contribution (A1). | Credit list of section 4.6; Ssat and P1 measure what the machinery does without a proposer. |
| V18 | The clean strategies and b were chosen with plain-prover results on all 438 development laws in view, C1 included. | Disclosed. It affects the prover side shared by all arms, not the proposer; P1 also runs portfolio mode, which was not tuned. |
| V19 | Training targets are prover-accepted, not kernel-accepted (section 1.6). | Compile all 3141 proofs with Lean before a claim that cites `D12.1`/I7; until then the wording is "checker-accepted training targets". |
| V20 | The batched leg is not `FirstVerified` (section 1.4). | No completeness claim is made; an ablation with one call per candidate on C0 measures the difference. |

---

## 7. Not measured, not built, not decided

- No LoRA adapter for the lemma proposer exists; no arm has run except the 6-law smoke run with Qwen3-0.6B
  (0 [N55] laws settled; it is a script test, not evidence).
- NOT MEASURED: `D_train` (Qwen3-4B), `g_k`, `mu` of any chain arm, Lean seconds per chain certificate at scale,
  batch-versus-sequential leg loss, cost of the cross-application channel, the number of cuts needed on laws the
  prover fails on.
- NOT BUILT (as read in `p8/arm8.py`): arms Ssat, Sret, Slib as arms with provenance; typed `Disc_B` outcomes in
  `states.json`; per-law GPU and Lean seconds; the S3 membership script; the `Dep`/necessity script; the
  cross-application driver.
- NOT DECIDED by this document, to be fixed by amendment before the stamp: the exact proposal laws of Ssat, Sret,
  Slib; the cap of the cross-application channel; whether `B` stays at 120.

---

## 8. Amendments of 2026-11-16 (takeover review, before the stamp)

Written by the agent that took over this deliverable (attribution bundle). The file is not committed yet, so these
amendments are still part of the proposal; each one is numbered so that the integrator can accept or reject it.
Sources are named next to every number; no number below is typed from memory.

- **A1. C0 overlaps the training rows; C1 is defined by exclusion, before it is read.** A key-only check on C0
  found 7 laws whose duality class is a training law's class (3 with the same text) and 14 laws that have a trivial
  training law as a substitution instance (`runs8/agents/design-doc/c0_overlap.json`;
  `runs8/agents/redteam/rerun_20261116/leak_result.json`). With the retrieval index restricted to the training split,
  8 C0 laws have such an instance law (`runs8/agents/controls/instance_check.json`). Therefore: **C1 := the laws of
  `runs8/sets/dev.json` with ids from L0300 up, minus every law whose class key is a class key of the training laws
  (rows with `steps8.is_dev` false), minus every law that has a training law as a substitution instance (of the
  law or of its dual).** The exclusion is computed once, by a script that prints counts only and writes the list of
  excluded ids, before any arm runs on C1. C0 results are reported twice: on all 244 laws and without the overlapping
  ones. The margins of section 4.4 apply to C1 as so defined; its size n is whatever remains (the sign-test minima do
  not depend on n; the Hoeffding numbers of section 4.4 are recomputed for the new n before the run).
- **A2. The retrieval, library and enumeration arms now exist as candidate sources** (unreviewed until the
  integrator accepts them; tested on non-target data): **Sret** = `p8/controls8.py: RetrievalSource` (index of the
  training split only; training laws that are substitution instances of the query law first; then lemmas of the 40
  nearest training laws by weighted Jaccard similarity of subterm-pattern multisets, similarity-weighted votes;
  never a law or lemma of the query's own class); **Slib** = `p8/cutlib8.py` (the 200 lemmas that occur in the most
  training proofs, counted once per law up to renaming and side swap; one static list, consecutive slices per round);
  **Senum** (an additional symbolic arm) = `p8/controls8.py: EnumSource` (canonical small equations in size order,
  at most 5 operations and 4 variables); **P1 through the legs** = the source `none` (no candidates: the plain prover
  in the same leg machinery). They enter `p8/arm8.py` through `p8.controls8.control_texts` (patch P7 of section 9),
  so that their proposals are written to `texts_r<k>.json` before any prover call, like the model arms. **Ssat is still not built.** A7's 'best symbolic or enumerative search' is
  the set {Srand, Senum, P1, P10}; a law counts as settled by symbolic search if any of them settles it.
- **A3. The matched budget is computed, not asserted.** `p8/report8.py` implements section 4.2 as follows: a run's
  per-law cap in budget seconds is its prover cap plus its GPU seconds per law (from `texts_r<k>.json`) plus
  `train_seconds / amortize_laws` from `prov.json` (N of section 4.2 = `amortize_laws`, the size of the collection
  the comparison is made on). A control is matched when its cap is at least the arm's, its leg time is the same and
  it may make at least as many proposals (not required of P1); 'ten times' multiplies both. A LoRA run without
  `train_seconds` has no matched control. Any control that settles the law counts against the LoRA, whatever its
  budget (conservative).
- **A4. Necessity is a stored rerun.** Item 3 of section 4.6 is decided by `<run>/necessity.json` (convention in
  `p8/report8.py`): the same legs, same b and strategies, with the arm's cuts removed, run in the same session as the
  original; `without_arm_cuts_solved: true` gives the credit to the prover.
- **A5. Every candidate of a trivial law is provable** (`runs8/agents/redteam/legs_result.json`, part B: 30 of 31
  refutations closed a lemma, 1 closed the collapse; `runs8/agents/collapse-anatomy/pilot_triv/pilot_summary.json`:
  27 trivial laws proved a library lemma in each of 7 legs and none was settled inside the legs, while the plain
  prover settled 28 of the 32 and a closing call settled 27 of 27). Consequences: (a) `w/cut`, cuts per law and
  `r_first` (section 2.1) are descriptive only and are never evidence of guidance; (b) the legs need a closing call
  with the collapse goal alone after every proved cut (patch P1 of the red team) before C0 is frozen, because without
  it every chain arm is handicapped against P1; the patch changes all chain arms alike and is fixed before C1.
- **A6. Lemma targets that are firewalled laws.** 44 distinct targets of the training rows have the class key of a
  firewalled law (`leak_result.json`, `step_targets_that_are_firewalled_laws`). They reveal no answer, but rows with
  such targets are removed before the adapter of the C1 run is trained (patch P5 of the red team), and the count is
  written to `step_rows_info.json`.
- **A7. Order of the claim protocol.** A hit passes, in this order: Lean certificate recompiled and statement
  rechecked; ALPS judge; provenance; matched controls and ten-times classical arms (already run on the collection);
  necessity rerun; Trace-Tree status check; the five-source record check of the day; only then a label. The protocol
  is written out in section 9 (one page) and `p8/report8.py checklist` prints which of its conditions the stored
  files meet.

---

## 9. Claim protocol (one page; amendment A7 written out)

**Before any run on C1 or C2 (once).** (1) Commit this file with the amendments the integrator accepts; the commit
is the pre-registration stamp. (2) Apply the patches listed below. (3) Choose the adapter checkpoint on C0 only and
write its sha256, `train_seconds` (all GPU seconds of training, discarded checkpoints included) and
`amortize_laws` (the size of the collection) into the arm's `prov.json`. (4) Freeze prompt, k, rounds, b,
strategies, sub-legs, patience, size filter and B. (5) Compute C1 by exclusion (A1), counts only.

**Arms, run on the whole collection before any candidate is looked at, interleaved on the same machine state.**
L1 (seed 0 primary; seeds 1 and 2 reported); L0 (seeds 0-2); Srand (seeds 0-2); Senum; Sret; Slib; P1 = one plain
prover call per law at the matched cap, `--mode casc` and each clean strategy (a law counts as settled if any
settles it); the legs without candidates (source `none`); and at ten times the matched cap: P10, Srand, Senum, Slib.
Matched cap = the arm's prover cap + its GPU seconds per law + `train_seconds / amortize_laws` (A3);
`python -m p8.report8 table` prints it for every run.

**Per candidate hit (a law that L1 marks solved), in this order; a failed step stops the claim and is reported:**

1. *Lean* (A2): `python -m p8.arm8 cert`, then recompile the file with core Lean 4.35 by hand and record sha256 and
   `#print axioms` (standard axioms only; no `sorry`, `admit`, `native_decide`); the statement must be ALPS's
   statement of this law (`report8 checklist`, item 'certificate'). Until then the label is "checker-accepted".
2. *ALPS judge* (A7): run ALPS's automated judge on the certificate; label "lab checker + ALPS judge accepted" or
   "lab checker accepted; ALPS judge did not certify".
3. *Provenance* (A5): `prov.json` complete; every cut of the chain occurs in a `texts_r<k>.json` of the L1 run that
   is older than the leg output that proved it.
4. *Controls* (A7 items 2-3): a finished matched run of every required kind (base, symbolic, retrieval, plain) on
   this law, a finished classical run at ten times, and no control run of any kind or budget settles the law.
   Otherwise the credit is shared or the control's, reported with equal prominence.
5. *Necessity* (A4): rerun the same legs without the L1 cuts (and once with as many Srand cuts in their place); if
   either settles the law, the credit is the prover's. Stored in `necessity.json`.
6. *Statistics* (Q1 only, never per hit): `python -m p8.report8 compare --a L1 --b <all controls>` on C1: the exact
   one-sided sign test at 0.05/7 per control decides (section 4.4); Holm-adjusted p-values and the exact lower bound
   `diff_lcb` (method cp2, fixed here; `diff_lcb_cond` is not used for decisions) are reported next to it.
7. *Trace-Tree* (A4, A7): `tools/tt_check.py` on the law (order-five entries), stored in `tt_check.json`.
8. *Record check of the day* (A7): official record, arXiv full text of the last 12 months, GitHub, the Lean Zulip
   forum and a general web search, each dated the day of the claim, stored in `record_check.json` (the check of
   2026-11-16, `research/record_check_20261116.md`, could not read the forum: a working client is needed).
9. *Label.* "LoRA-made" only if steps 1-5 hold for L1; wording "new to this system" unless step 8 finds the entry open
   in all five sources that day; Q2 needs the entry open under A7; Q1 needs step 6. `python -m p8.report8 checklist
   --run <L1 run>` prints which of these conditions the stored files meet; it decides nothing by itself.

**Patches required before C1 (read-only files; owners of those files apply them).** P1 `p8/chain.py`: a closing leg
with the collapse goal alone after every leg that proved a cut, charged to the law (A5 of section 8). P2
`p8/arm8.py`: dedupe candidates up to renaming and side swap (`p8.controls8.eq_key`) and drop substitution instances
of the law. P3 `p8/lean_cert.py`: `problem_header` raises `CertError` for more than six variables instead of
IndexError. P4 `p8/arm8.py`: charge each live law its share of the round's GPU seconds, test prover plus GPU seconds
against the budget, and write `train_seconds` and `amortize_laws` to `prov.json`. P5 `p8/steps8.py`: drop training
rows whose target has a firewalled class key (A6). P6 `p8/common.py`: `firewall_keys` asserts that the ladder-units
file exists. P7 `p8/arm8.py`: `--symbolic enum|retrieval|cutlib|none` takes its round texts from
`p8.controls8.control_texts(a.symbolic, states, live, a.k)`, and `prov.json` records the source's `spec()`.

---

## Appendix: number table

Each row: tag, path into `runs8/agents/design-doc/numbers.json` (separator `/`), value.

| tag | path | value |
|---|---|---|
| N01 | step_rows_info/train_laws | 2812 |
| N02 | step_rows_info/train_rows | 16366 |
| N03 | step_rows_info/dev_laws | 329 |
| N04 | step_rows_info/dev_rows | 1956 |
| N05 | proof_rows/n_laws | 3141 |
| N06 | proof_rows/lemmas_with_xy_total | 31931 |
| N07 | proof_rows/sha256_matches_info | True |
| N08 | step_rows/sha256_matches_info | True |
| N09 | proof_rows/lemmas_per_law_without_xy/median | 6 |
| N10 | proof_rows/lemmas_per_law_without_xy/p90 | 21 |
| N11 | proof_rows/lemmas_per_law_without_xy/max | 72 |
| N12 | proof_rows/laws_with_at_most_3_lemmas | 844 |
| N13 | prove_clean_t5/prover_secs_all/sum | 840.9 |
| N14 | prove_clean_t5/records | 6306 |
| N15 | prove_clean_t5/status/Theorem | 6252 |
| N16 | dev_set/n_below_L0300 | 244 |
| N17 | plain_prover_dev_below_L0300/triv_tier1/theorem | 31 |
| N18 | plain_prover_dev_below_L0300/triv_tier1/secs_theorem/median | 0.03 |
| N19 | plain_prover_dev_below_L0300/triv_tier2/theorem | 1 |
| N20 | queue8/arm_L1/--k | 32 |
| N21 | queue8/arm_L1/--rounds | 8 |
| N22 | queue8/arm_L1/--b | 2 |
| N23 | queue8/arm_L1/--budget | 120 |
| N24 | queue8/train/--steps | 1000 |
| N25 | queue8/train/--batch | 32 |
| N26 | chain_bounds/max_prover_secs_per_round_per_law | 24.0 |
| N27 | smoke_arm/gen_secs_per_round/0 | 14.2 |
| N28 | smoke_arm/prov/n_laws | 6 |
| N29 | smoke_arm/prov/k | 16 |
| N30 | chain_bounds/samples_per_law_max_k_x_rounds | 256 |
| N31 | quotes/notebook_8B_train | 1,989.1 s, loss first 10 steps 0.5348 -> last 10 steps 0.0218 |
| N32 | quotes/notebook_smoke_train | Qwen3-0.6B, 50 training steps in 90 s, peak 2.07 GB |
| N33 | plain_prover_dev_below_L0300/tier1_share_proved | 0.127 |
| N34 | break_even/scenarios/data_only/required_share_lora_only_if_saving_is_full_budget/q1_reserved | 0.03612 |
| N35 | break_even/scenarios/data_only/required_share_lora_only_if_saving_is_full_budget/dev_all | 0.016 |
| N36 | break_even/scenarios/data_only/required_share_lora_only_if_saving_is_full_budget/alps_hard_tier_4027 | 0.00174 |
| N37 | break_even/scenarios/data_plus_8B_300step_proxy_1989s/required_share_lora_only_if_saving_is_full_budget/q1_reserved | 0.12156 |
| N38 | break_even/scenarios/data_plus_8B_300step_proxy_1989s/required_share_lora_only_if_saving_is_full_budget/dev_all | 0.05384 |
| N39 | break_even/scenarios/data_plus_8B_300step_proxy_1989s/required_share_lora_only_if_saving_is_full_budget/alps_hard_tier_4027 | 0.00586 |
| N40 | break_even/scenarios/data_plus_8B_300step_proxy_1989s/min_N_if_saving_equals_full_budget | 24 |
| N41 | dev_set/sha256 | e60fe7c6e2b6b92bc8ac77660b2f5e29dd1a1fa1f5782df27d009eb312d6c894 |
| N42 | dev_set/n_reserved_from_L0300 | 194 |
| N43 | quotes/notebook_open_list_sha | research/hunt_open_list.json, sha256 F58E653D00253EA2BC47FFD4333AEED68C8FBA31CE8C559357DDCF379542FA63 |
| N44 | q1_design/comparisons_K | 7 |
| N45 | q1_design/alpha_per_comparison | 0.007143 |
| N46 | q1_design/sign_test_min_discordant/0/min_lora_only | 8 |
| N47 | q1_design/sign_test_min_discordant/1/min_lora_only | 10 |
| N48 | q1_design/sign_test_min_discordant/2/min_lora_only | 12 |
| N49 | q1_design/sign_test_min_discordant/3/min_lora_only | 14 |
| N50 | q1_design/hoeffding_halfwidth_paired_range2 | 0.2257 |
| N51 | q1_design/hoeffding_net_laws_needed | 44 |
| N52 | q1_design/n_needed_halfwidth_0.10 | 989 |
| N53 | q1_design/control_cost_hours/plain_equal_budget_n1_x_B | 6.47 |
| N54 | q1_design/control_cost_hours/plain_ten_times_n1_x_10B | 64.67 |
| N55 | smoke_arm/prov/solved | 0 |
| N56 | smoke_arm/gen_secs_per_round/1 | 5.2 |
