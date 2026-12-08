# Session report: night of 2026-12-01/02 (the push toward an order-five result)

Provenance (rule A1): agent-derived (Claude, lab agent). Nothing below is "Verified" in the sense of rule A2. No Lean
certificate was produced for any of tonight's E9663 or bound results. No result is called new or open before the
record and Trace-Tree check of rule A7, which has not been run for tonight's items. Times are AKST and come from `date`.
The day-by-day detail is in `lab/NOTEBOOK.md` (entries 2026-12-01 19:32 to 2026-12-02 morning).

## Bottom line

- **No order-five result tonight.** The target was E9663, `x = y*((z*y)*(x*(x*y)))`. Its finite side is publicly
  trivial, so a nontrivial (necessarily infinite) model would make it an Austin law. That model is **not** proved to
  exist.
- **What exists is a machine-checked skeleton of the proof, with a ledger of what is still open.**
  - The construction is GA, an anticipating greedy construction.
  - The skeleton is: invariants, step lemmas ("members"), layer-2 step relations, preservation of every invariant,
    course-of-values induction over typed sub-cases, and the limit argument. The limit argument is a hand proof.
  - At 09:40, Vampire had proved 77 of the 103 obligations of the extension lemma. The 26 open ones are 25 step lemmas
    and one small preservation problem.
  - 4,959 typed sub-cases of those step lemmas are open (12,300 at 07:10, 5,032 at 08:00). Most of the 25 are
    candidate lemmas that are machine-tested but not proved. 3,611 of the open sub-cases belong to the `lm_M3`
    family, which serves one case of one invariant (`codebirth`). That case cannot be avoided: the configuration it
    excludes would break the law in the limit.
  - Two new creation-time invariants (`ct_noage2`, `ct_noage_rl`) closed 3,389 sub-cases this morning.
  - The hard core is diagnosed. In each remaining sub-case, the youngest element's step involves one pending pair while
    the configuration also involves another (the current one), and no step lemma speaks about two pairs at once.
  - My estimate to close the ledger is still several days, with no guarantee.
  - **Update 12:05:** the members are now derived from 13 time-free invariants (agent-derived, machine-tested,
    not proved). The ledger reads 150 obligations, 112 proved, 38 open. The 38 are the preservation of those
    invariants, branch by branch. They are the whole remaining difficulty, not small leftovers (see "12:05:
    correction" below).
  - **Update 17:35:** against the 159 clean cores the closure frontier grows (4.1 open positions per core). Whether
    it saturates with the larger cl6 pool is measured after 19:40. A renaming defect of mine produced a false "self-supporting
    set" result at 16:45; validation found it, and it was corrected within 20 minutes. The true set is 6 cores,
    closing nothing (see "16:40-17:35").
  - **Update 13:10** (see "12:30-13:10" below):
    - The proof model matches the construction exactly (240,110 steps audited).
    - FV2 and K2 are fully proved inductive.
    - New invariants RR and Xfv, found by analysing failures, proved R2's four B-positions and aQbR's Q-position.
    - Of the 831 open conjunct cases, 70 were prover search failures, **all 70 now proved** (with post-step
      lemmas made explicit). The 761 left need new invariants, and they sit on the same positions (Q, U, A) in every
      level-2 family.
  - **Update 14:00** (see "13:10-14:00" below):
    - A new invariant, Lq, closed position Q in every family.
    - Small per-case axiom sets turned prover timeouts into proofs: 278 of 278.
    - Generic cases proved: 1,575 of 2,188.
    - **The merge cases**, where several variables equal the new element, **number 1.45 million and are not yet
      handled.** A structural argument for them is designed but not implemented. The proof is further away than
      the generic count suggests.
  - **Update 15:20** (see "14:00-15:20" below):
    - Three defects in my own tools were found and fixed: false alarms from timeouts, a variable-name collision,
      and a slow matcher.
    - Lq is validated. The support argument handles 99.2 % of the merges; 10,785 hard ones remain.
    - Most open targets need "pending" invariants (never while the pending product is undefined). The tooling for
      them is built.
    - The closure is running again, faster. **Whether it converges is the open question.**
  - **Update 16:40** (see "15:20-16:40" below):
    - **Many of the closure's invariants ("cores") were fake.** A pattern can be absent from every sampled state and
      still appear later: a product whose pair is still pending is simply missing from a snapshot. The most-used core
      (K12 = T0K14) is falsified by one legal GA step (state 3000022, pair (477,118)).
    - A limit check (two sound reduction rules) found **74 of 214 earlier cores and 69 of 179 cores of the 15:41
      round fake**. Direct validation found 13 false cores; 12 of them the check had already caught. **No base
      pattern, family invariant or Lq variant failed.**
    - **38 of the 108 reduced-base proofs of 15:50 cite a fake core and are void.** The other 70 stand only if the
      cores they cite are invariants.
    - The minimiser now produces only cores that survive the limit reduction. Every new core must also miss a bank of
      adversarial states and pass a one-step check, whose failures are confirmed with GA's own step. Round 1 of the
      closure is running again (cl6) with 161 clean shared cores.
- **Validation at scale found 10 false statements in the proof base.** Each was a reachable counterexample, about one
  per 500k construction steps. Small runs had missed every one. All were repaired or withdrawn, with a table in
  `runs9/e9663ext/PROOF_STATUS.md`. Two more candidates were found false before they entered the base.
- **I made one claim that I had to correct this morning (06:46).** I claimed the "general route" avoids the doubtful
  lemma `lx_rtwa`. It still carried that lemma through the axiom `ct_l2v`. Round g27 fixes this (below).
- **New finite bounds** (solver results, agent-derived, A7 check pending):
  - **E20911:** no nontrivial finite model of size ≤ 19. Tonight began at 10 on file. These are loop-search results
    on a reduction derived and re-checked tonight.
  - **E23357** (and its dual E23653): no nontrivial model of size 10. The bound on file was 9.

## E9663: the state of the proof

**Ledger.** Run `gledger27.py`; a copy is in `runs9/e9663ext/night_tools_20261202/`. It computes the closure from
`static_law`: every axiom a proof uses becomes an obligation. A proof counts only if it avoids the withdrawn statements,
`lx_rtwa`, the exact level-2 forms and `ct_l2v`.

State on the corrected (g27) base at 07:45: **101 obligations, 72 proved; every open obligation except three small
preservation problems is a member (step lemma). 5,618 typed sub-cases are open, down from 12,270 at 07:10.**

- **Proved** (Vampire, on the g27 base, free of every withdrawn or doubtful axiom):
  - `static_law`, all layer-2 relations (`sr_p2g`, `sr_rtg`, `sr_wcodeg`, `sr_fv`, `sr_up`, `sr_code`) and the
    time-transfer lemmas;
  - preservation of every invariant in the closure. This includes `codebirth`, `dec` and `codesep` (by case split),
    `ct_l2g`, `ct_yv`, `fun` (re-proved without the `lm_uinj` candidates), `inj`, `st_I`, `st_S1`, `st_C1`,
    `dchar2`, and the new invariant `ct_noage2` (next bullet).
- **The step that halved the open sub-cases (07:30-07:45).** A typed sub-case fails directly exactly when its
  youngest element t is one of the lemma's own variables. In 2,807 of them, t is the "decoder" of a pattern: t*S = P
  and t*P = F with S, P, F older.
  - Both products were then made at t's own step, at level 2. So P is both a level-2 value (P lies in Y) and a
    level-2 argument there. The existing members `lm_M7`, `lm_M7V0` and `lm_M7X0` forbid that.
  - I stated this as a creation-time invariant, `ct_noage2`: no X*S = P, X*P = F with S, P, F all older than X. Its
    preservation is proved from `lm_M7V0`/`lm_M7X0`.
  - On the base with `ct_noage2`, **all 2,807 of these sub-cases were proved**, in seconds each. The invariant also
    held directly on 7,457 construction states (522,277 checks).
- **Open: 26 members, 5,618 sub-cases.**
  - The `lm_M3` family: 4,079 (it serves only case `cb_l2` of `codebirth`).
  - The 6 core members: 277 (`lm_YRt` 149, `lx_rtwb` 42, `lm_R2` 41, `lm_sameq` 27, `lx_upb` 13, `lm_Fb` 5).
  - The other candidate lemmas: about 1,260.
  - Three small preservation problems: `c_st_W2`, `c_hist_lm_M7X0`, `c_hist_lm_cs3X0`.
- **The 20 candidate lemmas** (virtual and cross analogs of members, plus `lm_aUb`, `lm_ZFrt`, `lm_Zcode`, `lm_uyy`)
  are machine-tested only. They are not proved until their own sub-cases are.

**A soundness gap I found and closed (07:45).** A translation proof (x-problem) covers only the strict sub-case:
every other variable strictly older than the youngest. The ledger credited it for the full sub-case, which also allows
variables equal to the youngest. No reported number was affected (the ledger had 0 such credits). The ledger now also
requires the equality remainder `e_<name>` (`gen_ext27e.py`).

**After 07:45: one more invariant, a ledger fix, and a diagnosis of the hard core.**

- **Ledger at 08:00: 102 obligations, 75 proved, 27 open (26 members and `c_st_W2`), 5,032 open sub-cases.**
  - The mirrored invariant `ct_noage_rl` (no `Z*X = V`, `X*Z = P` with `Z`, `V`, `P` older than `X`) proved all 582
    sub-cases with that pattern. Its preservation is proved.
  - A bug in the ledger counted `c_hist_lm_M7X0` and `c_hist_lm_cs3X0` as open although both were proved.
- **What did not work**, each with its prediction in the NOTEBOOK:
  - Static creation-time forms of all 30 members: all 68 are proved invariants, but they proved 0 of 50 sampled
    sub-cases.
  - The t-problems that every translation proof needs: 0 of 99 at 30 s.
  - 300 s instead of 20-30 s: 0 of at least 10 calibration problems.
  - The invariant `ct_binj2`: validated (1.3M cases, no violation) and its preservation proved, but it proved only
    17 sub-cases (7 old, 10 of its own new members), against my prediction of 40-70 % of 499.
- **Why the rest resists (diagnosis, 08:15).** Take the youngest element t of a remaining configuration. Its
  products were made at t's step from t's own pending pair. The configuration, however, also involves the current pair
  (a, b), which was a different, still undefined pair at that step. Every step lemma speaks only about the pair being
  processed, so none applies. The invariants that worked (`ct_noage2`, `ct_noage_rl`) involve t's step alone.
- **Mining for more such invariants (08:40-08:50).** New tools check candidate facts on GA states (`patmine.py`,
  `ctmine.py`, `*check.py` in `runs9/e9663ext/night_tools_20261202/`).
  - Never violated:
    - Y*X = X*(X*Y) never holds (5.7M triples). This alone implies the member `lm_Fb`.
    - Rt(y) and Rt(x*(y*x)) are disjoint.
    - 48 local creation-time patterns, covering 138 open sub-cases. The most frequent one (56 sub-cases) says an
      x-value made at a step is never also a level-2 argument of that step. The existing members `lm_M2*` give exactly
      that, so it costs no new step lemma (round g27x2, generated, not yet run).
  - False: two facts I had hoped for (86,003 and 2,428 counterexamples). They were dropped before entering any base.
- **Compute incident (08:49-09:20, not a crash).** Connections from the workstation to both VMs timed out for about
  half an hour. Outbound SSH elsewhere worked, so this looks like rate-based blocking of the many separate SSH
  connections I opened tonight. My own notes say to use one shared connection per host (ControlMaster); I had not done
  that tonight. Nothing was lost. Since 09:20 every call goes through one shared connection per VM, and I poll every
  10 minutes.

**09:20-09:42: four results, two useful tools, one correction.**

- `ct_noage_x` (no `Z*X = V`, `X*V = P` with `Z`, `V`, `P` older than `X`) is proved preserved. It proves all 56
  sub-cases it targets. **`lm_Fb` is fully proved**, which removes one step lemma from the ledger.
- **z3 can serve as a premise finder.** The lab's Python environment already contains z3, so nothing was
  installed.
  - On lm_Fb's three last sub-cases, z3 found proofs that cite 13-19 axioms. With only those axioms, Vampire proves
    them in seconds, while it timed out on the full set of about 110.
  - Only Vampire's proof on the reduced axiom set is credited.
  - Over a wider sweep, z3 proved 2 of 307 sub-cases (each with a Vampire proof). So it is a tool for special cases,
    not a general method.
- **Why Vampire misses some easy sub-cases.** One "open" sub-case needs only 4 axioms, and a fixed strategy proves it
  in 0.02 s.
  - Vampire's portfolio mode picks its strategy schedule from syntactic features of the problem. Adding or removing
    axioms changes which strategies it tries.
  - A tuned portfolio of the 9 strategies that won most often tonight is being tested (`portfolio.sh`).
- **Correction to my own result.** Round g27cs gave the provers the step lemmas for every pair left undefined at each
  earlier time (sound, and stronger than before). It proved 18 of 186 sampled sub-cases, but only one of those
  proofs actually used the new axioms. The rest came from the different time limit and premise order. The full
  version (g27cx, all 4,963 then-open sub-cases) is running on both VMs, so its count will show this effect at scale.
- **Strict cores are not the bottleneck.** Proving only the part of each sub-case where every other element is
  strictly older gave 17 of 165 at last look. So the equality branches are not the main obstacle.

**09:45-11:00: the hard core is time-free.** This changes how the rest of the proof should be organized.

- **One Vampire strategy closes what the portfolio mode misses.** Strategy S1
  (`lrs+10_2:3_to=lpo:sil=16000:sp=arity:bd=all:ss=on:sgt=4`) alone, at 5 s, proved **366** open sub-cases: 228 of
  3,302 on VM1's share and 138 of 1,595 on VM2's.
  - Most are trivial. With `a` youngest, the non-birth product `R*Y = a` of two older elements contradicts `ct_yv`.
    Vampire's portfolio mode never tried a strategy that finds this on the current base.
  - The other strategies added nothing: S2 proved 0 of 2,820, and the 9-strategy portfolio proved 2 of 40 on a
    hard sample.
  - Premise selection learned from sibling proofs made things worse (0 of 104 against 8 of 104 on full premises).
    The proofs it learned from were not representative.
- **The open step lemmas are not facts about the pending pair.** I replaced the pending pair `(a, b)` in each
  open member family by an arbitrary pair `(A, B)` and searched GA states for counterexamples (`tf_fast.py`,
  `m3g_fast.py`, `m3bw.py`).
  - 12 of the 13 families never occur in any state: M3, M7, M2, ub, cs3, aUb, uyy, Zcode, ZFrt, YRt, R2, rtwb, upb.
    That is 4,267 states, 6.0 M drive steps, and 6,225 more states for M3. A control pattern occurs in 4,093 of
    the 4,267.
  - Only `lm_sameq` has counterexamples (3 states).
  - So they are global invariants of GA. The members follow from them as instances with `A = a`, `B = b`.
  - This is the structural reason why the youngest-element typing kept failing: it looked for a history argument
    relative to `(a, b)`, where the true reason does not involve `(a, b)` at all.
- **Restructured proof, first results** (rounds g27mq, g27mc, g27mf, g27tf, g27tq; generators `gen_ext27m.py` and
  `gen_ext27tf.py`):
  - **All five `lm_M3` members are proved directly** from the time-free invariant `st_M3G`, in seconds. That removes
    the need for their 3,611 typed sub-cases, provided `st_M3G` is preserved.
  - **Preservation splits by the position of the new element `w`.** The split is complete, because every new product
    of a step involves `w` (`l2_sr_p2g`).
    - The flat form pulls the witnesses of the links out as universals, so the cases cover every position.
    - For `st_M3G` the easy positions are proved: `w` = Y, XY, Y2, XY2, Z, P, the fv-intermediates, and "no `w`".
      The case proofs cite only members already in the ledger's closure.
    - The combining problems are proved.
  - **The hard positions** (`w` = A, B, Q, U, S, a coefficient, or a witness of an Rt+ link) are two-pair
    configurations. Each is a partial configuration that the step would complete, so each needs a lemma about the
    old structure.
  - Example, `w = B`: it forces `XY = a` and `a*Y = b`. The pattern it needs (`K3`: `C*Y = C*Y2`, `U = C*(Y*C)`,
    `S = U*Y`, `U2 = C*(Y2*C)`, `U2 = Z*(Z*S)`) again never occurs in GA, 0 in 3,380 states, even without any
    `(A, B)` at all.
  - So the natural next step is iterative strengthening by smaller time-free invariants: `K2` (minimal, 0 in about
    12,000 states) and `K3`, each with its own position split.
- **Negative this morning:** single-problem preservation of `st_K2` and `st_M3TF` (Timeout at 300 s), z3 on reduced
  premises (0 of 8), the 9-strategy portfolio, and learned premise selection.

**11:00-12:00: where the difficulty really is.**

- **Results of the restructured rounds.**
  - All 30 member variants are proved from their time-free invariants (compact forms, 43/43 with the conversions).
  - Of the 254 preservation positions, 80 are proved (round g27tf, 31 %). No family is closed.
  - The open positions are the same in every family: the new element w in place of A or B, of a witness of an
    Rt+ link, or of a coefficient.
- **Slimmer bases do not help.** The 199 open positions with 75-142 axioms instead of 216 gave 0 proofs out of
  192 tried.
- **The real obstacle is merges.**
  - In a position case "V = w", any other variable may also equal w. The "generic" sub-case (V = w, all others
    different from w) is often easy. For M3G position B it takes 0.33 s, given the invariant K3 found at 10:55,
    while the full case B timed out at 300 s.
  - The flat M3G form has 1.78 M sets of variables that could equal w together. In a sample (12 of 36 forms,
    pairs only), 342 of 2,591 are new configurations; the rest are excluded by ages, local constraints or known
    invariants.
  - So the merges must be organized by a second split (ordered or nested) and need further invariants.
  - Round g27g tests the generic sub-cases of all 173 open family positions now.
- **New tools** (session scratchpad, to be copied to `night_tools_20261202`):
  - `pre.py`: exact pre-images of a pattern under one GA step, computed from the step axiom `l2_sr_p2g`.
  - `catalog.py`: catalogue of small never-occurring patterns; validation with a "one step away" test; closure.
  - `pretest.py`: pattern tests on GA states.
  - `slimp.py`, `genericize.py`: problem variants.
- **Small facts about GA** (machine-tested on 1,500-7,000 states, not proved):
  - x*(x*y) = y never;
  - A*S = B together with X*(X*S) = B never;
  - x*y = z together with y*z = x never;
  - in every instance X*S = P, X*P = F, the youngest element is F (a birth) or S (a decode product);
  - the relation S -> X*(X*S) has no cycles of length 1-3, but rare longer cycles exist (one of length 4 in 1,500
    states).
  - The catalogue of patterns with at most 3 products that never occurred on 300 states holds 175 patterns, but at
    least 3 are false: the validation found them one step away from occurring.
  - Lesson, again: rare events decide; small samples mislead.

**12:05: correction of my own reading, and the ledger state.**

- Ledger at 12:03: **150 obligations, 112 proved, 38 open**; 1 open typed sub-case instead of 4,959. The members
  are now proved directly from the time-free invariants.
- **The 38 open obligations are the time-free invariants themselves, branch by branch.**
  - All 38 are "witness positions" of the flat splits.
  - A witness variable (for example the R in "R*Y = A, or A*X = K and X*K = Y") is free when the other disjunct
    holds. So the case "R = w" already contains every configuration of the other branch. It is as hard as the
    invariant on that branch, and the combining problems found exactly that shortcut: 2-3 cases suffice.
  - The 80 positions proved this morning are valid lemmas, but not needed.
  - My statement at 11:00 ("the open positions are A, B, witnesses ...") described the flat cases, not the real
    obligations.
- **The real size of what is left:** split each invariant into its DNF conjuncts first; there every variable is
  constrained, so "V = w" is a genuine restriction. Then positions, then merges. That is about 1,800 position
  cases plus merges, comparable to the 4,959 typed sub-cases of 09:40. The time-free form is cleaner and easy to
  validate, but it is not smaller.

**12:30-13:10: root-cause work on the failures, instead of reruns** (after the user's critique at 12:30). Details and
predictions are in the NOTEBOOK entries from 12:47 on.

- **The proofs model the construction correctly.** The GA simulator saturates under the law after every step; the
  proofs' step model (`l2_sr_p2g`) adds only products with the new element. `stepaudit.py` compared them on 125 runs
  and 240,110 steps: 0 conflicts, 0 decoded pairs, 0 products without the new element. On 34,301 steps checked one by
  one, the new products are identical. So the failures are not a modelling gap.
- **What the time-free invariants are.** Worked out by hand for R2: each family is a completeness statement. If its
  pattern occurs while the pair (A,B) is still undefined, then when (A,B) is processed the law forces a product that
  involves no new element. The step model can never add such a product.
  - Two steps do not commute here. Processing (A,B) and then (a,b) is fine: the left-product rule creates the
    needed product. Processing (a,b) first is fatal.
  - GA stays correct only because these configurations never arise, which is exactly what the invariants must
    prove.
- **Restricting the invariants to undefined pairs** is right in principle (the members need nothing more), but it
  proved 0 of R2's 18 open cases.
- **New invariants, found from the failures:**
  - RR = {x*y = z, x in Rt+(y), y in Rt+(z)} never occurs: 0 in 4,370 + 6,460 fresh states. In any model of the
    law, RR forces z*x = x, a left fixed point, and GA never has one.
  - A crossed fv pair (Xfv) never occurs either.
  - **With them, all four B-positions of R2 and the Q-position of aQbR are proved** (citing `i_st_RRrr`,
    `i_st_RRur` and `i_st_Xfvr`).
- **Two invariants are now fully proved inductive**, all cases including merges plus the combining problem:
  **FV2** (no fv 2-cycle) and **K2**. Five more small ones have 1-3 open cases each; RR has 2-4 per variant.
- **The 831 open conjunct cases, sorted by cause** (`classify_open.py`, exact pre-images):
  - 70 are search failures: the base implies them. 58 of these need only "the new element never has both Z*w and
    w*Z", which the prover kept re-deriving. **Round g28h proved all of them** (71 of 71: the five post-step lemmas
    and the 66 cases; 4 more were proved in g28r). Generic cases proved: 1,427 of 2,188.
  - 761 need a new invariant. They concentrate on the same positions in every family:
    - **Q and U are open in every conjunct of all nine families built on the level-2 structure**, and A in almost
      every one. Those are the steps where the pending pair completes another pair's level-2 structure.
    - So one missing concept, how two pending pairs interact, is behind several hundred cases.
- **A validation lesson, again.** An automatically generalised core (G109) passed a 300-state check and then occurred
  once in 4,370 fresh states. The induction itself is safe, because a false invariant can never get its preservation
  proved. But the strengthening loop now validates on 4,000 independent states.
- **Running at 13:10:**
  - backward-closure loops (`grow.py`) on R2, on RR and Xfv, on the small invariants, and on the Q/U positions of
    M7, cs3 and ub. The question they answer is whether the closure terminates.

**13:10-14:00: the Q-position closed; why provers failed; the size of what is left.**

- **Lq, a new invariant, closes position Q** in all nine level-2 families. Q was open in every conjunct.
  - At Q = w the step model forces the pending pair to be (yy-element, partner) of a second pair (A,B), with one of
    its own yy-elements a coefficient of (A,B). Lq says this never happens.
  - Evidence: 12 DNF variants, 0 hits in 2,410-5,320 fresh states. A 4,000-state validation is running.
- **Full-base proofs failed for search reasons, not mathematical ones.** On the 250-axiom base, 0 of 24 Q-cases
  were proved at 60 s. The same case on 23 formulas was proved in 0.9 s.
  - New pipeline: `classify2.py` computes each case's exact pre-images and the smallest invariant excluding each
    one. `gen_ext28x.py` writes a problem with only those axioms, about 17 formulas.
  - **Round g28x: 278 of 278 proved.** Generic conjunct cases proved: **1,575 of 2,188**.
- **Position U needs a different kind of statement.** The common core there (the pending pair is the coefficient
  and Q of another pair's level-2 structure) occurs in about 98 % of states, even with both pairs undefined. What
  never occurs is each family's specific relation on the new element.
  - For the families without negative literals, the open pre-images can be used directly as time-free invariants
    (ub, aUb, M7, cs3: 0 in 3,540 states).
  - A memory-safe closure (`closure2.py`, 11 capped processes) is minimising the **8,749 distinct open pre-images**
    into small cores (running since 13:54).
- **The merge cases were not counted before, and they are large.**
  - Generic cases fix exactly one variable to the new element w. A full proof must also cover instances where
    several variables equal w. For the families that is **1,450,036 W-sets**.
  - A structural argument should reduce them to a small number of hard cases: a core proving position V also
    covers every merge whose other w-variables avoid the atoms it uses. It is designed, not yet implemented.
  - **This is the main reason the proof is further away than the generic count suggests.**
- Five families carry negative or birth literals (Zcode, ZFrt, uyy, rtwb, upb; 116 open cases). They need matcher
  support for births and negations, which is not built yet.

**14:00-15:20: three tool defects found and fixed; Lq validated; most merges handled; the closure restarted.**

- **My closure tool gave false alarms.** It counted matcher timeouts as occurrences, so one M3 pre-image seemed to
  occur. That would have meant M3 is not an invariant.
  - A replay of the GA step (`stepcheck.py`) found no real match in 200 states. **M3 is not contradicted.**
  - The closure round was stopped. Verdicts now count real matches only, with timeouts reported separately.
- **Most open targets need "pending" invariants.**
  - The targets genuinely occur once the pending product Aa*Bb is defined, but never while it is undefined.
  - So the invariants take the form `~(pattern & ~(?[UV]: p(Aa,Bb,UV)))`.
  - Generator, classifier and closure now support this form, including several undefined pairs per pattern.
- **A name collision corrupted all 420 Lq targets.**
  - Lq's own variables are called Aa and Bb, which turned `R*Aa=$a` into the fake fixed point `R*Aa=Aa`.
  - Fixed, targets regenerated, and the affected run restarted.
- **The matcher was the bottleneck.** Per-depth profiles of the slow patterns found three causes:
  - it ignored a bound product when counting candidates;
  - it multiplied out independent sub-patterns;
  - it enumerated existential variables.
- **The new matcher agrees with the old one on all 2,838 decided comparisons.** It decides 134 of the old one's
  142 timeouts and is up to 40 times faster on bad states.
- **Lq is validated:** 0 hits in about 7,980 fresh states per variant (timeouts on 3.5 % of states for two
  variants).
- **Two of 77 earlier cores were false.** Both had real hits in fresh states and were removed.
- **Merges: 99.2 % are covered by the support argument** (1,414,614 of 1,425,399 W-sets).
  - The argument: a core that proves position V also excludes every merge that avoids the core's other variables.
  - 10,785 hard merges remain. In a test, 162 of 229 were excluded directly by their own pre-images.
- **The open question is convergence.** I checked the 75 valid cores' own generic positions:
  - 66 % are excluded at once;
  - the open pre-images are about 1.3 times the core size.
  - The closure terminates only if new cores keep covering many targets each. The current round measures that.
- **Running at 15:20:** closure round cl3 (19 capped processes on both VMs, 8,749 targets, 96 shared cores). Also
  a test of the whole pipeline on those 96 cores: integrate, generate axioms, classify, reduced-base Vampire.

**15:20-16:40: fake invariants found and removed; the closure rebuilt on a sounder check.**

- **What happened.** The round-2 measurement flagged a pre-image of core K12 as occurring with its pair pending.
  K12 was the most-used core: it covered 248 of the 3,968 largest targets and 21 proofs cited it.
  - Replaying GA's own step (`stepcheck.py`): in state 3000022 the pair (477,118) is undefined. GA's step makes
    835, and K12 then occurs.
  - **Root cause:** cores were minimised and validated on finite snapshots. If a pattern needs a product whose pair
    is still pending, every snapshot misses it, yet it appears as soon as that pair is processed. Every pair is
    processed eventually, so such a "core" is false.
- **The check** (`danglecheck.py`, two sound reduction rules):
  - **R1:** an atom `x*y=z` whose result `z` occurs nowhere else can always be completed (process `(x,y)`).
  - **R2:** an atom `x*y=z` whose right operand `y` occurs nowhere else holds in the limit, because the law makes
    every left multiplication onto: `x*((c*x)*(z*(z*x))) = z`.
  - Drop such atoms repeatedly. If what is left occurs in a reachable state, the core is false.
- **Scale:**
  - 74 of 214 earlier cores (T0, S5) and 69 of 179 cores of the 15:41 round are fake.
  - Direct validation on 1,660 fresh states found 13 false cores; the check had caught 12 of them.
  - **No base pattern, family conjunct or Lq variant is fake.**
- **Consequences:**
  - 38 of the 108 reduced-base proofs of 15:50 are void.
  - The other 70 stand only if their cited cores are invariants, which still needs the closure.
  - The convergence numbers of 15:20 were distorted. Fake cores covered many targets, and their own cases can never
    close.
- **Fixes:**
  - The minimiser and the closure's tests work on the reduced pattern, so a core with a droppable atom is never
    produced.
  - **A one-step check** (`onestep.py`) tests every pre-image of a core (each variable as the newest element) for
    occurrence. Each failure is confirmed with GA's own step function. Positive control: K12 fails, confirmed.
  - **A bank** of the 16 states where some core had a real hit; every new core must miss them.
  - **Injectivity** of `f_s(x) = x*(x*s)`, a consequence of the law, now normalises the targets: 410 of 8,749
    shrink.
  - Two smaller defects were fixed. A pending pair merged into `(a,a)` was dropped by the closure, and the one-step
    check misread the same case at first; its own GA confirmation caught that.
- **Clean shared set:** 161 cores. One-step check: 0 failures among the first 76 checked.
- **Running at 16:40:** closure round cl6 on both VMs (14, then 16 capped processes; 8,749 targets), with a 3-hour
  limit and core sharing between the VMs.
- **Convergence is still the open question.** Without fakes the cores are larger (6 to 16 atoms in tests), so
  round 2 will be harder. If plain iteration does not converge, the invariant language must change. The likely
  candidates are atoms for the derived relations (`Rt+`, `F`) instead of raw products, and creation-order literals.

**16:40-17:35: a renaming defect, two more false cores, and the growth of the frontier measured.**

- **One-step check, final:** one confirmed failure among the clean cores. T0K79 occurs after GA's step (1362,4) in
  state 3000047. It was removed, and its state joined the bank.
- **A false result of mine, found and corrected within 20 minutes.**
  - Houdini (repeatedly drop every core that has a pre-image no remaining core covers) first reported 32
    self-supporting cores closing 5 family cases.
  - Fresh validation of those 32 (2,080 states) found 7 real hits of C5K34 (state 7400210, verified by an explicit
    check). C5K34 is a false pending core that the closure's samples had missed; it occurs in 0.3 % of states.
  - **Root cause:** my tools renamed the pending pair Aa/Bb to the fixed names Aa0/Bb0. Cores of round-2 targets
    already contain Aa0/Bb0, so two different variables were silently merged and the wrong pattern was analysed.
    - Affected: Houdini, the round-2 generator, the one-step check's parser (and with it the bank check), the
      classifier and the closure's vetting.
    - Same class of defect as the 14:30 Lq collision.
  - **Fix:** fresh names everywhere (`onestep.safe_ren`). Closure v8b was deployed, and the slices that could meet
    such names (lq, c0, c1) were restarted.
  - **Corrected Houdini** on the 159 remaining clean cores: **6 survive, and they close no family case.** The Vampire
    batch on the bugged set was stopped; its 10 results are void.
- **Round 2 with the fixed tools:** the 159 cores have **656 open positions**, 4.1 per core (5,416 open pre-images,
  median about 20 atoms). Against this small pool, the frontier grows faster than it is covered. **Correction
  (17:33):** that does not yet show divergence. In cl6 the targets covered per new core rose from about 4.4 to 8.9
  (17:28: 423 cores, 3,773 covered) as the shared pool grew. Whether a large pool saturates is decided by round 2
  over all cl6 cores, after 19:40.
- **Root cause of the growth:**
  - 57 % of the open positions are positions where the newest element `w` is a left operand.
  - An atom `w*y=z` can then only be a layer-2 product: `y = C*f_w(z)` with `C` in `Rt+(w)`.
  - Its pre-image replaces one atom by 6 to 11 atoms with two disjunctions, giving about 8 open pre-images per
    position.
  - Every round pushes the patterns one "decoding level" further out.
- **Running:** an experiment (`altcores.py`, VM1, 2 capped processes). It tests whether choosing among alternative
  minimal cores (as IC3 does) reduces the open positions. My prediction is little gain, which would mean the language
  must change: atoms for `Rt+`, `f` and the decoded form, closed under that expansion.

**What remains (17:35)**, in order:

1. Read the experiment (about 19:00) and cl6 (19:40).
2. If the choice of core does not help, build the derived-atom language (matcher, pre-images, minimiser,
   classifier) and measure round 2 again. That takes several hours, with an uncertain result.
3. Only after a converging closure: proofs, merges, Lean (rule A2), and the record check (rule A7).

*What remained at 16:40 (superseded):*

**What remains (16:40)**, in order:

1. Finish cl6. Validate its cores at scale and grow the bank of adversarial states.
2. Round 2 on the valid cores. This is the honest convergence measurement.
3. Prove the open cases on reduced bases, from validated cores only.
4. Merges, then the negative-literal families; Lean (rule A2) and the record check (rule A7) only at the end.

I still estimate days, not hours, and convergence is not guaranteed.

*What remained at 15:20 (superseded):*

*What remains (15:20)*, in order:

1. Finish the closure round. Integrate the cores and validate them on at least 4,000 fresh states.
2. Prove the original open cases from the new cores on reduced bases.
3. Generate the cores' own positions and iterate. This is where convergence shows or fails.
4. Re-run the merge supports with the new cores; prove the remaining hard merges.
5. The five families with negative literals (116 cases): carry the negations into pre-images.
6. Only if everything closes: Lean (rule A2) and the record check (rule A7).

I still estimate days, not hours, and convergence is not guaranteed.

**Earlier list (09:40, superseded):**

*What remained at 09:40*, roughly in order:

1. Round g27x2 (`ct_noage_x`) and a test of whether the strict cores of the open sub-cases are easy (round g27st). If
   they are, the hard part is the equality branches, and those can be split off.
2. More invariants of the `ct_noage` kind from the mined patterns. Each must be validated, and each must cost no new
   step lemma, or only small ones.
3. The `lm_M3` family (3,675 sub-cases) is used only by case `cb_l2` of `codebirth`. A different proof of that case
   would remove it entirely.
4. When the ledger closes: Lean (rule A2) and the record check (rule A7).

I still estimate days, not hours.

**Main risks:**

- One of the 20 candidate lemmas could be false in a rare regime. Cross level-2 arguments occurred only twice in all
  validation, so the cross forms are tested almost only on their regular instances.
- Some sub-cases may resist both direct proof and translation.

**Validation at scale** (machine-tested, Python), which carries over to the g27 base:

- **Axioms:** 18,404 final states, covering 14.26M level-1 and 887k level-2 products. No violation of any invariant or
  creation-time axiom (including `ct_l2v`, which implies `ct_l2g`).
- **Members:** 21M fresh steps, then 0.8M (two-mode) and about 6M (local bursts) for the new candidates. No violation
  apart from the statements now withdrawn.

## False statements found tonight, and what was done

All are listed with reproducers in `runs9/e9663ext/PROOF_STATUS.md`:

- **Step lemmas:** `lx_up`, `lx_rt`, `lm_samexb`, `lm_W1dA` and `lm_W1`.
- **Layer-2 forms:** `sr_p2`, `sr_rt` and `sr_wcode`.
- **The creation-time axiom** `ct_l2`.
- **The pending-pair invariants** `st_PPX1*` and `st_PPQ1*`.
- **Two candidates that never entered the base:** `lm_xUp`, the intended reason for `lx_rtwa`, and `lm_ZFn`.

Every proof that cited one of these was voided: 34 stored proofs, plus 615, 242 and 40 sub-case proofs of rounds
g24g, g24x and g24y that cite `ct_l2v`. The voided proofs were redone on a corrected base or queued again.

## Other work of the night

- **Lean, at 19:32:** all 3,621 hard-tier finite-half files compiled, with axioms none or `Classical.choice`. That
  gives 1,349 laws with both halves accepted by the Lean kernel (`runs9/discovery/VERIFIED.md`).
- **E20911:**
  - It was reduced to a loop identity: finite models are exactly the loops with `R_{λz} = L_z^{-2}`. The reduction was
    re-derived by an independent agent.
  - The SAT loop search covered every cycle type at orders 11-19: all unsatisfiable. At order 20, 9 of 10 cycle types
    were unknown after 2 h each. The search was stopped at 06:44.
  - Provers (Twee, Vampire, E) left the six structural goals undecided.
- **E23357:** no model of size 10 (all 55 instances unsatisfiable). The size-11 search was stopped after 23 of 395
  instances, all unsatisfiable. Machine-proved lemmas: an idempotent, or a fixed point of a left translation, forces
  triviality.
- **E17260:**
  - Machine-checked: a finite model with an idempotent, injective or surjective squaring, and some other properties is
    trivial.
  - Model search under the pruning "no idempotent": all 55 instances of size 10 are unsatisfiable, and 3 of size 11.
    The search was stopped. If the instance family is exhaustive, as it is for E23357, this means no nontrivial model
    of size 10. To be checked before it is recorded as a bound.
- **E23337:** at most one idempotent in every model (Vampire); "Theorem M" (agent); the smallest-model searches were
  stopped early.
- **E13102:** its finite side was claimed solved on 2026-11-27, Lean-checked by the author (public record; literature
  check at 19:5x).
- **Shift-trick sweep:** stopped after 45 of 90 problems with no proof, including the positive controls. An agent's
  analysis explains why maps that are onto in every model cannot help.
- **Fable limit:** reached at 22:46-22:53; it resets Dec 4, 11pm AKST. No subagents were used after that.

## Incidents

- **VM disk full, 20:36-20:51 (my error).** Building the published E13102 Lean proof downloaded about 9 GB onto a disk
  with 9.9 GB free. Prover jobs of the research agents running in that window were truncated. I deleted the cache and
  the extra toolchain at 20:51; the notice is in `runs9/night/NOTICE.md`. The E13102 black box is therefore not
  Lean-checked here.
- **VM memory exhausted by my closure loops, 13:09-13:32 (my error).**
  - Each `grow.py` loop kept 5,200 sampled states in memory, about 6.6 GB. I started 10 on VM1 (64 GB) and 8 on VM2
    (32 GB) without a per-worker memory cap.
  - The OOM killer ended one loop on VM1 and four on VM2. VM1 had 2.3 GB left.
  - I stopped all loops by PID at 13:32. Only my own loops were affected; the prover round running alongside
    completed normally.
  - Fix:
    - The replacement tools (`mincore.py`, `closure2.py`) stream their validation states instead of keeping them.
    - Every VM worker now runs under `ulimit -v`, and the caps together stay below 80 % of the VM's memory.
- **Local machine:** no crash. Python only, bursts of at most 5 minutes under `ulimit -v` and `nice`, one process at a
  time, with one exception. At about 17:37 I ran two capped processes at once for a 100-second test (a slip of mine
  against the one-process rule; 2 x 2.5 GB cap, no harm done). All heavy compute ran on the two VMs.

## Compute and cost: please decide

- **VM1** (16 vCPU, 62 GB, about $0.70/h; address in `runs9/lean_remote/host.txt`) and **VM2** (8 vCPU, 31 GB, about
  $0.36/h): since 16:37 both run closure round cl6 (every worker memory-capped, caps below 80 % of each VM). Its
  3-hour limit ends it at about 19:40.
- **I recommend stopping both instances** in the Cloud console when cl6 has ended, unless the proof campaign is to
  continue. Together they cost about $1.06 per hour while running.
- The loop search on VM2 is already stopped.

## Where things are

| What | Where |
|---|---|
| Proof status | `runs9/e9663ext/PROOF_STATUS.md` |
| Stored proofs (each file starts with a status line) | `runs9/e9663ext/proofs/` |
| Generators | `runs9/e9663ext/gen_ext*.py`, `ycase.py` (backup of the pre-g27 version in the session scratchpad) |
| Ledger, validators, candidate forms, validation outputs | `runs9/e9663ext/night_tools_20261202/` |
| Results of the running rounds | VM1 and VM2, `~/night/g27y/`, `~/night/g27s/`; summaries with `~/night/usedax.sh DIR` |
