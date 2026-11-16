# Phase 8: the learning rule for the rounds after the first one (rule id `p8ttt-v1`)

Code: `p8/ttt8.py`. Tests: `tests8/test_ttt_design.py`, `tests8/test_iterate_consolidated.py`. Outputs:
`runs8/agents/ttt-design/`. Written during the CPU-only hour of 2026-11-13; reviewed and consolidated with
`p8/iterate8.py` at the takeover of 2026-11-16 (section 0). **Nothing in this document has run on the GPU**; section 8
lists what is untested. Human-written machinery: every weight, cap and threshold below was chosen by an agent, not
learned.

## 0. Consolidation with the expert-iteration driver (2026-11-16)

- **One row format** `p8row-v1` (`ttt8.make_row`): `prompt`, `target`, `law` (the fields `p8.lora8` reads),
  `weight`, and `prov` (run, law_id, round, kind `cut` / `seq` / `ttt`, cut_index, context, proof_sha1, solved,
  lean_ok, lean_sha256, reward, baseline, parts, rule). `p8.iterate8`'s harvest writes it in both of its modes:
  `--weighting uniform` (one row per new cut, weight 1) and `--weighting ttt` (the rows of section 3).
- **One firewall rule** (`ttt8.admissible`), used by `iterate8.merge_rows` and by `python -m p8.ttt8 rows`: rows of a
  firewall law enter a SHARED adapter only from a solved, Lean-certified chain and with `--allow-certified-targets`.
  The old `--no-firewall` switch of `ttt8 rows` is gone.
- **One ledger**: the loop's `ledger.json` (`p8.iterate8`). Each round records the GPU seconds of sampling,
  training and test-time training (`r<r>/ttt_secs.json`), prover and Lean seconds, rows, solved laws, the
  distinct-candidate metrics of section 4 (`diversity`) and `ttt8.ledger`'s per-law view (`cost_view`, the same
  seconds split per law, never added to the totals).
- **Weights reach the unweighted trainer** through `ttt8.materialise` (copies); the replay share of section 4 is
  `iterate8 --new-frac` (`ttt8.mix`).

## 1. What may be a training target (INVARIANTS A3)

A target is a **cut**: an equation the proposer wrote for which `states.json` stores a Vampire refutation from the
law and the earlier cuts (`p8.chain.legs`). `ttt8.cut_facts` turns a run directory into one record per cut and drops
a cut when

- no refutation is stored for it, or the stored text has no `$false` step;
- the refutation names a cut that came later (an inconsistent record);
- the cut text does not parse.

A proposal without a refutation is never a row and never has a weight, positive or negative. "Not proved within the
leg time" is a bounded fact (A2), so it is not used as a negative target either.

Certification level, recorded in each row's `prov.cert` field: `vampire` (a stored refutation: checker-accepted)
or `lean-chain` (the law's whole chain compiled, `lean_report.json`). With `require_lean=True` the solving bonuses
are given only to Lean-compiled chains. Cuts of unsolved laws have no Lean certificate today (see section 8). Cuts
that `p8.iterate8 --carry-cuts` carried over from an earlier round are skipped (harvested once, in their own round;
`cut_facts(skip_carried=False)` keeps them for the per-law plan of section 6).

## 2. Reward: certified usefulness of a cut

Every term is read from stored prover output. `R = 1 + ...`:

| term | value | fact it rests on |
|---|---|---|
| `cert` | 1 | the cut has a stored refutation |
| `core` | +2.0 | the cut is in the dependency closure of the final refutation of `x = y` (axiom names `lem<i>` in the refutation core, followed through the refutations of later cuts) |
| `used` | +1.0 | a later cut's refutation uses it (given when `core` does not apply) |
| `chain` | +0.25 | the chain solved the law but no stored proof uses the cut |
| `next` | +0.5 x (1 - t_next / T) | the next leg of that law proved something; t_next = its prover seconds, T = leg seconds x strategies |
| `fast` | +0.25 x (1 - t_self / T) | prover seconds of the leg that proved the cut |

Limits, stated plainly. `next` is a proxy for "it shortened the next leg": a leg stops at the first disjunct it
proves, so the stored legs hold no counterfactual time without the cut. `core` and `used` say that one stored proof
used the cut, not that the cut was necessary.

## 3. Weight and baseline

    w = clip( exp((R - b) / tau), 1/c, c ) / (number of laws whose rows share the target)^alpha
    defaults: tau 1, c 4, alpha 0.5; then the per-law cap (section 4); then the mean weight is set to 1.

**Baseline.** `b` is the mean reward of the certified cuts of the *other* laws at the same depth (cuts known when
the cut was proposed: 0, 1, 2, 3+). Leaving the row's own law out keeps `b` independent of the row. It removes the
part of the reward that only reflects depth, so the weights compare a cut with its peers.

**Why the weight is never negative, and what the baseline is not.** In the policy gradient
`E[(R - b) grad log q]` the baseline costs nothing only if *all* samples enter, including the unproved ones with
`R = 0`, which would get the weight `-b`: training on uncertified output, forbidden by A3. With the unproved
samples left out, weights `(R - b)` on certified samples ascend `E[(R - b) 1_cert] = E[R 1_cert] - b q(cert)`: a
baseline then trades certified mass against usefulness. The rule therefore keeps every weight at or above `1/c > 0`:
each certified cut is pushed up, never down, which is what T12.3 needs (mass on valid candidates bounds effort),
and the useful ones are pushed up more. A constant baseline cancels in the normalisation; only the dependence on
depth acts.

**Use by the trainer.** `p8.lora8` has no weight field. `ttt8.materialise` copies each row
`max(1, round(weight x 4))` times (stochastic rounding), so the unmodified trainer samples in proportion to the
weights. The patch (section 5) uses the weights directly.

## 4. Diversity: how the collapse of phases 6 and 7 is prevented

Phases 6 and 7 imitated one generator on 141 to 402 rows and trained to a loss near zero (INVARIANTS B3). Measures:

1. **Cap per law**: at most `cap_rows = 8` rows per law, chosen *distinct target first* (every distinct cut gets one
   row before any cut gets a second context), and a law's total weight is at most `cap_law_weight = 6` mean rows.
2. **Several targets per prompt are kept**: cuts proved from the same state stay as separate targets of the same
   prompt, so the optimum of the loss is their weighted mixture, not one mode.
3. **Target-frequency discount**: a lemma that is a cut of n laws has its weight divided by n^0.5.
4. **Replay mixture** (`ttt8.mix`): self-generated rows carry at most `frac = 0.25` of the sampling mass; the rest is
   the round-0 corpus (certified Vampire proofs of other non-target laws).
5. **Bounded training**: warm start from the previous adapter, at most 3 passes over the new rows, plus the
   retention gate of section 5. No training to zero loss.
6. **A metric that is watched** (`ttt8.diversity`, from `texts_r*.json`, per round, mean over prompted laws):
   `distinct` (distinct valid candidates among k proposals, canonical text as `p8.arm8` dedups), `distinct_frac`,
   `hill1` (effective number of candidates, exp of the entropy), `top1_share`, `novel_frac` (new for that law) and
   `cross_law_shared_frac` (same candidate for two or more laws: template collapse).
   `ttt8.collapse_alarm(new, ref)` compares two runs at the same round and k and raises the alarm when `distinct` or
   `hill1` falls below half of the reference (the phase-6 collapse was 14.3 / 207). An alarm means: do not continue
   from that adapter.

## 5. Retention anchor (paper D12.8) and the stopping rule

**Penalty.** `ttt8.kl_to_frozen(logits_new, logp_frozen)` is the paper's `l_ret`: the mean over retention positions
of KL(frozen || new). `freeze_topk` / `kl_to_frozen_topk` are the cached form (top-64 tokens of the frozen model plus
one bucket for the rest); by data processing it is a lower bound of the full KL, so it is a penalty and never a
certificate. Because round r starts from the frozen adapter, the frozen distribution is computed once at step 0 with
no second model in memory.

**Stopping rule.** The KL does not bound verified success (paper P13.5). The rule uses the quantity the Lean theorem
is about. For retention prompt j with certified set V_j (`ttt8.retention_sets`, from `step_rows_dev.json` or earlier
certified cuts): Q_j = mass of V_j under the frozen adapter (`cert_mass`, teacher-forced sequence probabilities),
Q'_j under the adapter in training. `ttt8.retention_gate`:

    eps = max_j [ logit(Q_j) - logit(Q'_j) ]_+          over prompts with Q_j >= q_min (default 1e-6)
    CertifiedProjection.lean (success_drop_B1, mean_success_drop_B1) [K]:  Q_j - Q'_j <= tanh(eps/4)
    mean drop <= ( n_kept x tanh(eps/4) + sum of the excluded Q_j ) / n
    stop when eps > 4 artanh(delta), delta = allowed one-draw loss (default 0.05); roll back to the last checkpoint.

The gate also reports `(e^eps - 1)/e` for any budget, which INVARIANTS B1 labels derived, not machine-checked.

**Patch for `p8/lora8.py`** (read-only this hour; the text is also `ttt8.LORA8_PATCH`; not applied, not run):

1. arguments `--init <adapter dir>`, `--ret <rows json>`, `--lam` (1.0), `--delta` (0.05), `--weights`;
2. after `m.add_lora(...)`: with `--init`, copy `A` and `B` of `<init>/lora.pt` into the LoRA parameters
   (`qwen5.load_lora` merges the adapter, so it cannot be used for a warm start);
3. before step 0, without gradient: logits of the retention rows, `freeze_topk`, and `Q_frozen`;
4. in the step: `loss = CE + lam x kl_to_frozen_topk(...)` on a retention micro-batch;
5. `--weights`: per-row weights in `batch_loss` (`reduction="none"`, divide by the sum of weight x tokens);
6. at each checkpoint: `retention_gate(Q_frozen, Q_new, delta)` into `train_info.json`; on `stop`, reload the
   previous checkpoint, save `lora.pt` from it and finish.

## 6. Test-time variant: per-law updates on the law's own cuts

In the manner of TTT-Discover (per-instance training with weights tilted toward the best results; the paper was not
re-read this hour, no network). `ttt8.ttt_plan(run)` writes one job per **unsolved law with at least 2 certified
cuts**:

- rows from that law's cuts only: the proposal context, the chain context and 2 random thinnings of the earlier
  cuts per cut (as `p8.steps8` thins proofs);
- entropic weights `w_i ~ exp(eta R_i)` with the largest `eta <= 8` whose effective sample size stays at or above
  half of the cuts, so the tilt cannot land on one cut;
- steps = min(40, 3 passes); anchor = the shared adapter, same KL penalty and gate;
- the per-law adapter is used for that law only and is identified by the sha256 of its rows and of its parent.

**Cost** (`ttt8.ledger`, invariant I6: one ledger, each second charged once, to one law): `prover` (Vampire seconds in
`states.json`), `gen` (each round's `gen_secs` split over the laws prompted), `train_share` (the shared adapter's
training seconds split over the laws of the run) and `ttt` (the law's own test-time training, charged to it alone:
the estimate before training, the measured seconds after). A job is `eligible` only if its estimate fits the law's
budget. `ttt8.break_even(D, mu0, mu)` is the paper's T9.3.

Per-law training on a target law uses only that law's own certified cuts, which A3 allows; it has to be declared in
the run's provenance, and its rows (kind `ttt`) never enter a shared adapter. The shared adapter follows
`ttt8.admissible` (section 0): `python -m p8.ttt8 rows` keeps a firewall law's cuts only from a solved,
Lean-certified chain and only with `--allow-certified-targets`.

## 7. One round, as run by the loop (after the first GPU run)

The loop driver is `p8.iterate8` (its report, `runs8/agents/iterate/REPORT.md`, has the exact commands of rounds 0,
1 and 2). With `--weighting ttt --new-frac 0.25 --warm-start` one round is: sample with adapter r (`p8.arm8`), Lean
certificates (`arm8.certify`), harvest (`ttt8.cut_facts` + `build_rows` + seq rows), merge (`admissible`,
`materialise`, `mix`), train adapter r+1 (`p8.lora8`, resumed from adapter r's checkpoint); `ledger.json` after every
stage. Standalone tools on any run directory:
1. `python -m p8.ttt8 metrics --runs <run> --out <dir>`; compare with the round-0 run by `collapse_alarm`.
2. `python -m p8.ttt8 rows --runs <runs> --base runs8/data/step_rows.json --frac 0.25 --out <dir>`.
3. `python -m p8.ttt8 plan --runs <run> --secs-per-step <measured> --out <dir>` for the per-law jobs.

Measured on stored NON-TARGET runs at the takeover (`runs8/agents/ttt-design/review/`, from the smoke run and three
dry-loop arm runs): 60 certified cuts, 0 dropped as uncertified, 70 rows on 10 laws, 56 distinct targets, weights
0.17 to 3.43, ESS/n 0.54, max law share 0.12 (`ttt_rows_info.json`); the depth baseline did NOT reduce the variance
here (0.902 before, 0.907 after: `var_reward`, `var_reward_minus_baseline`). Distinct valid candidates per law
(`diversity.json`): 15.4 and 14.85 of 16 for the symbolic proposer (dry loop, rounds 0 and 1), 15.5 and 15.83 of 16
for the 50-step Qwen3-0.6B smoke adapter of 2026-11-13 (6 laws, 2 rounds; a smoke test, not an arm).

## 8. Untested, and known gaps

- **GPU: nothing ran.** No adapter was trained on these rows. The KL functions ran on CPU tensors of shape 5 x 50
  only. The `lora8` patch is a description. Whether the weights, caps and mixture keep diversity is a prediction.
- **No LoRA run has produced a cut yet.** The row builder was exercised on synthetic run directories and on one
  stand-in run with real Vampire refutations (`runs8/agents/ttt-design/oracle_demo_s0`, a proposer that replays stored
  proof lemmas of non-target laws). That run has no solved chain, so `core` and `chain` were exercised by the
  synthetic tests only.
- Cut-level Lean certificates for unsolved laws do not exist: rows from them are checker-accepted, not verified.
- The constants (2.0, 1.0, 0.25, 0.5, 0.25, tau, clip, caps, frac, delta) are untuned; the baseline was not useful on
  the one stored sample (section 7).
- Lean compile time: `p8.arm8.certify` does not record it per law; the loop ledger charges the wall time of the
  certify stage (`lean_seconds`).
- The per-law test-time trainer does not exist; `ttt_plan` only writes the jobs, and the ledger reads their seconds
  from `r<r>/ttt_secs.json` once a GPU runner writes it.
- With `--weighting ttt` the harvest of a SOLVED law gives rows from both contexts and the seq rows; on the dry loops
  this was exercised (`runs8/agents/iterate/loops/dry4`), on a LoRA run it was not.
