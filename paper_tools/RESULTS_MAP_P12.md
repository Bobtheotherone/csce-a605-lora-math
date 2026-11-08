# Phase 1–2 results → stored files (survey 2026-11-08 07:00, for paper v2; every number must be script-computed)

Abbreviations (paths relative to lab/): **L1** = `protected/ledger/fresh_results.jsonl`, **L2** = `protected/ledger2/fresh_results.jsonl`
(one JSON record per line; select by `track` and `set`); **BR** = `bursts/results/` (also holds copies of ledger records:
`confirm_{R,T,F}_setN.json`, `confirm2_*_set0.json`, `replicate2_*_set1.json`).

Reading rules:
- **L1 sign convention:** `arms[X].vs_inc_gain` = mean(incumbent loss − X loss); `vs_inc_frac_pos` = Pr[X better].
- **L1 verdicts are unusable** (00:35 ordering bug: the new candidate is stored as `incumbent`, every record says
  "NOT CONFIRMED"). Recompute acceptance from the previous incumbent's control arm: gain ≤ −0.03 and frac_pos ≤ 0.10.
- **L2 roles depend on mode:** `confirm` → `incumbent` = P0, `candidate` = new model; `replicate` → `incumbent` = promoted
  model, `baseline` = P0.
- Do not parse CANDIDATE.json / FALLBACK.json / state.json `tracks.*.fresh` (numbers inside prose strings).

| Result | Prose | File | Key | Match |
|---|---|---|---|---|
| R:B baselines random / zero-shot Z0 / Z0+cm profile / Z0+T6.4 / P0 | 1.766/1.795/1.839/1.228/1.171 | state.json | `baselines_R_B.*` | yes (MLR only) |
| C1 fresh R0 + controls P0/Z0H/N1 | 0.550 p@1 .540; 1.193/1.214/1.167 | L1 R/0 | `arms.incumbent.{mean_loss,p@1}`, `arms["control:P0"/"control:Z0H"/"control:N1s3"]` | yes |
| C1 vs P0 gain/Pr/q10 | 0.643/0.00/0.724 | L1 R/0 | `control:P0.vs_inc_{gain,frac_pos,q10}` | gain yes; **q10 NO: 0.724 is the 90th pct; true q10 0.559** |
| K1 fresh R1; C1, shuffled, P0 | 0.106/.890; 0.455, 1.303, 1.292; gain .349 | L1 R/1 | `incumbent`; `control:B006f3`, `control:K001n`, `control:P0` | yes; "q10 .411" flipped (true .288) |
| K2 fresh R2; K1; shuffled=P0 | 0.033/.958; 0.064; 1.229; gain .031 | L1 R/2 | `incumbent`; `control:K001f`; `control:K006n`/`control:P0` | yes; "q10 .043" flipped (true .020) |
| K2 replication R3; K1; K3 | 0.042/.954; 0.098; +.056; K3 .037 (+.005, P .73) | L1 R/3 | `incumbent`; `control:K001f`; `control:K010f` | yes |
| C1 transfer T0/T1/T2 | .995 v 1.167 (+.172, Pr .06); 1.081 v 1.381 (+.300); 1.264 v 1.277 (+.013, Pr .42) | L1 T/0–2 | `incumbent.mean_loss`; `control:P0.*` | yes |
| pooled transfer | +0.11 ± 0.05, Q≈5.3 | derived L1 T/0–2 | inverse-variance, SE=(q90−q10)/2.563 | yes (0.115 ± 0.052, Q 5.31) |
| F1 fresh error F0/F1 | .123 v .649 (N2 .740); .122 v .664 (.735) | L1 F/0, F/1 | `incumbent.mean_loss`; `control:Z0`, `control:N2s3` | yes |
| F1 on F:B acc, explosion, non-classical, depth 1–4 | .889; 45/45; 98/98; .982/.896/.782/.743 | BR/F007.json | `eval["F:B"].acc`, `acc_by_slice.*`, `n_by_slice.*` | yes (search fold B, NOT fresh; "88% with 45/45" mixes fresh .877 with this slice) |
| depth-5/6 probe | .617/.585; zero-shot .295 | BR/probe_depth.json | `F1.eval_d5/d6`, `Z0.eval` | yes |
| F cross-fit; F2 | +.552/+.535; .893 (+.004, P .67) | BR/F007_crossfit.json; BR/F017.json | `fold_*.gain`; `eval["F:B"]` | yes |
| exact retention null-space (2 prompts) | 2.3e-4; .084, 95.2%; FDE .589 | BR/F009.json | `train.retention.in_Xold.max_abs_dlogit`; `held_out.{mean_max_abs_dlogit,T11.9_margin_certified}` | yes |
| plain / 8-prompt / bf16 arms | 1.93,.881,32.8%,.602 / 1.1e-3,.013,100%,.501 / .104 | BR/F008, F010, F004 | same keys | yes (held-out n = 64/56/62) |
| consolidation θ1 MLR | .4486/.4534/.4800 | BR/F011–F013 | `eval["R:B"].MLR` | yes |
| consolidation θ0, deltas | .4544; +.006/+.001/−.026 | runs/B006/loss_RB.json restricted to ids of runs/F01x/loss_RB.json | mean | yes (derived) |
| scaling curve + failed law | table; LOO errors .056/.051 | BR/S009.json | `rows[].{n_tasks,K1_MLR,K2_MLR}`; `K*_MLR_law` | yes |
| GP scorer S005/S006 | .1045 v .157 (+.053); reverse +.027 | BR/S005.json, S006.json | `MLR_A_fitB`, `K1_MLR_A`; `held_out.gain` | yes |
| countermodel memory ph1 | P0 1.171→.850; K2 .111→.062 (+.049, q10 .040); 0 unsound | BR/K007.json (K008 online) | `fitA_evalB.{P0,K2}.{MLR_with_memory,gain,q10}`, `unsound_prunes` | **.850 NO: stored .8495 → .849** |
| K3 cross-fit | +.0555/+.046 | BR/K010_crossfit.json | `fold_*` | yes |
| RL k=4/16, counterfactual obj., T6.4 probe | 1.178/.815; Sens .952 v .524; .593→.125 | BR/B035, B041 (calls B034+B035=5,216), B043 vs B004, probe_t64.json | `eval["R:B"]`, `train.rl.*`, `.counterfactual` | yes |
| D1 vs C1; D1 transfer cross-fit | .419 v .468; 1.064 v 1.119; +.055/+.088 | BR/B039, B006, B007; B039_crossfit.json | `eval.*.MLR`; `fold_*.gain` | yes, but +.088 used the wrong fold's C1 (erratum 04:06); same-fold ≈ +.098 |
| longer training; zero-shot 1.7B | .876–1.022; 1.276 | runs/B030–B033, B032x6 loss_T.json; BR/B029.json | mean / `eval.T.MLR` | yes |
| phase-2 baselines | grid | BR/baselines2.json | `[model][set].{MLR,p@1}` | yes |
| R2 fresh 0 | .082 v 1.177 (+1.095, q10 1.046); K1p2 .126 | L2 R2/0 | `arms.candidate.MLR`, `arms.incumbent.MLR`, `primary.*` | yes |
| R2 fresh 1 | .071 v 1.172 | L2 R2/1 | `arms.incumbent.MLR`, `arms.baseline.MLR` | **NO: 1.17145 → 1.171** (also in CANDIDATE.json) |
| T2 fresh 0 | .976 v 1.247 (+.271, q10 .212); C1 1.123; Z0H 1.089; N1 1.462 | L2 T2/0 | `candidate`, `incumbent`, `control:B006f3`, `control:Z0H`, `negative:N1s3` | yes |
| T2 fresh 1 | .958 v 1.207 (+.249); Z0H 1.105; C1 1.107; N1 1.394 | L2 T2/1 | `arms.*.MLR`; `primary.gain` | yes |
| D1 vs untrained, set 0 (post hoc) | +.113 (Pr .989); PART16 +.158; TERN5 +.026; vs C1 +.147 | BR/pairwise_T2_0.json | `["candidate better than control:Z0H"].{all,PART16,TERN5}` | yes |
| D1 vs untrained, set 1 (pre-registered) | +.148 (q10 .075); +.167/+.124; vs C1 +.150 | BR/pairwise_T2_1.json | `["incumbent better than control:Z0H"]` | yes (L2 bootstrap seed 7 gives q10 .071) |
| family diversity fold A | 1.187 v 1.059; .970 v 1.021 (+.052); +.102/−.027 | BR/D204, T201, D2c4, D1c4 | `eval.T2.{MLR,MLR_by_family}` | yes (Pr, q10 prose-only) |
| family diversity fold B | 1.055 v .942 (−.114); as-run +.004 | BR/D2c4x7 vs BR/T201x; BR/D2c4_crossfit.json | `eval.T2.MLR`; `fold_B_to_A` | yes (stored .9415) |

Only in prose (no stored file): phase-1 baseline p@1; zero-shot WORD8 1.964; FDE zero-shot .304; zero-shot explosion 0/45
and non-classical 0/98 (zero-shot F:B accuracy .337 derivable as 1 − (F001 err + vs_incumbent.gain)); Lemma S1/S2 numeric
checks (300k adversarial run, K1 tightness 92.4%, C1 tightness 45–64%; S002.json `references_fresh.sharp_full.violations
= 594` is the pre-fix rounding bug, not a result); S005 Pr/q10; memory-vs-data curve (+.124 at 390 → +.022 at 3,056);
all R2 memory results (+.073, per family, power check); family-diversity Pr; consolidation q10/q90; benchmark sizes
(12,629 / 21,917 tasks, pools); library versions, steps/s; Lean compile status.

Per-item losses: `protected/ledger2/fresh_items_{R2,T2}_{0,1}.json` (`ids`, `clusters`, `losses[arm][]`) → full
re-bootstrap with `protected.metric.cluster_paired_bootstrap` (2000; seed 7 gate2, seed 0 pairwise).
`runs/<id>/loss_{RB,RA,T,FB,FA,R2B,R2A,T2,T2TERN5,T2PART16}.json` = {task_id: ln rank} (0/1 for F), no cluster labels.
Phase-1 fresh per-item losses NOT stored (L1 has gain, frac_pos, q10, q90 only).
Curves: `runs/<id>/train_hist.json` ({step, loss, …}, local steps; global offset BR/<id>.json `train.global_step_start`,
`parent` links segments). Eval vs steps: C1 B002/B004/B005/B006 (79/163/263/363 steps); D1 B036–B039; chains B009–B022;
WORD8 transfer B007, B030–B033 (363→763 steps); F1 F001/F002/F006/F007; F2 F014–F017; T2 T201→D1c4, D204→D2c4.
Scaling BR/S009.json; FDE accuracy by depth F007.json + probe_depth.json.
Timings: each BR/<id>.json has compute_s, eval_s, train_s, total_s, peak_mem_gb, train.hit_time_cap. GPU/resource limits:
state.json project.resource_limits. runs/F005/loss_FB.json is a leftover — do not use.
