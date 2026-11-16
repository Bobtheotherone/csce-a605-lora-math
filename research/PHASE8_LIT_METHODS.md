# Phase 8: methods from the literature for the lemma-chain loop

Agent `lit-methods`, one-hour development push of 2026-11-13; reviewed and completed at the takeover of 2026-11-16
(learning-loop bundle). The time stamp at the end of this file is appended by `Get-Date`. This file surveys METHODS
only. No target law was read, run or analysed, and no construction, witness or proof of a specific law is relayed
from any source.

Takeover review (2026-11-16): the local numbers of section 1 were re-read from the stored files (they match); the
abstract pages of TTT-Discover, GPT-f, Rawson et al., EvoTune and Hetzl et al. were fetched again (title, authors and
the method at abstract level confirmed; details beyond the abstract stay marked as not re-verified); the survey's
missing topic, cut introduction, was added to R2; the IWIL paper of R7 could not be fetched (HTTP 502). Section 5
lists what is still unverified.

How to read it:

- **Source says** = what the cited page says. Most pages were read through a fetch tool that returns a short
  summary of the page, so every "source says" line is a paraphrase of that summary; I did not read the full texts.
- **Inference** = my own conclusion for this lab. It is not in the source.
- **Local** = a number measured in this hour on NON-TARGET laws; the file under `runs8/agents/lit-methods/` is named.
  All local runs: 5 non-target trivial laws from `runs8/data/proof_rows.json` (stored proof time 1.74 to 1.93 s),
  Vampire 5.1.0, 3 s per problem, 2 workers, on a CPU shared with about 33 agents. Five laws is an anecdote, and the
  times are noisy; treat the local numbers as leads to re-measure, not as results.

## 1. Local measurements that the ranking leans on

| question | result | file |
|---|---|---|
| Direct proof `law |- x = y`, clean strategy D10 | 5 of 5 proved, 11.46 s in total | `opt_probe_summary.json` |
| Same, with 3 lemmas of the stored proof given as axioms | 5 of 5, 0.16 s in total; the refutation uses a given lemma in 5 of 5 | `opt_probe_summary.json` |
| ONE cut at relative depth 0.1 / 0.3 / 0.5 / 0.7 / 0.9 of the stored proof, both legs charged (`law |- W`, then `law + W |- x = y`) | 25 cuts: both legs proved for 6, cheaper than the direct proof for 4, best gain a factor 3.38 | `chain_probe_table.json` (key `total`), `cut_probe_table.json` |
| DENSE chain of 5 cuts (the same depths), 6 legs per law | 26 of 30 legs proved; 1 of 5 chains complete (1.66 s against 2.5 s direct); in the other 4 chains exactly one leg times out and every other leg takes at most 1.18 s | `chain_probe_table.json` |
| The 4 timed-out legs (goal = a lemma) under other configurations | D10 at 5 s: 1 of 4; LRS: 0; D10 with LPO: 0; `--mode casc` at 3 s: 2; D10 with `-tgt ground`: 3 of 4 in 1.4 s total; D10 with `-tgt full`: 3 of 4 in 1.22 s total | `hardleg_probe_table.json` |
| Replay: equations harvested from the `-tgt ground` proofs, re-proved as cuts by clean D10, then the hard lemma | harvested 1, 3 and 0 equations; hard lemma bridged for 0 of 3 | `replay_probe_table.json` |
| `-nwc 1 / 3 / 10` on `law |- x = y` | same median proof size as D10 (48 core steps); 5, 4 and 5 of 5 proved | `opt_probe_summary.json`, `opt_probe_table.md` |
| `-sos on` on `law |- x = y` | 0 of 5: Vampire gives up at once (incomplete strategy) | `opt_probe_table.md` |
| `-tgt ground` on `law |- x = y` | 4 of 5 proved; per-law proof sizes equal to D10's on those 4 | `opt_probe_table.md` |
| `-to lpo` on `law |- x = y` | 4 of 5; different proofs (median 43 core steps against 48) | `opt_probe_summary.json` |
| `-si on --random_seed 7` | 5 of 5; proofs 2 to 3 steps longer (a `rectify` step appears) | `opt_probe_table.md` |
| Lemmas with TPTP role `hypothesis` instead of `axiom` (with `-nwc 3`) | no difference: 5 of 5, same median proof size (21) | `opt_probe_summary.json` |
| Lemmas with TPTP role `claim`, AVATAR on | accepted by Vampire 5.1.0 (the proof shows `claim_definition` and AVATAR splits on the claim); 3 of 5 proved in 3 s; the proof is not in the unit form that `p8.tptp` parses | `opt_probe_summary.json`; proof text in `opt_probe.jsonl` |

Inference from these rows (5 laws, so a lead only):

1. Lemmas given for free help a lot, but a single lemma that must itself be proved rarely pays: the search effort
   is not spread along the proof. It sits in one jump. The valuable proposal is the lemma on the far side of that
   jump together with what makes the jump short. The proof index of a lemma says little about its value.
2. When the goal is a lemma and not `x = y`, Vampire's Twee goal transformation is the one option here with a large
   effect. All CLEAN strategies of `p8.tptp` switch it off.

## 2. Ranked recommendations (12)

### R1. Turn on the Twee goal transformation for lemma legs, and teach the certificate generator to read its proofs

- Source: Vampire option list, <https://github.com/vprover/vampire/blob/master/Shell/Options.cpp> (read through
  <https://raw.githubusercontent.com/vprover/vampire/master/Shell/Options.cpp>). Source says: option
  `twee_goal_transformation` (`-tgt`: off, ground, full) adds definitions for subterms of the conjecture, for
  goal-directed equational reasoning. ALPS's prover portfolio also contains Twee itself (R8's source).
- Local: 3 of 4 legs that D10 does not prove in 3 s (1 of 4 in 5 s) are proved in 0.24 to 0.65 s each with `-tgt`.
  On `x = y` the option changes nothing (the goal has no subterms).
- Changes in p8: `p8.tptp.CLEAN` gets a strategy `D10T` (D10 with `-tgt ground`), used by `p8.chain.legs` for legs
  whose proved disjunct is a lemma. `p8.lean_cert` / `p8.tptp._parse_term` must accept the definition symbols that
  the transformation introduces and inline them. Until then a `-tgt` proof is "prover-accepted", not certified.
- Cost: no GPU. Parser work, perhaps 1 to 2 hours (my estimate). One extra strategy per leg: at most `b` seconds.
- Test on non-target laws: (a) the 11 solved chains of the notebook entry of 17:27 and all legs of chains on
  `runs8/sets/dev.json` ids below L0300: legs proved with and without `D10T` at equal seconds; (b) every `D10T`
  proof must compile to Lean before the strategy is trusted.
- Not verified: I read the master branch of the option file, not the 5.1.0 tag. I did not look at what the `-tgt`
  proofs contain; the replay row above only shows that they contain almost no universally quantified equations.
  Whether `multi_problem` (a disjunction of goals) works with `-tgt` is untested.

### R2. Train the proposer on cuts labelled by measured utility, with the bottleneck lemma as the main target

- Sources: Rawson, Wernhard, Zombori, Bibel, "Lemmas: Generation, Selection, Application",
  <https://arxiv.org/abs/2303.05854> (abstract re-read 2026-11-16: learned lemma generation for provers, tested on
  condensed detachment problems); Trinh et al., AlphaGeometry, <https://www.nature.com/articles/s41586-023-06747-5>;
  cut introduction: Hetzl, Leitsch, Reis, Weller, "Algorithmic Introduction of Quantified Cuts",
  <https://arxiv.org/abs/1401.4330> (abstract read 2026-11-16), and its follow-ups "Introducing Quantified Cuts in Logic
  with Equality" (IJCAR 2014) and "On the Generation of Quantified Lemmas" (J. Autom. Reasoning; both found by search,
  not read).
- Source says (Hetzl et al., abstract): from a cut-free proof, compute a compressed representation of the terms it
  uses, derive cut formulas that realise the compression, and build a proof with those cuts, which can be
  exponentially shorter. Inference: a stored lemma that a refutation core uses many times is the cut-introduction
  analogue of a "bottleneck" target; the use count is already computable from `p8.tptp.refutation_core` (a cheap
  label beside the measured utility below).
- Source says (Rawson et al.): the training target of a lemma is its utility, measured by re-proving the problem
  with the lemma added and taking the normalised change in inference steps (a harmful lemma gets -1); this measure
  worked better than size proxies; the top-ranked lemmas go to the prover as additional axioms; Vampire rose from
  263 to 283 of 312 problems at 30 minutes. Source says (AlphaGeometry, from a search summary): the model is
  pretrained on all synthetic proof steps and fine-tuned on the auxiliary constructions, which are found by
  traceback as the part of the premises that the conclusion does not mention; 9 % of the synthetic proofs have one.
- Inference: `runs8/data/step_rows.json` treats every lemma of a Vampire proof as an equally good target. Section 1
  says that most of them are worthless as cuts. Label each lemma W of each stored proof with the prover seconds of
  `law + earlier cuts |- W` and `law + cuts + W |- x = y`, and define the bottleneck as the leg that dominates.
- Changes in p8: `p8.provedata` writes `leg_secs` and `utility` per lemma; `p8.steps8` weights or selects rows by
  utility (pretrain on all rows, fine-tune on bottleneck rows, as AlphaGeometry does with auxiliary points).
- Cost: CPU only. Two prover calls per lemma. Restrict to laws whose stored proof needs measurable time; that
  count was not computed in this hour.
- Test: on held-out non-target laws (dev ids below L0300 and `step_rows_dev.json`), compare prover seconds and
  solved chains for cuts ranked by the utility-trained adapter against the present adapter at equal samples.

### R3. Proof sketches: candidate cuts from proofs of special cases and of related non-target laws

- Sources: Prover9 manual, hints, <https://www.cs.unm.edu/~mccune/mace4/manual/2009-11A/hints.html>; Kinyon, Veroff,
  Vojtechovsky (loops), <https://cs.du.edu/~petr/data/papers/loops_with_abelian_inner_mapping_groups_mccune.pdf>
  (search summary only); Goertzel, Jakubuv, Schulz, Urban, ProofWatch, <https://arxiv.org/abs/1802.04007>.
- Source says (manual): a derived clause matches a hint when it subsumes the hint; matching clauses are selected
  first and escape the weight limits; hints lose influence each time they match (`degrade_hints`); `prooftrans`
  turns the proof of an easier theorem into the hint list for a harder one. Source says (ProofWatch, search
  summary): several watchlists, one per related proof, with the completion ratio of each used to follow the most
  completed proof.
- Inference: Vampire has no hint list (none found in the option file). The sound substitute here is p8's own
  mechanism: a sketch lemma is a CANDIDATE in the multi-goal conjecture, used only after the prover proves it. A
  sketch comes from (a) the law plus an extra assumption (idempotence, commutativity, a variable identification),
  whose collapse proof is easier, and (b) the stored proofs of the nearest non-target laws, renamed. A candidate
  that does not follow from the law alone just fails. This is also the retrieval control arm that INVARIANTS A7
  requires, so it must exist anyway, and the same sketches can go into the LoRA's prompt.
- Changes in p8: a new candidate source `sketch` beside the arms of `p8.arm8` (provenance: which assumption or
  which neighbour); a completion ratio per sketch to decide which sketch to continue.
- Cost: CPU. One prover call per extra assumption and law, then the usual legs.
- Test: non-target dev laws below L0300 that the 3 s tier does not prove and the 20 s tier does
  (`runs8/probe/triv_tier1.jsonl`, `triv_tier2.jsonl`): does the 3 s clean strategy solve them with sketch cuts?
- Not verified: Veroff's own slides (<https://www.cs.unm.edu/~veroff/CTU2019/intro.pdf>) could not be read by the
  fetch tool. A sketch arm that solves a law is a symbolic result, not a LoRA result.

### R4. Test-time training on one law, with a max-seeking objective and reuse of chain states

- Source: Yuksekgonul et al., "Learning to Discover at Test Time", <https://arxiv.org/abs/2601.16175> (abstract re-read
  2026-11-16: reinforcement learning at test time on the problem being solved, aimed at one best solution rather than
  a good average; the details below come from the 2026-11-13 reading and were not re-verified).
- Implemented on the CPU side since: `p8.ttt8.ttt_plan` (per-law jobs on the law's own certified cuts, entropic
  weights with an effective-sample-size floor, cost charged to that law in the loop ledger of `p8.iterate8`).
- Source says: the model is trained by reinforcement learning on the single test problem; the objective is
  entropic (attempts weighted by exponentiated reward) with a temperature set per state through a KL constraint;
  start states are chosen by a PUCT-like rule whose value is the MAXIMUM reward among children; LoRA rank 32,
  50 steps of 512 rollouts; in the ablation, dropping the training, the reuse or the adaptive temperature each
  loses most of the gain, and the expected-reward objective is clearly worse.
- Inference: the fit to p8 is direct. State = law plus proved cuts (`p8.chain` state). Action = a proposed lemma.
  Reward must come from the exact checker only (A2, A3): 0 if unproved within `b`; otherwise a graded value such as
  the drop in prover seconds of the remaining collapse leg, with the top value for a collapse. Only proved lemmas
  are trained on; weights `exp(beta * reward)`. This is the channel in which a LoRA result would be attributable.
- Changes in p8: `p8.lora8` gains a per-law loop (sample, check, weighted update, repeat) with checkpoints;
  `p8.chain` gains PUCT selection over stored states with max-backup.
- Cost: GPU. The paper's budget (25,600 rollouts per problem on a 120B model) is far above this laptop; a first
  version might use 8 rounds of 64 proposals on Qwen3-8B. That size is my guess and is untested.
- Test: non-target dev laws below L0300 with a known slow proof (20 s or 200 s tier): solved chains with test-time
  training against plain sampling from the same adapter at equal samples and equal prover seconds.

### R5. Expert iteration over a curriculum graded by prover time

- Sources: Polu et al., <https://arxiv.org/abs/2202.01344>; Lample et al., HyperTree Proof Search,
  <https://arxiv.org/abs/2205.11491>; GPT-f, Polu and Sutskever, "Generative Language Modeling for Automated Theorem
  Proving", <https://arxiv.org/abs/2009.03393> (abstract read 2026-11-16: a transformer prover for Metamath whose
  short proofs were accepted into the main library; the abstract does not describe the iterated training, which is
  the subject of 2202.01344).
- Implemented on the CPU side since: `p8.iterate8` (rounds of sample, certify, harvest, merge, train; dry-run tested).
- Source says (Polu et al., abstract): proof search interleaved with learning beats proof search alone at the same
  compute, and statements of varied difficulty let the system climb a curriculum without ground-truth proofs.
  Source says (HTPS, search summary): online training on unproved statements raised held-out Metamath accuracy to
  82.6 %.
- Inference: the pool needs laws at every difficulty, above all laws just beyond the prover's budget. The lab has
  them: 3,141 proved non-target laws graded by stored seconds, the non-target dev laws solved only in the 20 s or
  200 s tiers, and unlimited generated laws (`p8.variants`).
- Changes in p8: an outer loop around `arm8` and `lora8`: sample cuts on unsolved non-target laws, keep certified
  chains, add their rows, retrain, repeat; report solved laws per round and per difficulty band.
- Cost: GPU per round (the phase-7 clause LoRA took 1,989 s for 300 steps; INVARIANTS B4), CPU for the legs.
- Test: the curve of newly solved non-target laws per round, against the same number of samples from round 0.

### R6. Keep the proposer diverse while it learns from itself

- Source: Surina et al., "Algorithm Discovery With LLMs: Evolutionary Search Meets Reinforcement Learning" (EvoTune),
  <https://arxiv.org/abs/2504.05108> (abstract re-read 2026-11-16: the LLM is the search operator of an evolutionary
  loop and is fine-tuned by RL while the search runs; the KL details below are NOT in the abstract and were not
  re-verified).
- Source says: the search operator is fine-tuned inside the search; the objective is regularised by a forward KL
  term, which found better and more distinct programs than a reverse KL term in their ablation; each update trains
  on the high-scoring outputs of all phases and restarts from the base model; the database is island-based.
- Inference: this lab measured the failure that these choices guard against (INVARIANTS B3: 207 distinct hints per
  law for the base model, 14.3 after LoRA).
- Changes in p8: in the R5 loop, retrain from the base model each round; add a KL-to-base term or stop early
  (checkpoints exist); always sample from base and adapter and pool the candidates; gate each round on the number
  of distinct parsed lemmas per law at a fixed sample count.
- Cost: none beyond R5, apart from one extra sampling pass for the base model.
- Test: distinct proved cuts per non-target dev law per 64 samples: base, adapter, pooled.

### R7. Speculative cuts in one prover call: the `claim` role with AVATAR, as a filter only

- Source: Chvalovsky, Suda, Urban, "Neural Conjecturing for Saturation Theorem Provers" (IWIL 2026),
  <https://easychair.org/publications/paper/HcmX> (the page returned HTTP 502 at the takeover on 2026-11-16: authors,
  venue and numbers are from the 2026-11-13 reading only).
- Source says (abstract and search summary): a cut is accepted when the prover proves both branches; running two
  proofs is expensive, so cuts are given to Vampire as AVATAR claims through the TPTP role `claim`; with them
  Vampire proved 501 hard Mizar problems that neither Vampire nor E had proved.
- Local: the role works in Vampire 5.1.0 (section 1). With TRUE lemmas as claims it proved 3 of 5 laws in 3 s; the
  same lemmas as axioms gave 5 of 5 in 0.16 s. The AVATAR proof does not translate with `p8.lean_cert`.
- Inference: `p8.chain`'s multi-goal leg already is a sound cut. Claims add one thing: many unproved candidates in
  a single call, with the refutation showing which were used. Use that to rank candidates before clean legs.
- Changes in p8: an optional pre-pass in `p8.chain.legs`; nothing in the certificate path.
- Cost: one call of `b` seconds per law and round. Untested: claims that are hard or useless (the realistic case).
- Test: non-target dev laws: clean legs spent per solved chain with and without the pre-pass.

### R8. Put prover-derived waypoints into the prompt (ALPS's own finding)

- Source: Xie, Ye, Zhang, ALPS, <https://arxiv.org/abs/2608.15979> (HTML version, first 100,000 characters).
- Source says: on the trivial side the model returns a chain of terms, and the harness matches the steps, bridges
  short gaps and builds the Lean proof; a "waypoint" is an equality that a prover has already derived from the law,
  placed in the prompt; o3 solved 6 of 63 easy laws without them and 9 with them, two other models none; up to
  three submissions with the judge's verdict as feedback. The prover portfolio is five Vampire modes (KBO and LPO),
  two E modes and Twee; raising the budget from 30 s to 600 s adds 23 triviality proofs.
- Inference: p8 inverts the division of labour (the model proposes the waypoints, the prover bridges), which suits
  a small model. Waypoints in the prompt are still cheap to add: the equations a 0.1 s saturation derives, the cuts
  already proved, and R3's sketch lemmas.
- Changes in p8: a prompt version after `p8step-v1` with a waypoint block; rows rebuilt to match.
- Cost: retraining once. The driver stores a proof only on success, so equations from an unfinished saturation
  need a new output option; I did not find or test one.
- Test: held-out rows of `step_rows_dev.json`: rank of the first proved cut with and without the block.
- Not verified: the last 9,056 characters of the paper. How many waypoints ALPS gives and from which prover is not
  stated in the part read.

### R9. Let the model propose a shape and fill it symbolically

- Source: Alhessi et al., Lemmanaid, <https://arxiv.org/abs/2504.04942>.
- Source says: a language model predicts lemma templates and a symbolic engine fills them in; this found 29 to
  39.5 % of the human-written lemmas on its Isabelle test sets, more than the neural-only variant in the case study.
- Inference: with one binary operation and few variables the fillings of a shape are few, so one sample covers many
  candidates and near-miss samples are repaired for free. Note a domain fact that changes what "filter" means: a
  law that implies `x = y` implies every equation, so candidates cannot be filtered by truth, only by proof cost.
- Changes in p8: an output mode of `p8.steps8` with holes; filling by `protected.phase5.terms5`; all fillings go
  into one multi-goal leg (the prover stops at the first provable disjunct).
- Cost: retraining with a second target format; larger disjunctions per leg.
- Test: proved cuts per 64 samples on non-target dev laws, shapes against full lemmas.

### R10. Use several proofs per law, and keep the shortest chain as the target

- Sources: Piepenbrock, Heskes, Janota, Urban, "Learning Equational Theorem Proving" (3SIL),
  <https://arxiv.org/abs/2102.05547>; ALPS (R8) for the KBO and LPO modes.
- Source says (3SIL, search summary): imitation of the shortest known solutions, stratified, in an equational
  rewriting setting from the AIM project; 70.2 % of the problems against 65.5 % for Waldmeister; together with
  Prover9, 2 seconds reach what Prover9 alone reaches in 60.
- Local: `-to lpo` gives different and slightly shorter proofs than the default ordering on 3 of the 4 laws it
  proved; input shuffling gives nearly the same proofs.
- Changes in p8: `p8.provedata` runs D10 with KBO and with LPO, keeps every distinct lemma sequence for diversity
  (R6) and marks the shortest chain per law as the imitation target; sampling is stratified by chain length.
- Cost: CPU, one more pass over the 3,141 laws at the stored time limit.
- Test: distinct lemmas per law in the rows before and after; dev loss per chain-length stratum.

### R11. A fixed library of generic waypoints as the enumerative control arm

- Source: none; this follows from INVARIANTS A7 (the best enumerative control must run at matched budget) and from
  the domain fact in R9. Inference only.
- What: a frozen, law-independent list of short equations in one operation (idempotence, the projections, constant
  product, commutativity, the smallest instances of the law's own shape), offered as candidates in the multi-goal
  leg of every law alike. It is general machinery, fixed before it touches targets; anything it settles is
  credited to the symbolic arm.
- Changes in p8: an arm `generic` in `p8.arm8` with the list's sha256 in the provenance.
- Cost: CPU, one leg sequence per law.
- Test: non-target dev laws below L0300; it is the bar the LoRA arm has to clear.

### R12. Alternate local symbolic search with retraining (PatternBoost)

- Source: Charton, Ellenberg, Wagner, Williamson, PatternBoost, <https://arxiv.org/abs/2411.00566>.
- Source says (search summary): a classical local search produces candidates, a transformer trained on the best of
  them proposes new starting points, and the two phases alternate; the method improves whatever local search it
  is given.
- Inference: the local phase here is mutation of proved cuts (instantiate, generalise, rewrite with the law by
  `protected.phase5.rewrite5`), each checked by a leg; the global phase is R5's retraining. Lowest rank: R2 to R6
  cover most of it, and the mutation operators are unbuilt.
- Changes in p8 (added at the takeover, inference): a candidate source `mutate` beside the arms of `p8.arm8` that
  offers, in the same multi-goal leg, instances, generalisations and one-step rewrites (by the law) of the cuts a law
  has already proved; what the mutations prove is harvested by `p8.iterate8` like any other cut.
- Cost: CPU for the local phase, GPU per round. Test: as R5, with and without the local phase.

## 3. Vampire options: what to use and what to drop

| option | status in 5.1.0 (local) | use |
|---|---|---|
| `-tgt ground` / `full` | accepted; large effect on lemma goals, none on `x = y` | R1 |
| `-to lpo` | accepted; different proofs | R10; a second clean strategy |
| `-si on --random_seed n` | accepted; nearly the same proofs | restarts only; low value |
| TPTP role `claim` (AVATAR on) | accepted | R7, filter only |
| `-nwc x` | accepted; no visible effect on `x = y` | drop for collapse goals; untested on lemma goals |
| `-sos on` | accepted; gives up at once | drop |
| TPTP role `hypothesis` for lemmas | accepted; same as `axiom` | drop |
| hint list or watchlist | none found in the option file | substitute: R3 |

Options named in the option file and not tested here: `-sos all`, `-s2a`, `-slsq`, `-plsq`, `-kws`, `-drc`,
forward and backward subsumption demodulation, forward ground joinability, `-lwlo`.

## 4. ALPS and Trace-Tree on the trivial side

- ALPS: see R8. Its judge takes a Lean proof of a statement that the judge generates, which is what `p8.lean_cert`
  produces. Its budget ladder (new triviality proofs 87, 8, 5, 4, 6 at 30 to 600 s) matches the lab's own tiers.
- Trace-Tree (<https://arxiv.org/abs/2609.05690>, HTML v3, first 100,000 of 142,664 characters, read only through
  a summary restricted to methods): the part read describes no method for collapse proofs and does not use the
  word "waypoint". It reports a comparison with Vampire 5.0.1, E 3.5.1 and Twee 2.6.1 at 120 s per law. The last
  42,664 characters were not read.

## 5. Not verified

- Every "source says" line is a paraphrase of a tool summary; no full text was read. Numbers quoted from sources
  (263 to 283 of 312; 6 and 9 of 63; 501; 70.2 % and 65.5 %; 82.6 %; rank 32, 50 x 512; 29 to 39.5 %; 9 %) were not
  cross-checked against the papers.
- The PDFs of ALPS, Trace-Tree and Veroff's slides were unreadable to the fetch tool. I did not open the saved
  PDF copies, because the first two contain answers for target laws.
- Twee's own paper, GPT-f (the original paper), the AIM project pages and "Teaching Vampire New Tricks" were not
  fetched. HTPS, AlphaGeometry, PatternBoost, ProofWatch and 3SIL are from search summaries.
- The Vampire option file was read on the master branch, in two parts, through a summary. The default of `-nwc`
  is unclear from it.
- All local numbers: 5 laws, 3 s, shared CPU. No Lean file was compiled by this agent. Nothing was run on a GPU.
- Takeover (2026-11-16): re-fetched abstracts only (TTT-Discover 2601.16175, GPT-f 2009.03393, Rawson et al.
  2303.05854, EvoTune 2504.05108, Hetzl et al. 1401.4330). Not re-verified: every number quoted from a source; the
  EvoTune KL ablation; TTT-Discover's PUCT reuse, rank 32 and 50 x 512; the IWIL paper (HTTP 502); the Prover9 hints
  page; the Vampire option file. No local probe was rerun (the probe scripts assert the firewall on their 5 laws).

Stamped 2026-11-16 09:54:55 (system clock, Get-Date) at the end of the takeover review (after the last edit, R12).
