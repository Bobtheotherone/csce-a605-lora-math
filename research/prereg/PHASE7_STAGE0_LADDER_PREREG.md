# Phase 7 — Stage 0 calibration ladder on Trace-Tree's 32 order-five classifications (clause channel)

Written 2026-11-12 before any arm of this ladder ran; the commit time is the record (see `NOTEBOOK.md`, where rule
K1 is also written with a clock time, as the report requires). Source of the design:
`Routes to legitimate serendipitous discovery.md`, section "Thirty-two withheld classifications decide go or stop"
and the table of kill criteria. Requested by the user on 2026-11-12 ("rediscover Trace-Tree's 32 classifications at
a matched budget, and stop if the LoRA can't beat symbolic search").

This part uses only what is already in the lab. **No download and no install.** The items that need the user's
approval (ETP, ALPS and Trace-Tree repositories, provers under WSL) would add controls, an independent judge and
more units; they are listed in §7 and are not used here.

## 1. What is already known (and why this ladder is still run)

- Phase 5 ran this ladder with the hint + completion channel. K1 triggered: every arm settled the same 2 of 16
  duality classes (`SESSION_REPORT_PHASE5.md` §4).
- Phase 6 re-implemented Trace-Tree's published mask method with the lab's own checker
  (`protected/phase6/clause6.py`). Its mask search certifies 22 of the 32 laws, 11 of the 14 new classes
  (`NOTEBOOK.md`, phase 6, 10:31). The clause-channel LLM arms of phase 6 never finished (a reboot) and were not
  re-run. **So a LoRA proposing clause programs has never been compared with symbolic search on these laws.**
- The checker and the DSL were developed against these 32 laws in phase 6. They are therefore not untouched for
  the *engine*. They remain untouched for the *proposer*: no program of a calibration or open law is in any
  training row (`tools/train6c.py` asserts it), and the in-context examples come from Table-20.1 laws only.

## 2. Units, budget, checker

- **Units.** The 16 duality classes of `record5.CALIBRATION_32` (14 new to Trace-Tree, 2 already known to ALPS).
  A class is *settled* by an arm iff the arm certifies a program for at least one of its two laws within budget.
- **Budget.** k = 128 checker calls per law for every arm (256 per class). One call = one `check_law` on one
  program. Parse failures and repeated programs cost a sample but no call.
- **Checker.** `clause6.check_law(law, program, max_branches=20000)` for every arm (the setting of the phase-6 mask
  baseline). The first certified program of each law is also run through `semantic_test` (200 trials).
- Nothing is tuned on these units: prompt p6clause-v1, the three in-context examples, the token mask, T = 1.0,
  top-p 0.95, at most 96 new tokens and the LoRA recipe are those frozen in phase 6.

## 3. Arms

| arm | what it is |
|---|---|
| S-sym | the phase-6 symbolic stream in its fixed order: masks of the law and of its dual, then masks of up to 20 generalisations of each; the first 128 calls |
| S-sym ×10 | the same with 1,280 calls, followed by greedy patching (`patch_program`, up to 2 extra clauses) from every mask; the reach audit |
| L0 | Qwen3-8B, untrained, 128 samples per law |
| L2 | Qwen3-8B + LoRA r 32, 300 steps, trained only on certified programs of non-open, non-calibration laws (`runs6/sft/clause_rows.json` and `clause_rows_patch.json`), 128 samples per law |

Not run here, and why: S0 (the lab has no uniform sampler of DSL programs; L0 is the untrained reference), L1
(from-scratch transformer; it lost to L0 in phase 5), L3 (test-time learning; not built), S2 (ATP portfolio; needs
the installs of §7; Trace-Tree's own table reports that Twee settles none of the 28 new laws, and the lab's
completion engine reproduced that in phase 5).

## 4. Rule K1 (the report's, unchanged)

D = (classes settled by L2) − (classes settled by the best non-LLM arm at matched budget, here S-sym).
**If the lower bound of D is ≤ 0, stop: report "the LoRA adds no search power here" and start no confirmation.**
The lower bound is taken from the exact one-sided sign test on the discordant classes at level 0.05, as in phase 5.

**Stated in advance.** If S-sym reproduces phase 6 it settles 13 of 16 classes (11 new + 2 known). L2 can then be
ahead on at most 3 classes, and three discordant classes give an exact p of 0.125 at best. **So K1 as written
will trigger whatever the LoRA does.** The count test on these 16 units cannot be passed; it can only stop. The
bar is not changed because of that.

**Correction after the symbolic arms ran (10:32, before any LLM arm).** The statement above assumed that the
clause channel also settles the 2 classes already known to ALPS. It does not: S-sym settles 11 of 16 classes, all
of them new to Trace-Tree, each within 2–6 checker calls; ten times the budget plus patching adds none
(`runs7s0/sym_x1.json`, `sym_x10.json`). Five classes are left: E11081/E35036, E38303/E7701, E41253/E5012 (new) and
E19966/E26105, E22619/E22634 (known to ALPS, settled by completion in phase 5 but not by clause programs).
So L2 can be ahead on up to 5 classes, and K1 **can** be passed, but only if L2 settles all five and loses none
(five discordant classes, exact p = 1/32 = 0.031). Four of five gives p = 0.0625 and K1 triggers. The rule itself
is unchanged.

## 4a. Amendment S0-A1 (2026-11-12; unit list built at 10:41:05; the commit time is the record): ALPS units

**Before any LLM arm ran, and before any arm of any kind ran on the new units.** The LoRA arms that were queued
were stopped at 10:35 (`tools/stage0_chain.ps1` killed before it started them; no adapter was trained).

- **The user's decision (2026-11-12).** "Approved: ETP repo, ALPS, Vampire 5.1.0 (Windows build). Not yet:
  Trace-Tree (only later, quarantined so that only the control script reads it, and never in your view or in
  training), Twee, E, Prover9/Mace4. Before any LLM ladder arm runs: hold the queued LoRA arms, add ALPS
  known-answer laws as extra ladder units in a dated pre-registration amendment, and re-state K1's power with the
  new unit count."
- **Downloaded at 10:37–10:38** into `external/` (git-ignored): ALPS commit e831af76 (30 MB on disk); ETP, shallow
  clone of commit 8b87204d (431 MB on disk); Vampire v5.1.0 `vampire-Windows-X64.zip`, 28,343,671 bytes, sha256
  B98D0C6B…15DE33. The on-disk sizes of the two repositories are larger than the git sizes quoted when the
  approval was asked (1.7 MB and 165 MB).
- **What an ALPS known-answer law is.** `corpus/austin_laws.jsonl`: 262 laws that ALPS proved Austin (an infinite
  model exists and no nontrivial finite one), in 195 logical classes. The answer "a model exists" is known; the
  clause channel has to find one of its own.
- **Firewall.** `tools/alps_extract.py` (standard library, run with the isolated interpreter) copies only the law
  text, the class id and the representative flag. The fields `model_witness`, `witness`, `cert`, `cert_id`,
  `baseline_resolution` and `gold` are never copied, printed or read by the agent, and reach no prompt and no
  training row. The L2 training recipe and data are unchanged (phase-6 rows only).
- **Unit rule (mechanical; `python -m tools.ladder7 units` → `runs7s0/units_alps.json`).**
  1. ALPS classes that share a duality class are merged: 195 classes → 172 units.
  2. A unit is dropped if any of its laws has the duality class of a law in the L2 training rows or the three
     in-context examples (6 units), or of an order-five law listed in `record5` (3 units), or if its
     representative is not of the clause-channel shape (0 units). 163 remain.
  3. The units are ordered by sha256("s0|alps|" + representative law) and the first **128** are used
     (8 with six operations, 61 with seven, 59 with eight). The cap is for cost.
  4. Each unit is tried as two laws, the ALPS class representative and its dual, with k = 128 per law for every
     arm, as for the calibration classes. A unit is settled iff a program is certified for either law.
- **Units now.** 16 calibration classes + 128 ALPS units = **144**. K1 is applied once, to all 144; the two
  sources are also reported separately.
- **Limits, stated now.** (i) These laws were derived by ALPS from the known Austin laws, so they are closer to
  the L2 training laws than Trace-Tree's are; exclusion is by renaming and duality plus ALPS's own classes, not by
  logical equivalence. (ii) Unlike Trace-Tree's 28, ALPS's Austin proofs are from August 2026 and their status as
  "after the model's training data" has not been checked. (iii) Vampire is not an arm here; it is downloaded for
  the checker-reproduction step of Stage 0 and has not been run.
- **K1's power, re-stated for 144 units.** K1 looks only at discordant units. Let a = units settled by L2 and not
  by S-sym, b = units settled by S-sym and not by L2. K1 is passed iff the exact one-sided sign test gives
  p ≤ 0.05, i.e. iff a ≥ 5 when b = 0, a ≥ 7 when b = 1, a ≥ 9 when b = 2, a ≥ 10 when b = 3
  (p = 0.031, 0.035, 0.033, 0.046). So the test can be passed only if the symbolic arm leaves at least 5 units
  open and L2 settles at least 5 of them while losing none that the symbolic arm settles. On the calibration
  classes the symbolic arm leaves 5 of 16 open. **How many of the 128 ALPS units it leaves open is not known
  when this is written; that number, and with it the exact statement of what L2 must do, is appended below after
  the symbolic arms have run on the ALPS units and before any LLM arm runs.**

## 4b. Amendment S0-A2 (stamped from the system clock: 2026-11-12 10:56:16; the commit that contains this text is the record)

**State when this was stamped.** No LLM arm has run and no adapter has been trained. The retrieval arm defined
below has not run. The symbolic arm at matched budget is still running on the ALPS units (CPU); its queued
ten-fold follow-up on those units was cancelled. From here on every time in this document comes from the system
clock (token replaced by `tools/stamp.ps1`) or from a git commit; none is typed.

**The user's conditions (2026-11-12), verbatim.** "Before any LLM arm: (1) add a pre-registered nearest-neighbour
retrieval control arm and stratify K1 results by canonical distance to the training laws; (2) using the local ETP
clone (law texts only, no witnesses), flag ALPS units whose Austin status or construction was public before
Qwen3-8B's release, and report them separately; (3) from now on take every timestamp from the system clock or the
git commit, never typed."

### (1) Canonical distance, strata, and the retrieval control arm S-nn

- **Canonical distance** (`ladder7.law_dist`). A law x = T is written as the prefix string of T, with variables
  numbered by first occurrence and the left-hand variable fixed as 0. The distance between two laws is the edit
  distance (insert, delete, substitute one token) between these strings, minimised over the two laws and their
  duals.
- **Distance to training.** For a unit: the smallest distance from any of its laws to any of the 253 law texts in
  the L2 training rows and in-context examples. Computed from law texts only (`python -m tools.ladder7 strata`,
  `research/stage0_unit_strata.json`): 6 units at distance 1, 30 at 2, 42 at 3, 56 at 4, 10 at 5.
- **Strata.** Terciles of that distance over the 144 units, ties to the nearer stratum: near ≤ 3 (78 units),
  mid = 4 (56 units), far = 5 (10 units). Results are also shown for each distance value.
- **Arm S-nn (retrieval, no model).** For each law of a unit, the L2 training rows are ordered by the distance of
  their law to it (ties in stored order). Each row's certified program is offered in two ways, for the law and
  for its dual: *by mask* (the positions the row's single-clause program abstracts, recovered by matching it
  against the masks of its own law, applied at the same positions of the new law) and *verbatim* (the program
  text itself, if it parses for the new law). One checker call per distinct candidate, k = 128 per law, the same
  checker. It uses exactly the data L2 is trained on and nothing else.
  - *What it controls for:* that L2 does no more than copy the recipe of the nearest training law.
  - *Its limit, stated now:* by-mask candidates are single masks, which S-sym also enumerates, so S-nn can settle
    a unit that S-sym misses only through a verbatim multi-clause program.
- **K1 with two non-LLM arms.** The rule is unchanged: L2 against the best non-LLM arm at matched budget. The
  non-LLM arms are now S-sym and S-nn; "best" is the one that settles more units, and on a tie the test must be
  passed against both. The sign test of L2 against the other arm is reported too.
- **Stratified reporting.** For each stratum, and for each distance value: units, units settled by each arm, and
  the discordant counts a and b against S-sym and against S-nn.
- **One interpretive rule, fixed now.** If K1 is passed but every unit that only L2 settles lies in the near
  stratum, or every such unit is flagged in (2), the result is reported as "explained by proximity to the training
  laws or by prior publication", not as search power.
- **Reach audit, narrowed for cost.** Matched-budget S-sym takes up to 70 s for one eight-operation law, so ten
  times the budget on all 256 ALPS laws would take hours of CPU. S-sym ×10 is therefore run on the ALPS units only
  where an LLM arm settles a unit that no non-LLM arm settles at matched budget. On the 16 calibration classes it
  has already run in full.

### (2) What was public before the model: flags from the ETP history (law texts only)

- **Dates.** Hugging Face reports the repository Qwen/Qwen3-8B as created 2025-04-27T03:42:21Z and last modified
  2025-07-26T03:49:13Z; the local weights are that last revision (b968826d). The last ETP commits before those two
  moments are 28496782 (2025-04-25) and a91a9022 (2025-07-25). The later one is the primary cut; both are scanned.
- **Scan** (`tools/etp_scan.py`, isolated interpreter, through `git show`): every equation-shaped substring with at
  least five operations, the paths it occurs in, and whether the file mentions "Austin". No surrounding text is
  stored, so no proof or construction is read. `data/eq_size5.txt` lists all 57,882 five-operation laws and is
  recorded as an exhaustive listing only.
- **What the scan found, the same at both commits** (`research/stage0_unit_flags.json`):
  - The ten known Austin laws of the lab's record are in the pre-release tree. They and their constructions were
    public before the model. They are L2's in-context examples and part of its training rows, and no unit.
  - All 120 order-five laws that the ETP listed as open candidates are there too, in
    `blueprint/src/chapter/order_5.tex` (first committed 2024-12-15), and so are the numbers of all 32 calibration
    laws. **So the question about every calibration class was public before the model; its answer was not**
    (Trace-Tree's classifications are from 2026).
- **Flags per unit.**
  - `austin_known_pre_release`: one of its laws is one of those ten. 0 units.
  - `instance_of_known_austin_pre_release`: one of its laws is a substitution instance of one of the ten or of its
    dual, so the public infinite model already satisfies it. **7 ALPS units.**
  - `public_before_release` = either of the two: **7 ALPS units, 0 calibration classes.**
  - `listed_open_candidate_pre_release`: 16 calibration classes, 0 ALPS units.
  - `text_elsewhere_pre_release`: the law text occurs elsewhere in the pre-release tree. 1 ALPS unit.
- **Separate reporting.** Every count, and K1's discordant counts, are given for the flagged and the unflagged
  units separately, next to the totals. The K1 decision is made on all units, as registered, and is also shown
  for the unflagged units alone.
- **Limits.** (i) Only this one repository is checked; a law can have been public elsewhere. (ii) A reference by
  equation number alone is caught only for the 32 calibration numbers; the ALPS units have no ETP number in the
  extract. (iii) "Instance of a known Austin law" is the one construction-level relation that law texts decide;
  other ways in which a public model transfers are not detected. (iv) ALPS itself (August 2026) is after both
  dates, but that has been checked only through these dates, not through the model's training data.

### (3) Still to append before any LLM arm

The number of ALPS units that S-sym and S-nn leave open at matched budget, and with it the exact statement of
what L2 must do to pass K1.

## 5. What the ladder can still show (descriptive, no verdict)

1. *Proposer-unique rediscovery.* Classes settled by L2 (or L0) and by no symbolic arm even at ten times the
   budget. One such class would be the first time in this project that an LLM arm reached something the symbolic
   arms did not. Zero is the outcome of phases 5 and 6 so far.
2. *What training on certified programs adds.* L2 against L0: classes settled, parse rate, distinct programs.
3. *Effort.* Checker calls to the first certified program, per law, for every arm that settles it (the paper's
   T12.3 quantity). A lower effort on laws that enumeration also settles is an ordering effect, not a discovery.
4. *Where retention could matter.* None of this ladder trains in rounds, so it says nothing about forgetting.
   That link is tested only if a later stage adds expert iteration; no claim is made here.

## 6. Reporting

Every number comes from `research/stage0_ladder.json`, written by `python -m tools.ladder7 report` from the stored
per-arm files in `runs7s0/`. The full table (16 classes × arms) is printed before any summary sentence is written.

## 7. Not used here; needs the user's approval (name, source, size as measured on 2026-11-12)

| item | source | size | what it would add |
|---|---|---|---|
| ALPS corpus, generator, judge | github.com/EricX22/ALPS (MIT) | 1.7 MB (git) | thousands of order ≥ 6 laws with known status: enough pseudo-open units for a ladder that can be passed; an independent acceptor |
| Trace-Tree code and certificates | github.com/YanbiaoLab/trace-tree-magmas (no licence file) | 13.3 MB (git) | the authors' own method as the symbolic control; their other certificates as extra units. Firewall: constructions for calibration and open laws must not be read by the agent or enter training |
| ETP repository | github.com/teorth/equational_theories (Apache-2.0) | 165 MB (git); a Lean build would add a Mathlib cache of several GB, not needed at first | the dated record, equation files, Lean scaffolding |
| Vampire 5.1.0 | github.com/vprover/vampire releases | 28.3 MB (Windows x64 zip) or 21.7 MB (Linux x64) | ATP control S2 |
| Twee 2.6.1 | github.com/nick8325/twee releases | 2.8 MB (Linux x64 only) | ATP control S2, under the existing WSL Ubuntu |
| E prover, Prover9/Mace4 (LADR) | eprover.org, prover9.org | not measured yet (small source archives; built under WSL) | ATP and finite-model controls |
| WSL2 | already present (`wsl --status`: Ubuntu, version 2) | — | no Windows feature change is needed |
