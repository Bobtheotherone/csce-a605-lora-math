# LoRA breakthrough brief: what David's design asks the LoRA to do

(Received from the user on 2026-11-17 during the night run and saved here unchanged, so that it is read before every
cycle.)

Directive for the lab agent. Read it before every cycle. Sources: `../lora_discovery_specification.md` (invariants I1–I8, §4.2 hypothesis repair, §5 objectives, §6 baselines, §9 conjectures) and the paper's D6.3–D6.13, T12.3 and C14.1–C14.4.

## 1. The breakthrough, in David's terms

The program is called *Mathematical Discovery from Certified Obstructions*. The breakthrough it claims is:

> A LoRA proposer, trained only on certified artifacts, that **reads certified failures (obstructions) and proposes repairs**. It produces Level-3 discoveries at lower search effort than the same system without the obstruction. A Level-3 discovery is certified valid, nontrivial, novel and useful, and was not a requested target.

Three parts are non-negotiable, because they are the paper's hypothesis:

1. **Obstruction-conditioned proposal.** The LoRA's input is a failure trace: the attempted statement or construction, plus the checker's countermodel or violating witness. Its output is a repair, either a hypothesis, a law, a lemma or an edit that excludes that failure. The conditional proposer is q_ϑ(H | obstruction trace) (spec §4.2, D6.3–T6.8). It is not a free-standing lemma sampler, and not a ranker of someone else's candidates.
2. **Certified-only learning, I7.** Adapters train only on kernel- or checker-accepted artifacts: certified repairs, checked countermodels, accepted steps. Held-out certified cross-entropy upper-bounds mean log search effort (T12.3). Learning is measured as effort reduction on held-out obstructions.
3. **Discovery as a by-product of repair, which is the serendipity.** A repair produced to fix target A is sometimes itself a new, valid, nontrivial, useful law, or it settles an open entry B that nobody asked about. That is Level 3 (D6.9). It must be detected automatically, never by hand-picking.

The headline test is **C14.1**: the same system with the *actual* obstruction must beat three arms. These are the same facts without the failure narrative, an *unrelated* valid obstruction, and *no* obstruction (spec §6, last paragraph). If the LoRA does as well without the obstruction, David's mechanism has not been shown, whatever else was found.

## 2. The loop to run

    target t (an open entry, or a train/dev law)
      → attempt (LoRA proposal + symbolic completion)
      → exact checker: accept → certified artifact
                     : reject → OBSTRUCTION (checked countermodel / violating assignment / failed proof state)
      → LoRA reads the obstruction trace and proposes k repairs   ← the LoRA's job
      → FirstVerified in LoRA order: Valid ∧ Nontrivial ∧ CertNovel (D6.13)
      → ledger: every certified artifact is checked against the WHOLE frozen open list (L3 channel)
      → consolidation: train on certified repairs only (I7), short cycles
      → repeat

In the current Austin-law hunt this means:
- **Construction side.** A candidate model (DSL program) fails the law at a specific assignment on a finite ball. That assignment is the obstruction. The LoRA proposes a program edit that removes it, and the checker re-tests. This is the paper's repair loop with learning, so baseline 8 in spec §6 (CEGIS repair without learning) is the control that matters.
- **Proof side.** A candidate lemma is refuted by a magma (finite, or a truncated infinite one). The refuting model is the obstruction, and the LoRA proposes a corrected lemma that holds there. A failed saturation state is a second kind of obstruction.
- **Training data** are (obstruction trace → certified repair) pairs, harvested from train/dev laws and from the hunt's own certified repairs.

## 3. What counts as a LoRA breakthrough, and what does not

**Counts.** All of the following must hold:
- a certified settlement of an entry that was open on the dated record (Lean or an independent acceptor, novelty checked against the record and quarantined Trace-Tree);
- the decisive repair was proposed by the LoRA from an obstruction trace, with provenance logged before checking;
- at matched budget, the controls do not reach it: no-obstruction LoRA, unrelated-obstruction LoRA, frozen base model, retrieval, random edits, CEGIS without learning, and the symbolic engine at 10× budget. Rerun with fresh seeds to show it is reproducible (H1 replication);
- ideally, it was not the target being worked on (L3).

**Does not count.**
- Hit-rate gains on known-answer benchmarks. These are diagnostics only.
- Lemmas any prover finds alone.
- Results of the symbolic engine; credit those to the engine.
- A different prover making the LoRA look good, unless random and retrieval hints are run on that same engine.
- Equations re-derived from known theory, such as REINFORCE, Koopman search or Good–Turing. These are useful tools, not discoveries.

## 4. Working style the user requires

- **Fast cycles.** Each one runs: LoRA math → LoRA engineering → hypothesis → short test (≤ 15–30 min, small model first, confirm on the larger one) → read and pull papers while it runs → update → repeat. Never wait idle on a background job. Post results as they arrive.
- **Every cycle answers one question about the LoRA.** Examples:
  - Does conditioning on the obstruction raise certified-repair mass, compared with the same facts without the obstruction?
  - Which trace encoding works best?
  - Which consolidation schedule works best?
  - Does the Good–Turing update (E4) find more unseen certified repairs than plain I7 training?
  - Does importance-weighted flattened sampling (E3) beat temperature 1? (Note: E2's conclusion is wrong. Importance weights q/r on certified samples keep any temperature I7-consistent.)
- **Minimal governance until a candidate exists.** Keep only:
  - proposers propose, exact checkers accept;
  - provenance before checking;
  - I7;
  - a frozen, dated open list;
  - never read answer files;
  - automatic L3 cross-check.

  Run the controls in §3 when a candidate appears, plus the C14.1 arms on a small fixed dev set as the routine diagnostic.
- **Stop doing these:**
  - engine-shopping after a null result;
  - turning the LoRA into a ranker of prover output;
  - retention side experiments (C14.4 waits until there is something to retain);
  - treating known-answer benchmarks as the goal.

## 5. Deviations

Deviations from David's design are allowed only when a measured result supports them. Write the deviation and its evidence into NOTEBOOK.md (clock time from the system) before acting. Example: obstruction conditioning loses to no-obstruction on the dev set across two encodings. Then report that as evidence against C14.1, and only then try a different mechanism.

## 6. Definition of done

One certified, independently accepted settlement of a previously open entry, decisively proposed by the obstruction-conditioned LoRA, absent from all controls at matched budget, reproduced on fresh seeds, and with a completed novelty dossier. It is a clear win if it is L3 (not the target in hand). Until then, report each cycle's C14.1 numbers (actual vs facts-only vs unrelated vs none). This tells everyone whether the LoRA is learning to *use failures*, which is the thing this program is about.
