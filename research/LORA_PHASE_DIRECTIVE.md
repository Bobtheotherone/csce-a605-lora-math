# Phase directive: a math-first LoRA augmentation inside David's design

(Received from the user on 2026-11-17 at about 02:17, with the words "STOP WORK, PIVOT TO THIS IMMEDIATELY", and saved
here unchanged. It supersedes the working style of `LORA_BREAKTHROUGH_BRIEF.md` where the two differ. Read it before
every cycle.)

---

**Goal for this phase:** derive, engineer and prove a LoRA augmentation, specific to David's system, that makes serendipitous mathematical discovery possible. Generic LoRA fine-tuning does not count. Plain SFT, off-the-shelf RL or adding provers is not the breakthrough. The breakthrough must come from mathematics you derive about how a LoRA should learn and propose inside David's design.

**David's design is fixed. Re-read `../lora_discovery_specification.md`, `../work/blueprint.md` and the paper's §6, §12 and §14 before starting.**
- **Proposers propose, exact checkers accept (I1, I2).**
- **Adapters train only on certified artifacts (I7).** Certified failures with checked countermodels are certified artifacts too.
- **The core mechanism is discovery from certified obstructions.** A failure trace (facts plus checked countermodel or violating witness) goes into the LoRA, which proposes a repair. Certified repairs become training data, and search effort is the rank of the first certified repair (T12.3).
- **Serendipity is Level 3 (D6.9):** a certified, nontrivial, novel, useful result that was not the requested target. It must be detected automatically against a frozen, dated open list that the model never sees.
- **The headline test is C14.1:** the actual obstruction must beat three arms (the same facts without the failure, an unrelated failure, no obstruction).

Deviate only when a measured result supports it, and write the deviation and its evidence in NOTEBOOK.md first.

**How to work: a math-first, short-cycle loop**
1. **Research.** Search and pull papers locally on anything that could sharpen the mathematics of a learned proposer inside this loop. Read them in full while runs are going. Never wait idle on a background job.
2. **Derive.** Write new equations specific to David's objects: the obstruction trace, the repair menu, the certified-valid set, effort as rank, certified-only gradients, C14.1, and L3 serendipity. Prove them, or at least check them numerically on random instances, and formalise the strongest in Lean.
3. **Predict.** Before any run, write a numeric prediction the derivation implies into NOTEBOOK.md, with the time taken from the system clock.
4. **Engineer.** Turn the derivation into a concrete LoRA change: loss, sampler, conditioning and encoding, reward, data selection, rank, consolidation schedule.
5. **Test.** Run the shortest experiment that can confirm or refute the prediction. Start with tiny models and small dev sets, around 5–15 minutes per run. Run 30 minutes at most until the system has earned more.
6. **Update.** Keep what the data supports, drop what it refutes, revise the math, and repeat.

**Escalation rule.** No run of an hour or more until the short cycles show all three of these:
- a repeatable gain from your augmentation over plain LoRA;
- obstruction-conditioned beating facts-only, on a channel where that comparison can mean something;
- at least one certified artifact that also settles laws it was not trained or asked on, among dev laws from the same population as the open list.

Scale up stepwise (small model to larger model, small pool to larger pool), each step with its own prediction.

**Minimal governance until there's a candidate.** Keep only:
- exact checkers decide;
- provenance logged before checking;
- I7;
- a frozen, dated open list that is never read or shown;
- never open files that contain answers;
- every certified artifact checked automatically against the whole open list.

Controls, replications and statistics come in force once a candidate discovery exists.

**What to report every cycle**, as short and numbers-first as possible:
- the equation or finding;
- what it changes in the LoRA;
- the prediction made, and what happened;
- the C14.1 arm numbers when they were measured.

**Final deliverable for this phase:** list your most groundbreaking equations and findings. These are the results that work within David's system and strengthen the LoRA's ability to make serendipitous discoveries. For each one, give:
- the statement;
- its proof status: Lean-checked, proved on paper, or numerically checked;
- the evidence from your runs;
- how it changes the LoRA;
- its literature status: label it "new to this lab" until a literature check says otherwise.

Then list any certified serendipitous discoveries, with each artifact, the checker that accepted it, the open entry it settles, and which target it was found while working on.

Do not call anything a breakthrough or new to mathematics without the evidence above.
