# Phase directive, addenda of 2026-11-17 (user messages, copied unchanged from the session transcript)


## First addendum (received about 04:00 local time; four course corrections)

The user sent a new message while you were working:


<pasted_content id="6b10">
Good work on the math and the controls. Four course corrections, effective now, with no idle waiting:

Log the deviation. The new law generator is not David’s obstruction-to-repair mechanism (spec §4.2). Write it into NOTEBOOK.md now as a deviation, with the evidence that justified it: the learned C14.1 gain was zero, and the repair loop certified 0. Report C14.1 as “not supported on these channels”. Keep David’s mechanism under test: every generator run must include an obstruction-conditioned arm, fed the failed saturation trace for the law, against a facts-only arm at the same budget. Report that gap every cycle, especially on deep menus.
Use David’s trusted base (I2). Vampire and the ALPS judge are solver-accepted, not kernel-accepted. Label every result “solver-accepted” until it’s replayed in Lean, or checked exactly by the finite model checker. Start Lean replay now for every candidate that settles an open entry. Flag any training rows that are only solver-accepted, and report whether results change when they’re excluded.
Use one budget (I6). Put LoRA training, GPU time and checker calls into one cost ledger. Compare the LoRA arms against random edits, enumeration and the frozen model at matched total cost. The headline number is open entries settled per unit of total cost, not certified laws.
Aim at the breakthrough, the LoRA’s own Level-3 hits. Before scaling, show in short runs that the LoRA beats random edits on settlement yield. Measure it on dev laws from the same population as the open list, across at least 3 seeds. Then push to depth 4 and beyond, where enumeration and random edits stop working. Every certified artifact gets the automatic check against the frozen open list. Each hit goes through the Trace-Tree and public-record checks before you report it.

Keep the cycles short and the predictions written first. No run of an hour or more until point 4’s short-run test passes.

Each update should open with three numbers: LoRA vs random-edit yield per unit cost, the obstruction vs facts-only gap, and the number of LoRA-only open settlements that survive the novelty checks.
</pasted_content id="6b10">


This is how Claude Code surfaces messages the user sends mid-turn — within the running turn, often alongside the next tool result, rather than as a separate conversation turn. Address the message above as you continue this turn.


## Second addendum (received about 04:41 local time; new focus: rewrite systems and term models)

The user sent a new message while you were working:


<pasted_content id="6b10">
New focus: a LoRA win on term-model construction, the step you’re currently doing by hand.

Data (CPU, now). From every certified saturation (the 1,131 random-edit laws, the 466 closed dev laws, the training targets), extract (law → saturating rewrite system / term model) pairs. From failed completions, extract (law, current rules, non-joinable critical pair) → certified next rule. Check that only kernel-checked or exact-checked rows train (I7). Hold out whole artifact families for testing.
The LoRA’s task is to propose a rewrite system or term model for a law, either whole or one rule at a time from the obstruction. Acceptance: the proposed rules prove the law, the rules plus two distinct elements saturate, and a Lean replay is done for anything that settles an open entry.
Short-cycle test first (≤ 30 min per run, prediction written before each run). On held-out families with known saturations, compare at matched total cost (one ledger, training included):
the LoRA, with the obstruction vs facts-only;
the frozen base model;
random rule sets of the same size distribution;
direct Vampire and Twee;
the one-step grammar plus ledger.

The win condition is that the LoRA settles more held-out laws per unit cost than every control, across 3 seeds.

Only then go to the open laws. Target the hard-tier and ALPS-open laws that direct provers, one-step generalisation and random edits all failed on. Check every certified model automatically against the whole frozen open list (Level 3). Each hit gets the Lean replay plus the Trace-Tree and public-record checks before it’s reported.
Report three numbers in every update: LoRA vs best-control yield per unit cost; the gap between the LoRA with the obstruction and without it; and LoRA-only open settlements that survive the novelty checks.
</pasted_content id="6b10">


This is how Claude Code surfaces messages the user sends mid-turn — within the running turn, often alongside the next tool result, rather than as a separate conversation turn. Address the message above as you continue this turn.
