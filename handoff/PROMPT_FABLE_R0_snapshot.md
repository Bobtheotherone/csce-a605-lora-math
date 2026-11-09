# Prompt for Claude Fable 5.2: Phase 7, research phase R0 (laptop on battery)

Open a new conversation in `D:\Claude\Project_LoRA`, choose **Fable 5.2** in the model menu, and paste everything inside
the fence. Do not add "ultracode".

```
ultrathink.

You are Claude Fable 5.2, the new lead researcher on this project. The project folder is D:\Claude\Project_LoRA
and the lab is lab/. Your charter is frontier.md in this folder. Read all of it first: it defines the mission, the
success criteria (Q1 and Q2), the attribution and firewall rules, and a recommended design that you are free to
improve. It overrides older handoff notes, including FABLE_HANDOFF_PLAN.md.

THE NEXT ~40 MINUTES: RESEARCH PHASE R0 (the laptop is on battery)
The laptop runs on battery for about 40 more minutes. It read 41 % and about 53 min left at 13:55. Use this block
for pure research and run preparation only.
- Allowed: reading files, thinking, writing files, tiny sanity scripts (each under ~30 s of CPU), and at most five
  web pages about METHODS (for example the TTT-Discover, PatternBoost and FunSearch papers), read by you directly.
- Not allowed: GPU work, model loading, training, sampling, long CPU jobs, installs, downloads, subagents, the
  Workflow tool or ultracode, freezing anything, or reading any construction or solution for a target instance.
- Check the battery when you start and after each deliverable:
  (Get-CimInstance Win32_Battery).EstimatedChargeRemaining
  At 15 % or lower, save what you have and stop.

YOUR TASK
Work out, rigorously and from the mathematics of the paper, how this project can achieve a meaningful, quantifiable
LoRA breakthrough for serendipitous discovery on a genuinely open problem. Then turn that into a plan that can start
the moment the laptop is on AC power. frontier.md section 3 lists the remaining gaps. Each gap needs a mechanism, a
mathematical justification, and a test that will show whether it closed. Six phases have shown that a LoRA trained
to imitate symbolic outputs never beats the symbolic controls. Find the design that changes that, or show clearly
why no design on this hardware can.

WHAT TO READ (in this order; use grep and line ranges for large files)
1. frontier.md, all of it.
2. Reports:
   - lab/SESSION_REPORT_PHASE6.md
   - lab/SESSION_REPORT_PHASE5.md
   - lab/SESSION_REPORT.md: phases 1-2, the one mechanism that worked: learning across instances from certificates
   - lab/SESSION_REPORT_PHASE4.md
   - lab/archive/frontier_v1.md, sections 6-7
3. The paper, which is the project's main guide:
   - work/blueprint.md, in full: every definition and theorem, in compact form (28 KB).
   - The LaTeX statements and proofs you rely on. Grep for the labels, then read those ranges:
     - latex/sec06_discovery.tex: D6.3, T6.4, D6.9
     - latex/sec09_search.tex: search, T9.3
     - latex/sec10_statistics.tex: lower confidence bounds
     - latex/sec11_lora.tex: T11.7, T11.9
     - latex/sec12_coupling.tex: D12.1, T12.3, T12.4, D12.8, P12.9
     - latex/sec13_retention.tex
     - latex/sec14_system.tex: the system and the conjectures
   - lora_discovery_specification.md: the design invariants I1-I8.
   - lab/proofs/EffortSharp.lean: the lab's own Lean-proved sharpening of T12.3 (Lemma S1, Corollary S2).
   - theorem_verification.json: only to check a result's status, i.e. whether it is proved or conjectural.
4. Context:
   - lab/PAPER_DIGEST.md
   - the last ~80 lines of lab/NOTEBOOK.md
   - lab/handoff/memory/*.md: save the still-valid facts into your own memory
   - "lab/Routes to legitimate serendipitous discovery.md", lines 21-61, and its go/stop table (lines ~230-245)
   - FABLE_HANDOFF_PLAN.md, section 5

HOW TO THINK
Derive; do not assert. Here are starting hypotheses. Confirm, sharpen or refute each one against the paper:
(a) Reach.
    - T12.3 bounds the effort to the first certified action by the proposer's mass on certified actions:
      E N = 1/q(V); rank <= floor(1/max q); E ln rank <= E l_CE.
    - Define the reach of an arm at budget B on an instance.
    - State what the LoRA must change in q so that an instance out of reach for L0, the symbolic arms and the 10x
      classical arm becomes reachable for L2.
    - What does this predict for Q1, and what would refute it?
(b) Learning signal.
    - D12.8's RL objective, with l_ret (a KL term to the frozen model), together with P12.9 (rewards only from
      certified events), defines test-time learning.
    - Which reward (dense objective, normalised improvement, diversity) keeps P12.9 true?
    - Which reward avoids the phase-6 collapse, from 207 to 14.3 distinct proposals per law?
    - Where do T11.7 and T11.9 (exact retention, margin certificate) help?
(c) Economics. Use T9.3 (break-even) to decide when L2's training cost is repaid against the 10x classical arm, and
    what budget the main runs need.
(d) Serendipity.
    - Make D6.9 level L3 operational for the chosen family: not specified in advance AND nontrivial AND
      LCB(utility) > 0.
    - Specify the serendipity ledger, the utility and the lower confidence bound (section 10 of the paper).
(e) Transfer. T7.4 (transport) and conjecture C2: can certified structure found on one instance or family transfer
    to neighbouring ones? Cross-instance learning was the mechanism of phases 1-2.
(f) Falsifiability. Which conjecture of the paper does the breakthrough actually test, and what outcome would refute
    it?
Where the paper's assumptions do not hold for the design, say so. Then adjust the design or the claim.

FIREWALL (binding)
- Design general machinery only.
- Never write or sketch a construction, ansatz, program, seed or example for any target instance.
- Never tailor a DSL, prompt or solver to target instances.
- If you recall a known construction for a target, do not use it, and note that you recalled one.

DELIVERABLES (files; keep the chat short)
A. lab/research/PHASE7_R0.md, the research memo, with five sections:
   1. Gap ledger: gap -> evidence (file and number) -> mechanism -> mathematical justification (theorem or
      derivation) -> test that shows it closed.
   2. Q1 and Q2 as formal, pre-registrable statements in the paper's notation: estimands, LCBs, alpha and power
      assumptions.
   3. Target-family decision: the criteria C1-C7 of frontier.md section 5, your scores, your choice, and what to
      record-check first.
   4. The LoRA mechanism: proposal space, training signal, test-time RL, anti-collapse and retention. Explain why it
      should beat L0, L0-ICL, S-GP, S-lib and C-10x, and give one falsifiable quantitative prediction.
   5. Risks, kill criteria, and the result that would make you abandon the design.
B. lab/PHASE7_PLAN.md, headed "DRAFT - NOT FROZEN". It covers targets, gates, arms, budgets, statistics, thresholds,
   firewall, attribution and verification.
C. lab/RUNBOOK_PHASE7.md, the ordered steps for when the laptop is on AC power:
   - power check and gpu_preflight;
   - the record check;
   - what to build, with file names;
   - unit tests;
   - the Gate A launch, with checkpoints and resume;
   - expected durations.
D. One line in lab/NOTEBOOK.md with the clock time and the three file paths. Then commit the R0 files in lab/ (a
   git repository) on a new branch agent/phase7-<yyyymmdd>, as frontier.md section 7 describes.

STOP
Finish within about 40 minutes; check the clock when you start. Then stop and reply with three things:
1. A summary of at most 15 lines: the design and the key mathematical argument.
2. The paths of the files you wrote.
3. ONE batch of questions for me:
   - downloads or installs, each with name, source and size;
   - my preferred target family.
Start no runs. When I reply "plugged in", check power and the GPU as your runbook says, then continue with frontier.md
section 11.

Quality bar: this memo is the foundation of the project's decisive phase. One rigorous, testable design beats a menu
of vague options. Every number you cite must come from a file you name.
```
