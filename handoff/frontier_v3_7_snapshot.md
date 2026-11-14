# frontier.md — PHASE 7 CHARTER: a LoRA-made discovery on a genuinely open problem

> **2026-11-13 (recorded 2026-11-13 16:01:10): this charter is history.** The user asked for a handoff to a fresh agent with a
> free hand: "take everything we learned, make a complete handoff.zip, along with certain verified invariants that
> the other agent must consider regardless of implementation, and we give this other agent the freedom to be
> smarter, and do things with a fresh start/perspective". The package is `handoff.zip` in this folder (unpacked in
> `handoff/`). For the next phase, the rules in force are `handoff/INVARIANTS.md` Part A; everything below is
> background, not obligation.

**Version 3.** Written 2026-11-09 ~14:00 local time by the phase 1–6 lab agent (Claude Opus 5.5) at the user's request.
- **Location.** This file lives in the **project root**, `D:\Claude\Project_LoRA\`. Every relative path below is
  relative to that folder. The lab is the `lab/` sub-folder.
- **History.**
  - Version 1, a research handoff for phases 1–5, is archived unchanged at `lab/archive/frontier_v1.md`. It remains the
    detailed reference for barriers B1–B7, the old file index and old commands.
  - Version 2 lived at `lab/frontier.md`; that file is now a pointer to this one.
- **Purpose.** This is the **operating charter** for a fresh Claude Code conversation running **Claude Fable 5.2** in
  this folder. That agent hands nothing off: it continues the project itself, as phase 7, end to end.
- **Sources.** Facts are copied from the stored files named next to them. Recommendations are marked as such: they
  are judgement calls you may overrule, with your reason logged.

---

## 0. Launch, power, and how you work

### Launch

There are two prompts. Both start with "ultrathink". Neither uses "ultracode".
- **On battery:** `PROMPT_FABLE_R0.md`, in the project root. This is research phase R0: pure research plus run
  preparation, with **no runs**. It ends with three deliverables and a stop.
- **On AC power, after R0:**
  ```
  ultrathink. Continue phase 7 of the project in this folder. Re-read frontier.md §0–1 and §11, then
  lab/research/PHASE7_R0.md, lab/PHASE7_PLAN.md (DRAFT) and lab/RUNBOOK_PHASE7.md, and carry on from §11 step 4.
  ```

### Power rule (binding)

This is a laptop: an RTX 5090 Laptop GPU on 175 W, with G-Helper switching to "Silent" on battery.
- **Never start GPU work, model loading, training, sampling or CPU jobs longer than ~30 s on battery.**
- Check the power state with PowerShell:
  - `(Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline` is `True` on AC.
  - `(Get-CimInstance Win32_Battery).BatteryStatus` is `1` when discharging; `EstimatedChargeRemaining` is the percent.
  - At 13:55 on 2026-11-09 the laptop read PowerOnline False, 41 %, about 53 min estimated.
- On AC, run `python -m tools.gpu_preflight` from `lab/` before any GPU work. Exit 1 means the GPU is capped: ask the
  user to check power settings, and never change settings yourself.
- If the battery falls to ≤ 15 % during any work, write your current results to files and stop.

### How you work (binding unless the user says otherwise)

1. **Thinking.**
   - Think hard about design, mathematics, diagnosis and decisions.
   - Do not re-derive facts this file gives you. Do not re-litigate decisions recorded here without new evidence; if
     you have it, log it.
2. **No ultracode, no Workflow tool, no subagent swarms.** The user's explicit wish: subagents burn tokens. Use a
   subagent ONLY for:
   - (a) independent verification of a candidate discovery: one per candidate, mandatory;
   - (b) status-only record checks, where the firewall requires that you do not see constructions;
   - (c) at most one literature-reading subagent per research phase (§9). R0 uses none.

   Do everything else inline.
3. **Token discipline.**
   - Never print large files, JSON or tables into the conversation. Write small scripts that summarise.
   - Read tails, line ranges and grep hits.
   - Keep `lab/NOTEBOOK.md` entries short, numeric and clock-timed.
4. **Long jobs.**
   - GPU and long CPU jobs run in the background as `.ps1` chain scripts with logs, and they must be **resumable
     from checkpoints**. A Windows reboot at 12:55 on 2026-11-09 erased two hours of a phase-6 run that had no
     checkpoint.
   - You are notified when background work ends. Do not poll with sleep loops.
5. **Recovering after a context compaction.** Re-read §0–§1 of this file, `lab/PHASE7_PLAN.md` (pre-registration and
   Progress), `lab/research/PHASE7_R0.md` and the last ~60 lines of `lab/NOTEBOOK.md` before acting.
6. **Asking the user.**
   - Ask only at the defined points: the batch at the end of R0, or §11 step 4.
   - During the loop, choose the conservative option and log it.
   - Exceptions: actions reserved to the user (downloads, installs, system settings, public submissions), and power
     problems.

---

## 1. Mission, and what counts as success

### Amendment 2026-11-09 ~15:30: redirect by the user (recorded by the phase-7 agent, 16:05)

- **The covering-design plan of R0 is PAUSED, not cancelled.** `lab/PHASE7_PLAN.md` stays a DRAFT: no freeze, no
  build, no runs. Downloads and installs stay unapproved.
- **Reason given by the user.** R0's own estimate put a full breakthrough there at roughly 3–8 %. The user wants a
  direction with better odds that honours the research program of David Rathbun and Radames Mercado-Barbosa, for
  which the paper in this folder is the mathematical foundation.
- **Research phase R1: AI mathematics on LoRA itself.** Mathematics (derivation, proof, counterexamples, small
  numerical checks) on the paper's theory of low-rank adapters, sections 11–13 and conjectures C14.1–C14.4.
  - Output: `lab/research/PHASE7_R1_LORA_MATH.md` and the Lean file `lab/proofs/phase7/RetentionDuality.lean`.
  - It is the agent's own mathematics about LoRA, labelled [K] machine-checked, [D] derived, [A] assumption,
    [J] judgement. It is **not** a LoRA-made discovery. The definitions of Q1, Q2 and "LoRA-made" below are unchanged.
  - Nothing is called "new" before a literature check; the check done in R1 is recorded in that memo, §5.
- **Rules for R1.** Allowed: CPU scripts, Lean proofs, small GPU checks with Qwen3-0.6B or 1.7B (seconds to minutes)
  after `tools.gpu_preflight`, and at most one literature subagent. Not allowed: long runs, training campaigns,
  installs or downloads without the user's OK, the Workflow tool. Design invariants I1–I8 and §7 still apply.
- **State after R1.** The recommended candidate is the retention–plasticity duality for adapters under sampling
  (memo §0, §3), with its validation plan (memo §4). The next step is the user's choice of direction. Until then
  §11 steps 4–8 are on hold.
- **Power note.** At 15:39 `tools.gpu_preflight` exited 1 on AC power (33 W limit, P5). No GPU work was started. The
  user should check the laptop power mode before any GPU step.

### Amendment 2026-11-09 ~19:15: the user chose "validate the duality" (recorded by the phase-7 agent, 19:29)

- **Direction.** Validation steps V0–V5 of `lab/research/PHASE7_R1_LORA_MATH.md` §4, with four changes by the user:
  1. V1 is short: a correctness test of a proven theorem in code, not evidence.
  2. V5 is a pre-registered test: real LoRA in inner layers trained with the oscillation certificate on protected
     prefixes, against the paper's ℓ_ret (KL) anchor, a null-space adapter (T11.7) and a plain adapter, all shrunk to
     the same certified retention floor. Statistic: held-out MLR gain at equal certified floor.
  3. V4 (the verifier-free retention bound) runs on deep LoRA as well as on head adapters.
  4. After validation: one bounded mathematics session on the open "protect only the certified set" frontier.
- **Conditions.** `tools.gpu_preflight` must pass before any GPU work (it passed at 19:20: 174.5 W of 175 W).
  V0–V5 are pre-registered before any confirmation datum is touched:
  `lab/research/prereg/PHASE7_VALIDATION_PREREG.md` (stage 1: design; stage 2: thresholds, knob values, code hashes).
  The covering-design plan stays paused. This amendment lifts R1's ban on training for the small Qwen3-0.6B adapters
  of that pre-registration only.
- **Unchanged.** Labels [K]/[D]/[A]/[J]; the result is the agent's mathematics, not a LoRA-made discovery; §7.
  No gated, fresh or sealed pool is read; fresh sets are not burned.

### Amendment 2026-11-12 ~09:35: "implement the things you have thought through" (recorded by the phase-7 agent, 10:06)

- **The user's words.** "implement the things you have thought through over these last 2 prompts. Note, we need to
  have a serious LoRA breakthrough this time for serendipitous mathematical discovery and we must still respect the
  original experiment design that David proposed, although you may deviate if you specualte it is highly logical and
  beneficial to do so". The two prompts were the audit of session R3 and its quick tests
  (`lab/research/PHASE7_R3_FREE_RETENTION.md`, top sections).
- **What that covers.** (i) Finish the registered validation V0–V6, with two logged amendments before the stage-2
  freeze: A8 (log-scale shrink) and A9 (retention on held-out old prompts reported for every arm).
  (ii) A new, separately pre-registered analysis **V7**: refinement of a family that is already in the retention
  set, where the paper's null-space adapter (T11.7) has no free directions. Arms: the paper's three retention
  mechanisms (T11.7, the KL anchor of D12.8, the projected updates of §13) against per-prompt certified arms.
  Pre-registration: `lab/research/prereg/PHASE7_V7_PREREG.md` (stage 1 committed 09:54, before any V7 run).
  (iii) Short Lean proofs and a shallow literature check for the new statements.
- **How the original design is respected.** V7 tests the retention clause of the paper's C14.4 in its own form
  (exact ρ_ret and Δ_new, the paper's Hoeffding bounds next to the lab's bootstrap), keeps I1–I8, and compares
  against the paper's own mechanisms. The one deviation is deliberate and stated: retention is enforced per
  protected prompt and one-sidedly (only a fall of the certified log-odds is forbidden), because the paper's own
  P13.5 shows that an aggregate surrogate does not retain verified success.
- **Unchanged.** The covering-design plan stays paused. No downloads or installs. No gated, fresh or sealed pool is
  read. Everything here is the agent's mathematics and method work about LoRA, not a LoRA-made discovery; the
  definitions of Q1, Q2 and "meaningful LoRA breakthrough" below are not met by it and are not lowered.

### Amendment 2026-11-12 ~10:22: back to discovery (recorded by the phase-7 agent, 10:28)

- **The user's message (pasted text, taken as the instruction).** "Let the dev grid finish, since it's cheap and
  already running. Then report V7 as a method result for the paper's consolidation step. Don't spend the five-hour
  confirmation pass yet. Turn the main effort back to discovery. The report's Stage 0 is the cheapest decisive test:
  rediscover Trace-Tree's 32 classifications at a matched budget, and stop if the LoRA can't beat symbolic search.
  That needs your approval for WSL2, the provers, and the ETP, ALPS and Trace-Tree repos. If the agent thinks
  retention matters for discovery (for example, a proposer that has to absorb new certified families without
  forgetting old ones), it should show that link with data from a discovery run."
- **Consequences.**
  - V7: the dev stage finishes; it is then reported as a method result on dev data. **No stage-2 freeze and no
    confirmation pass** until the user says so. `tools/v7_confirm_all.ps1` is not run. V0–V6 stay unfrozen too.
  - Main effort: Stage 0 of `lab/Routes to legitimate serendipitous discovery.md` (lines 228–245): the calibration
    ladder on Trace-Tree's 32 order-five classifications with the go/stop rule K1.
  - Retention gets further GPU time only where a discovery run shows, with data, that forgetting costs search power.
- **Approvals.** The pasted text says the installs need the user's approval; it does not give it. Nothing is
  downloaded or installed until the user approves a batch with name, source and size. WSL2 with Ubuntu is already
  present on this machine (`wsl --status`, read-only check at 10:26), so no Windows feature change is needed.
- **What the lab already knows about this ladder** (`lab/SESSION_REPORT_PHASE5.md` §4, `SESSION_REPORT_PHASE6.md`):
  phase 5 ran it with the hint + completion channel and K1 triggered (every arm settled the same 2 of 16 classes);
  phase 6's re-implementation of Trace-Tree's mask method settles 22 of the 32 laws (11 of the 14 new classes);
  the clause-channel LoRA arms of phase 6 never finished (reboot) and were not re-run. So "LoRA against symbolic
  search on the clause channel" is the part that has never been measured.

### Amendment 2026-11-12 ~10:34: approvals and holds (recorded by the phase-7 agent, 10:43)

- **The user's words.** "Approved: ETP repo, ALPS, Vampire 5.1.0 (Windows build). Not yet: Trace-Tree (only later,
  quarantined so that only the control script reads it, and never in your view or in training), Twee, E,
  Prover9/Mace4. Before any LLM ladder arm runs: hold the queued LoRA arms, add ALPS known-answer laws as extra
  ladder units in a dated pre-registration amendment, and re-state K1's power with the new unit count. Stop V7
  after the dev grid and report it as a null method result. Confirm where the Qwen3-8B weights came from and when
  they were approved."
- **Approved and present** (in `lab/external/`, git-ignored; downloaded 10:37–10:38):
  - ALPS, github.com/EricX22/ALPS, MIT, commit e831af76 (30 MB on disk).
  - ETP, github.com/teorth/equational_theories, Apache-2.0, shallow clone of commit 8b87204d (431 MB on disk).
  - Vampire v5.1.0 `vampire-Windows-X64.zip` (28,343,671 bytes, sha256 B98D0C6B…15DE33). **It does not start as
    shipped:** `vampire.exe` needs `cygiconv-2.dll` and `cygintl-8.dll`, and the zip contains only `cygwin1.dll`
    (exit 0xC0000135). Nothing further was fetched to fix that.
- **Not approved:** Trace-Tree (later, quarantined: only a control script reads it; never in the agent's view or
  in training), Twee, E, Prover9/Mace4. The Linux build of Vampire and any Cygwin DLL are not approved either.
- **ALPS firewall.** Only law text and class id leave `external/ALPS` (`lab/tools/alps_extract.py`). Model
  witnesses, certificates and baseline resolutions are never read by the agent and reach no prompt or training row.
- **V7.** Stops when the running dev grid process ends: no curves, no edge extensions, no KL-P or PROJ+CERT runs,
  no A8 re-shrink, no freeze, no confirmation. It is reported as a method result on dev data.
- **Stage-0 ladder.** Amendment S0-A1 in `lab/research/prereg/PHASE7_STAGE0_LADDER_PREREG.md` (committed 10:41:51):
  128 ALPS proven-Austin units added, 144 units in all; K1's power re-stated. LLM arms run only after that.
- **Qwen3-8B.** huggingface.co/Qwen/Qwen3-8B, revision b968826d9c46dd6066d109eabc6255188de91218, 16.4 GB
  (15.27 GiB on disk), downloaded 2026-11-09 09:03–09:05 by the phase 1–6 agent. `lab/NOTEBOOK.md` (line 1020)
  records it as "downloaded with the user's approval" and `lab/SESSION_REPORT_PHASE6.md` (line 23) says
  "Downloads approved: only Qwen3-8B". The approving message itself was not found in a search of that session's
  transcripts, so its wording and exact time are not confirmed by this agent.

### Amendment 2026-11-12: change of priority to a discovery hunt (recorded 2026-11-12 11:04:29 by the phase-7 agent)

- **The user's message (pasted text, taken as the instruction), verbatim.** "Change of priority: the goal is an
  actual LoRA discovery, not more ladder governance. (1) Stop the V7 grid now and write its null result in one
  paragraph. (2) Run the LoRA ladder arms as they stand today; no further amendments or power statements. (3) In
  parallel, start a discovery hunt: freeze a dated list of the open entries (Trace-Tree's 68 unresolved order-five
  candidates and the ALPS laws its authors left unresolved; law texts only, no witnesses), and point the clause
  LoRA at them with Qwen3-8B. Keep only these rules: proposers propose and exact checkers accept (Lean
  certificate); provenance is logged before checking; training uses certified artifacts only; never read files
  containing answers; check every certified structure automatically against the whole frozen open list
  (serendipity channel). (4) Attribution (controls, replication, statistics) runs only once a certified settlement
  of an open entry exists. Report back when the hunt has produced its first certified results or after 3
  GPU-hours, whichever comes first."
- **What changes.** For the hunt, the rules in force are the five the user lists. Pre-registered ladders, matched
  controls and statistics are not a precondition for hunting; they run once a certified settlement of an open
  entry exists. V7 is closed (null result in `lab/research/PHASE7_R4_CERTIFIED_PROJECTION.md` §5).
- **What the agent still does, and says so.** (i) It writes no construction, program or hint for any open entry;
  only the LoRA proposes. (ii) Machine facts stay binding: AC power and `tools.gpu_preflight` before GPU work, no
  system settings, no unapproved downloads, other processes untouched. (iii) Labels stay honest: a hit is "accepted
  by the lab's exact clause checker" until a Lean certificate exists, and "open in the frozen list of this date"
  until the public record is re-checked; nothing is called new to mathematics before that. (iv) The definition of
  a LoRA-made discovery below is not changed; attribution is postponed, not waived.
- **Known in advance from the lab's own dated record (`lab/protected/phase6/record6.py`, status only).** Most of
  the 68 order-five candidates that Trace-Tree left unresolved are claimed in the unrefereed repository
  YanbiaoLab/Order5-Austin-Law-Proofs (September 2026). Open in every record on the infinite side: E9663/E36487
  and E23357/E23653. The frozen list carries that status for every entry.

**The user's instruction (2026-11-09, ~13:00):**

> "This time, instead of just researching, the project will be entirely picked up from a fresh conversation ... the
> agent will logically continue the project and ensure that this time, we go for something genuinely open and
> unsolved pushing hard for a real quantifiable breakthrough that seriously integrated LoRA in a way that we can say,
> we have had a meaningful LoRA breakthrough for serendipitous discoveries in mathematics."

**On R0 (~13:50):** the agent "should spend that 40 mins trying to mentally figure out how to achieve the LoRA
breakthrough for this project that we seriously need to resolve the remaining gaps."

**Standing instructions that still bind:**
- "Be careful not to solve it yourself, we need to be able to demonstrate that the LoRA implementation we are pushing
  for is the thing that was able to make the discovery and not you."
- "... succeed as quickly as reasonable."
- "If you're failing continue the loop and add in a research phase where you look at state of the art research."
- On phase 6 (~13:12): "It's okay for Phase 6 to be inconclusive because we should assume it would have had similar
  results without a major paradigm shift and we haven't shifted to a genuinely open problem that isn't solved."

  So **do not re-run phase-6 arms. Make the paradigm shift.**

**Definitions.** Copy them into `lab/PHASE7_PLAN.md` and freeze them before any arm touches a target.

- **Genuinely open.** The question is open in **every** public record checked on the day of the freeze, and again on
  the day of any claim. The records are:
  - the official record: table, blueprint or survey;
  - arXiv, full-text search over the last 12 months;
  - GitHub code and repository search for the problem's identifiers, **including unrefereed repositories**;
  - the community forum archive, e.g. Lean Zulip;
  - a general web search.

  Phase 6 shows why all of these are needed. The ETP blueprint still lists 84 laws as open, but an unrefereed GitHub
  repository had claimed about 80 of them two months earlier (`lab/SESSION_REPORT_PHASE6.md` §3).
- **Discovery.** A certified object or proof that changes the public record on a genuinely open question, verified
  under §8.
  - **Progress:** a new best-known value, e.g. a better bound.
  - **Resolution:** a question settled, or a gap closed.
- **LoRA-made (attribution).** This extends `lab/PHASE6_PLAN.md` §3. A discovery is credited to the LoRA arm (L2) iff
  all of the following hold:
  1. L2 produced it.
  2. No matched control produces an equal-or-better result at the budget L2 used, including L2's training cost
     (arms are defined in §4.6).
  3. The symbolic/classical arms at **10×** that budget do not either (the reach audit).

  Otherwise the credit goes to the arm or arms that found it ("shared" if several), reported with equal prominence.
- **Serendipitous.** Paper D6.9, level L3 (`work/blueprint.md` line 129): certified, nontrivial, useful (it strictly
  improves a public record) **and not specified in advance**. Example: an object produced while working on entry A
  that improves entry B.
  - Every certified artifact is checked automatically against the **whole** record, not only against its own target,
    by the serendipity ledger of §4.5.
- **Quantifiable breakthrough.** Pre-register both parts:
  - **Q1, measured LoRA advantage.** On held-out instances with known answers (Gate A, §6), the LoRA system beats
    every matched control and the 10× classical arm by a pre-registered margin, under a pre-registered paired exact
    test. This is the paper's T12.3 / C3-type claim (learning from certificates reduces verifier effort), now measured
    on the family that contains the open targets.
  - **Q2, discovery.** At least one LoRA-made discovery on a genuinely open question. Report the count, the size of
    each improvement and the effort spent.
  - **"Meaningful LoRA breakthrough" means Q1 AND Q2.**
    - Q2 without Q1: a discovery, with the advantage unproven.
    - Q1 without Q2: a measured advantage with no discovery.
    - Neither: say so plainly.
  - Bars are never lowered.

---

## 2. Where the project stands (2026-11-09 ~14:00)

**The paper and the thesis.**
- The paper is `mathematical_discovery_final.pdf`, "Mathematical Discovery from Certified Obstructions" (98 pp.). It
  is the project's main guide.
- Where its content lives:
  - LaTeX sources: `latex/sec01–sec14*.tex` and `latex/appA_verification.tex`.
  - Every statement, compactly: `work/blueprint.md`.
  - Status of each claim (proved in Lean, conjecture, …): `theorem_verification.json`.
  - Design invariants I1–I8: `lora_discovery_specification.md`.
  - Audit: `mathematical_audit.md`.
  - Lean proofs: `proofs/`.
  - Paper v2 (phases 1–3): `paper_v2/`.
- **Thesis:** LoRA-adapted proposers, trained only on machine-certified artifacts and gated by exact checkers, make
  verified, serendipitous discoveries.
- **Anchors you will use** (lines in `work/blueprint.md`):
  - D6.3 repair (123); T6.4 countermodel pruning (124); D6.9 discovery levels (129).
  - T7.4 transport (139); D8.1 certified rules (146); T9.3 break-even (159).
  - T11.7 exact retention by null-space LoRA (185); T11.9 margin certificate (187).
  - D12.1 learning interface (192); **T12.3 mass ⇒ effort (194)**; T12.4 counterfactual bound (195).
  - **D12.8 objectives, including ℓ_ret (KL to the frozen model) and the RL objective; P12.9 reward soundness (198).**
  - The lab's own sharpened bound: Lemma S1 / Corollary S2, in `lab/proofs/EffortSharp.lean`.

**Phases 1–2: the project's one clear success** (`lab/SESSION_REPORT.md`).
- Learned proposers trained on certified labels cut verifier effort massively, on fresh and replicated data:
  K2 MLR 0.033 vs 1.19–1.29 for the no-learning baseline.
- The LoRA transfer recipe D1 was confirmed on held-out families.
- **Mechanism:** learning *across many related instances* which candidates to try first, measured as effort
  reduction against matched controls. Phase 7 should reuse this mechanism on open problems.

**Phases 3–4: unrequested laws in finite algebra, Qwen3-4B LoRA** (`lab/SESSION_REPORT_PHASE3.md`,
`lab/SESSION_REPORT_PHASE4.md`, `lab/archive/frontier_v1.md` §6).
- The laws were certified, but every one was an elementary rediscovery.
- Gate queries failed.
- Enumeration matched or beat the LoRA in those small spaces.

**Phase 5: ETP order-5 Austin laws, hint + completion channel** (`lab/SESSION_REPORT_PHASE5.md`).
- The pre-registered go/stop test K1 triggered: on the calibration set the LoRA settled exactly what plain
  completion settles.
- The observation ledger had 0 hits.

**Phase 6: the 84 "open" order-5 laws as declared targets, Qwen3-8B, a clause-model channel**
(`lab/SESSION_REPORT_PHASE6.md`).
- Six duality classes received independently verified infinite models with complete Lean 4 proofs.
- **All six came from the symbolic arms, and all were already claimed** in the unrefereed repository
  github.com/YanbiaoLab/Order5-Austin-Law-Proofs (Sep 2026).
- Every LLM/LoRA arm scored 0.
- **Closed INCONCLUSIVE by the user** (~13:12).

**The workspace moved** to `D:\Claude\Project_LoRA` (~13:50; copied by the app; 1,761 files, 2.0 GB).
- **Repaired 14:21–14:25** at the user's request:
  - the git history `lab/.git` was copied over (branch `agent/f5ce81ed`);
  - 317 committed files of `lab/bursts/` that the copy had missed were restored from git;
  - 3 files whose line endings the copy had altered were restored byte-exactly;
  - `lab/archive/frontier_v1.md` was restored.

  Every tracked file now matches git byte-for-byte.
- **Still not copied:**
  - `lab/artifacts/`, the phase-5/6 LoRA adapters;
  - the `lab/cache/` target caches;
  - about 12 GB of untracked phase 1–2 run outputs.

  These stay in the previous session's folder for about a week. Only that session can copy them, and only at the
  user's request. Phase 7 needs none of them.

**Net state.** The pipeline certifies, verifies (Lean 4) and attributes soundly. The LoRA has never yet beaten a
matched control on anything genuinely open.

---

## 3. The remaining gaps (design against every one)

1. **Openness gap.** No target was verified as genuinely open at run time.
   - Phases 3–4 used spaces small enough to enumerate.
   - Phase 6 used "open" problems that were already solved.
   - Fix: verify openness first (§1), and pick problems where no enumeration reaches the record.
2. **Attribution gap.** In every phase, symbolic or enumerative controls matched or beat the LoRA.
3. **Learning-signal gap.**
   - SFT imitated artifacts made by the same symbolic methods it then competed with (e.g. phase 6's clause rows came
     from masks and patches).
   - There was no online or test-time learning.
   - Rewards were pass/fail; graded progress, near misses and checker failure information were discarded.
4. **Diversity gap.** Tiny SFT sets (141–402 rows) collapsed proposal diversity. Distinct hints per law: base Qwen3-8B
   207, 8B LoRA 14.3, 4B LoRA 21 (`lab/runs6/stageA/`).
5. **Power gap.** Binary targets and imbalanced pools gave no statistical power (phase-4 gates; `lab/archive/frontier_v1.md`
   B3).
6. **Verification gap.**
   - Checker soundness is fragile: a normalisation bug once certified bogus programs before it was fixed.
   - Lean proofs of large objects are hard.
   - So every claim needs independent code plus Lean where feasible.
7. **Theory–practice gap.** The paper's learning claims (T12.3 effort reduction, C3) were confirmed only on benchmark
   repair tasks (phases 1–2), never on open problems.
8. **Compute gap.**
   - One laptop GPU.
   - Reboots: a chain with no checkpoint was lost.
   - Battery and thermal limits: 87–88 °C under sustained load.
   - WDDM silently spills VRAM into system memory (10–100× slowdowns; watch `\GPU Process Memory(*)\Shared Usage`).

What worked (phases 1–2) was learning across many instances from certified outcomes, judged by effort reduction
against matched controls. Build on that. The side session's draft `FABLE_HANDOFF_PLAN.md` §5 reaches the same
diagnosis. Its goal "settle one of the 84" is obsolete; its planted-law LoRA-advantage gate is adopted in §6.

---

## 4. The paradigm shift (recommended design; R0 may revise it, logging every change and its reason)

**Old paradigm:** a frozen or SFT-imitating proposer feeding a fixed checker, aimed at a handful of binary targets.

**New paradigm:** **a LoRA that keeps learning, online and at test time, across many related genuinely-open
instances.**
- It proposes **structure**: ansätze, symmetry groups, templates, short programs.
- Exact solvers or local search turn the structure into an object and certify it against a **dense, verifiable
  objective**.
- Matched controls receive the same feedback.

This is the paper's own learning loop:
- D12.1 is the learning interface.
- D12.8 supplies the RL objective with ℓ_ret, a KL anchor to the frozen model.
- P12.9 guarantees that reward events are certified.
- T12.3 links the mass on certified actions to search effort.
- T11.7 gives exact retention.
- T9.3 accounts for when training pays off.

### 4.1 Problem family

Choose a family (§5) with these properties:
- many genuinely open instances, giving statistical power and many chances;
- exactly verifiable certificates;
- record sizes beyond brute force;
- records typically achieved by *structured* constructions, so a mathematically literate LLM's priors matter;
- a dense objective: the value to beat, or the number of violated constraints to drive to 0.

### 4.2 Proposer

- **Model.** Qwen3-8B, or 4B if measured throughput favours it for the inner loop, plus a LoRA.
- **Output.** A short program in a grammar-constrained DSL that describes structure only. It **never** describes the
  object itself.
- **Prompt contents:**
  - the instance;
  - a FunSearch-style archive of the best ansätze for this instance, with their scores;
  - the verifier's structured failure information where it exists.
- **Decoding.** Token-masked decoding, as in `lab/src/qwen5.py`. Distinct-sample oversampling.

### 4.3 Exact instantiation

- A solver with a fixed budget completes the ansatz into an object. Options: SAT, ILP (`scipy.optimize.milp`,
  HiGHS), max-clique, or simulated-annealing or tabu local search.
- An exact verifier checks the object.
- Fitness = the objective value, normalised against the record.

### 4.4 Learning: the "serious" LoRA integration

1. **Warm start (SFT) on reverse-generated data.**
   - Sample ansätze, solve them, and record which instances and values each one achieves.
   - This gives thousands of (instance, ansatz) pairs from non-target instances.
   - Never train on a control's outputs for target instances.
2. **Expert iteration across the family.**
   - Every K instances, retrain the LoRA on ansätze that matched or improved the best value found.
   - Plot the learning curve: effort to record vs. round.
3. **Test-time RL on hard instances**, AlphaProof-style.
   - Use GRPO-style group-relative policy gradients (or rejection-sampling fine-tuning) on the LoRA only.
   - Run on the instance and on an *automatically generated* neighbourhood (e.g. neighbouring parameters).
   - Reward = normalised objective improvement, plus a diversity bonus.
   - Anchor to the base model with D12.8's ℓ_ret, a KL term to the frozen model.
4. **Anti-collapse and retention.**
   - Track distinct-ansatz counts every round.
   - Consider T11.7 null-space adapters or ℓ_ret, so that test-time learning cannot erase the base model's breadth.

### 4.5 Search loop and serendipity ledger

- **Search loop.** An evolutionary archive (FunSearch/AlphaEvolve-style islands) in which the LoRA is the mutation
  operator.
- **Serendipity ledger.**
  - Every verified object, plus objects derived from it by fixed, pre-registered derivation rules, is checked against
    **every** entry of the record.
  - Each improvement is logged with provenance: the target worked on, the arm, the LoRA checkpoint, the seed and the
    time.
  - Unrequested improvements are the serendipitous discoveries (D6.9 L3).

### 4.6 Arms (matched budgets; L2's training compute is charged to L2)

| arm | what it is |
|---|---|
| **L2** | the LoRA system of §4.2–4.5 |
| L0 | the same loop with the frozen base model |
| L0-ICL | the same loop with the frozen model and in-context examples instead of weight updates |
| S-GP | the same loop with symbolic mutation of ansätze |
| S-lib | a fixed, enumerated library of standard ansätze with the same solver |
| C-1× / C-10× | the strongest classical method for the family (e.g. simulated annealing or tabu on raw objects, seeded identically), at 1× and 10× budget |

### 4.7 Prior art to read

These pointers come from `lab/Routes to legitimate serendipitous discovery.md`, lines 21–61. Verify each yourself and
look for anything newer from 2026.
- **TTT-Discover** (arXiv 2601.16175): test-time training of Qwen3-8B for discovery. The closest paradigm; it fell
  short of the state of the art on *contested* continuous constants.
- **PatternBoost** (arXiv 2411.00566): small transformers alternating with local search; found a new extremal object.
- **FunSearch:** an open StarCoder-15B improved a cap-set capacity bound.
- **AlphaEvolve.**
- **Prescribed-automorphism (Kramer–Mesner-type) constructions** for designs and codes.
- **For the magma track:**
  - ALPS (arXiv 2608.15979);
  - Trace-Tree (arXiv 2609.05690);
  - the no-LLM SAIR Stage-2 cascade (arXiv 2609.00706), a strong symbolic control.

---

## 5. Choose the target family (log the scoring)

**The project's own contingency applies.** The research report behind phases 5–6
(`lab/Routes to legitimate serendipitous discovery.md`, go/stop table row K2, around line 240) says: "if the order-five
frontier has closed, move to ALPS laws of order ≥ 6 or to route 2." `lab/PHASE5_PLAN.md` did not copy this row. The
order-5 frontier **has closed**: after the Order5 repository's claims, about 8 questions remain open (§2). Phase 7 is
therefore the logical continuation, not a detour.

**Scoring criteria:**
- C1: number of verified genuinely open instances;
- C2: verification cost;
- C3: whether enumeration can reach the records;
- C4: leverage from LLM-proposed structure;
- C5: competition (last-improvement dates, active groups);
- C6: fit with one 24 GB GPU plus 16 CPU threads;
- C7: continuity with the lab.

**Candidates, ranked by recommendation (verify each):**

- **A. Route 2, long-tail discrete record tables. Recommended as primary.**
  - Examples:
    - covering designs C(v,k,t) in the La Jolla Covering Repository;
    - constant-weight codes A(n,d,w) in Brouwer's tables;
    - linear-code bounds (codetables.de);
    - less-contested Ramsey cells;
    - no-isosceles sets;
    - Sperner-type families;
    - explicit counterexample searches for open conjectures (PatternBoost-style).
  - Why recommended:
    - thousands of independent, genuinely open entries (exact values unknown), which supply power for Q1 and many
      chances for Q2;
    - objects certify themselves;
    - records are typically group-invariant or algebraic constructions, exactly the "structure" an LLM can propose;
    - small learned models have published wins in this genre.
  - Risks:
    - strong classical controls (annealing, tabu);
    - harvesting of famous tables (nine new Ramsey lower bounds in Mar–Apr 2026, arXiv 2603.09172). Pick
      under-attacked entries: check last-improvement dates and methods.
    - It leaves the magma domain, while staying with certified constructions.
  - My default inside A: **covering designs with an automorphism-group ansatz.** The LoRA proposes permutation-group
    generators in a small DSL; the solver picks a union of orbits by ILP/greedy/local search. Constant-weight codes,
    with group-invariant clique search, are the second choice.
- **B. In-domain magma questions, open everywhere. Recommended as a secondary track** on the same engine, with a fixed
  small budget plus zero-cost ledger entries. The record is in `lab/protected/phase5/record5.py` and
  `lab/protected/phase6/record6.py`; re-check each with a status-only subagent before using it.
  - **G0, moonshot.** E677 ⇒ E255 for *finite* magmas. E677: x = y*(x*((y*x)*y)); E255: x = ((x*x)*x)*x.
    - Goal: a finite magma satisfying E677 in which E255 fails.
    - Known: Mace4 exhausts size 8, and the blueprint excludes linear and linear-extension counterexamples.
    - This is the last open implication of order ≤ 4 in the ETP (ETP paper v2, Dec 2025). Re-check it.
  - **G1, infinite side** (Table 20.2, finite models trivial). E9663: x = y*((z*y)*(x*(x*y))), dual E36487.
  - **G2, both sides.** E23357: x = ((y*x)*y)*(x*(y*z)), dual E23653. A nontrivial *finite* model would settle the
    Austin question (not Austin).
  - **G3, finite side** (Table 20.3; a nontrivial finite model means the law is not Austin):
    - E13102 / E33273;
    - E20911 / E25087;
    - E23337 / E23354;
    - E17260 / E28740 (open per Trace-Tree v3; Order5 status unchecked);
    - plus G2.
  - Channels:
    - **Finite-model ansatz** for G0/G2/G3. Carrier Z/n, GF(q), products or small groups; an operation template with
      holes; SAT/z3 fills the holes. Fitness = violated law instances.
    - **Clause channel** for G1 and the infinite side of G2: the existing `lab/protected/phase6/clause6.py`, with
      LoRA-proposed multi-clause programs. Graded fitness = the `semantic_test` pass rate.
- **C. ALPS laws of order ≥ 6** (in-domain; thousands of instances).
  - Needs the ALPS corpus and judge (github.com/EricX22/ALPS). That is a **download**, so it needs the user's OK.
  - Needs a record check against later work (SAIR Stage 2, YanbiaoLab repositories).
  - Expect strong symbolic controls.

Whichever you choose, the firewall (§7) applies. If the user states a preference, follow it.

---

## 6. Pre-registered ladder (write `lab/PHASE7_PLAN.md`, then build and freeze `lab/protected/phase7/` before any arm touches a target)

- **Gate A: LoRA advantage on held-out instances with known answers.** Cheap and decisive. Q1 is decided here.
  - **Family A:** split entries with known record values into training and held-out sets by a salted hash.
    - Primary statistic: solver/GPU effort to reach the record value, or the best value at a fixed budget.
    - Arms: L2 vs L0, L0-ICL, S-GP, S-lib, C-1× and C-10×.
  - **Family B:** planted instances. These are laws satisfied by sampled structured magmas or clause programs whose
    small models are trivial. Hold them out by hash, and generate them only from non-target material.
  - **Defaults** (change only before the freeze, with a reason):
    - ≥ 60 held-out instances, more if a power simulation on training instances says so;
    - L2 must win on ≥ 60 % of the paired instances where the arms differ;
    - one-sided exact sign test p < 0.01 against each control;
    - L2 must beat C-10× on the primary statistic;
    - ≥ 3 L2 seeds.
  - **PASS:** start the main runs.
  - **FAIL:** go to the research phase (§9), then a new, separately frozen design (A2, A3; at most 3 designs before
    reporting failure).
- **Main: genuinely open instances.** Budget per instance is equal across arms. For every candidate:
  1. exact verification;
  2. serendipity ledger;
  3. independent verification (§8);
  4. record re-check;
  5. credit decision (§1).
- **Replication.** Re-run the decisive L2 configuration with a fresh seed on fresh open instances, where they exist.
  Report both runs.

---

## 7. Integrity rules (binding; breaking one voids any result)

**Acceptance and the firewall**
- Proposers only propose; exact checkers accept. No certificate, no discovery.
- **Firewall: you solve nothing yourself.**
  - You write no construction, ansatz, hint, program, seed, table or in-context example for any *target* instance.
  - You do not study target instances to tailor a DSL, prompt, ordering, limit or solver.
  - DSLs, prompts, decoding, budgets, solvers, derivation rules and acceptance code are fixed and logged before an arm
    touches a target.
  - Public record objects (e.g. the current best-known design) may be used as starting points **only** if every arm
    gets them identically. Log this.
  - If you recognise a construction for a target from your own memory, do not use it, and log that you recognised it.
- **Training data:**
  - machine-certified artifacts of non-target instances;
  - plus the arm's own verifier feedback, where the plan pre-registers test-time RL **and** the matched controls receive
    the same feedback.
- **Provenance.** Log every prompt, proposal, LoRA checkpoint and solver call (arm, seed, version, clock time).

**Plans, data and claims**
- **Bars are never lowered.** An infeasible threshold is reported as failed, not moved. Freeze with a hash manifest
  (`lab/protected/phase7/MANIFEST7.sha256`) and a pytest that checks it. Refine only before the freeze, with reasons
  in `lab/NOTEBOOK.md`.
- **Sealed sets are for the human only.** Never generate or read them (`make_sealed*` refuse without
  `--i-am-the-human`). Gated pools are readable only through their protected gate scripts.
- **Labels.** Never call anything "new to mathematics" without the §1 record check on the day. The default label is
  "new to this system".
- **Reporting.**
  - NOTEBOOK entries carry system-clock times.
  - Every reported number is computed by a script from stored files.
  - Negative results and control discoveries get equal prominence.
  - The user once withdrew a side session for lowering rigour: rigour beats speed of claims.

**The machine and the files**
- **Processes.** Never kill or touch processes you did not start. Leave the user's other work alone (e.g.
  `D:\envs\audiogen`).
- **Settings.** Never modify system or security settings. GPU and power settings belong to the user. Smart App Control
  was turned off by the user on 2026-11-09.
- **Downloads and installs** need the user's explicit OK (name, source, size), asked once in a batch. Once the loop
  has started, none.
  - Not approved as of 2026-11-09: Trace-Tree code (github.com/YanbiaoLab/trace-tree-magmas) and the ALPS corpus and
    judge.
  - Approved and present: Qwen3-8B.
  - Order5-Austin-Law-Proofs: read **status only**, never its constructions.
- **Protected files.** Never delete or overwrite `mathematical_discovery_final.pdf` or `latex/`.
- **Git.**
  - `lab/` is a git repository; its history was restored at 14:21 (§2). Before your first commit, create branch
    `agent/phase7-<yyyymmdd>` from the current HEAD.
  - The project-root files (`frontier.md`, `PROMPT_FABLE_R0.md`, the paper) are outside the repository. Snapshots of
    the charter and prompt as handed over are in `lab/handoff/`. When you change the charter materially, add a new
    snapshot there and commit it.
  - Commit with `-c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com"` and the trailer the app gives
    you.
  - Never force-push.
  - Keep caches, adapters and large run files out of git (`lab/.gitignore`).
  - Commit at least hourly.

---

## 8. Verification and claim protocol

1. **Exact lab verifier.** Frozen in `lab/protected/phase7/`, with a pytest.
2. **Independent verification.** One subagent per candidate.
   - It must not read the lab code. It writes its own checker.
   - Exhaustive tests where feasible; adversarial tests otherwise.
   - It produces a **complete Lean 4 proof** where feasible: core Lean 4.35.0 or Mathlib, with no `sorry`,
     `native_decide` or `admit`.
     - Finite objects: `decide` over explicit tables at moderate size.
     - Algebraic constructions: symbolic proofs.
     - Infinite clause models: least-fixed-point inductive proofs, as in `lab/proofs/phase6/<law>/`.
   - Where Lean is infeasible because of object size, use two independent checkers in different languages, and
     publish the object.
   - You re-compile every Lean file yourself and record its sha256 and axioms. Phase 6 example:
     `lean.exe +leanprover/lean4:v4.35.0 E5837.lean` gave exit 0 with propext, Classical.choice and Quot.sound.
3. **Record re-check on the day.** Use a status-only subagent wherever the firewall requires one.
4. **Label precisely**, e.g.:
   - "new best-known upper bound C(v,k,t) ≤ N (previous record M, source/date)";
   - "settles open entry …";
   - "independent re-derivation of a claim in …".
5. **Credit decision (§1), then tell the user.** Include the verified object, the attribution table and what remains
   unverified. Any submission to a public table, repository or forum is an outward-facing action: the user decides.

---

## 9. Research phases

### R0, the first block of phase 7 (on battery; prompt in `PROMPT_FABLE_R0.md`)

Pure research and run preparation. No runs.

Deliverables:
- `lab/research/PHASE7_R0.md`, a research memo with:
  - a gap ledger (§3): each gap → evidence → mechanism → mathematical justification → test;
  - Q1 and Q2 as formal, pre-registrable statements in the paper's notation;
  - the family decision (§5);
  - the LoRA mechanism, with a falsifiable prediction;
  - risks and kill criteria.
- `lab/PHASE7_PLAN.md`, marked **DRAFT — NOT FROZEN**.
- `lab/RUNBOOK_PHASE7.md`, the ordered steps for AC power.
- One batch of questions for the user.

### Later research phases (when a gate fails or progress stalls)

- **Bounds.** At most about 2 hours and at most one literature subagent with a precise question. Results go to
  `lab/research/PHASE7_R<n>.md`. Read no construction for a target instance.
- **Good questions to ask:**
  - test-time RL for discovery with models of 8B or less (TTT-Discover and its follow-ups);
  - diversity-preserving RL;
  - solver-in-the-loop RL;
  - LLM-guided symmetry or ansatz selection for designs and codes;
  - LoRA stability under on-policy updates.
- **Output:** a new pre-registered design, never a relaxed bar.

---

## 10. Environment and assets (verified 2026-11-08/09)

| item | value |
|---|---|
| project root | `D:\Claude\Project_LoRA`; the lab is `lab/`. Run tools from `lab/` as `python -m tools.<name>`, with `PYTHONPATH=D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab` |
| Python | `C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe` (3.13), outside the project and unaffected by the move |
| libraries | torch 2.14.1+cu130, transformers 5.22.2, peft 0.21.2, accelerate 1.15.0, numpy 2.5.4, scipy 1.18.1 (`optimize.milp` = HiGHS), sympy 1.14.0, networkx 3.7, z3-solver 5.3.3.0. **Not installed:** trl, python-sat, ortools, numba, vllm, bitsandbytes |
| models | `C:\Users\dimen\mdtools\models\{Qwen3-0.6B, Qwen3-1.7B, Qwen3-4B, Qwen3-8B}` |
| Lean | `C:\Users\dimen\.elan\bin\lean.exe +leanprover/lean4:v4.35.0 <file>`; elan has no default toolchain, so always pass the `+toolchain`. Mathlib project: `C:\Users\dimen\mdtools\lean\MDProofs` |
| GPU | RTX 5090 Laptop, 24 GB, 175 W, on AC only (§0). Run `tools.gpu_preflight` first. Thermals reach 87–88 °C; watch for WDDM spill |
| CPU / RAM | Intel Core Ultra 9 285H, 16 threads; 31.4 GB RAM |
| shell | Windows PowerShell 5.1: no `&&`. Double quotes inside native-exe arguments are stripped, so write Python to files instead of `python -c`. Use `python -u` for live logs. Never round-trip UTF-8 through `Get-Content \| Set-Content` |
| memory | the previous session's notes are in `lab/handoff/memory/` (README lists the outdated ones); save the still-valid facts into your own memory |

**Reusable code (paths under `lab/`):**
- **`src/qwen5.py`** (sha256 45cdd733…): a pure-PyTorch Qwen3 runtime.
  - `load(name, adapter)`.
  - `generate`: shared-prefill sampling, token masks, work units within a KV token budget.
  - `train_lora(examples, out_dir, name, r, steps, lr, batch, micro, seed)`.
  - Measured:
    - 8B LoRA: 300 steps at batch 16 in 2,051 s, peak 17.0 GB.
    - 4B LoRA: 400 steps in 952 s, peak 9.0 GB.
    - 8B fp16 weights: 15.3 GB.
  - Missing, to build: a GRPO / expert-iteration trainer, and checkpoint/resume.
- **`protected/phase6/clause6.py`** (sha256 95ffd059…) and **`clausedsl6.py`**: the sound clause-model checker and
  its DSL.
  - Functions: `check_F`, `check_law`, `semantic_test`, `mask_search`; `patch_program`, `generalizations`.
  - Calibration: 22/32. Six certifications were independently verified.
- **Records and parsing:** `protected/phase5/record5.py` and `protected/phase6/record6.py` (laws and dated status);
  `protected/phase5/terms5.py` (`parse_law`, `dual`, `show_law`, `class_key`); `protected/phase5/rewrite5.py`
  (unfailing completion).
- **Patterns to copy:**
  - symbolic-control runners: `tools/maskbase6.py`, `tools/symbase6.py` (process per instance, timeouts);
  - training-data generators: `tools/clausedata6.py`, `tools/clausedata6p.py`;
  - training: `tools/train6c.py` (firewall assertion at training time);
  - background chains: `tools/chain6*.ps1`;
  - the earlier protected/gate/manifest layers: `protected/phase4/`, `protected/phase5/`.
- **Lean:** templates for least-fixed-point clause models in `lab/proofs/phase6/<law>/`; the lab's own Lean-proved
  bound in `lab/proofs/EffortSharp.lean`. The root folder `proofs/` holds the paper's own Lean proofs.

---

## 11. Checklist (in order)

0. **Power check (§0).**
   - On battery and R0 not done: run R0 with `PROMPT_FABLE_R0.md`, produce its deliverables, and stop.
   - On AC: if R0 is not done, do it first (no runs while doing it).
1. **Housekeeping.** Confirm no lab Python process is running (none was at 13:08 on 2026-11-09). Create branch
   `agent/phase7-<yyyymmdd>` in `lab/` if R0 has not already done so (§7, Git).
2. **GPU preflight.** Run `python -m tools.gpu_preflight` from `lab/`. On exit 1, ask the user to check power
   settings; never change settings yourself.
3. **Read** (R0 already covers this; after a compaction, re-read §0's recovery list):
   1. this file;
   2. `lab/SESSION_REPORT_PHASE6.md`;
   3. `lab/PHASE6_PLAN.md` §2–3;
   4. the tail of `lab/NOTEBOOK.md`;
   5. `lab/PAPER_DIGEST.md`;
   6. the `work/blueprint.md` anchors (§2);
   7. `lab/Routes to legitimate serendipitous discovery.md`, lines 21–61;
   8. `FABLE_HANDOFF_PLAN.md` §5;
   9. `lab/handoff/memory/*.md`.
4. **Ask the user once, in one batch** (or use the answers to the R0 batch):
   - downloads and installs, each with name, source and size. Likely candidates:
     - `python-sat`, for a strong SAT control;
     - data for the chosen table family;
     - the ALPS corpus, if C;
     - optionally `ortools`;
   - the target-family preference.
5. **Record check and family choice.**
   - Use a status-only subagent to record-check the candidate open instances: which entries or questions are open
     everywhere, and when they were last improved.
   - Choose the family (§5) and log the scoring.
6. **Pre-register and freeze.**
   - Finalise `lab/PHASE7_PLAN.md`: targets, gates, arms, budgets, statistics, firewall, attribution, verification.
   - Build `lab/protected/phase7/` and freeze it (manifest + test).
7. **Build the engine (§4) and run Gate A.**
   - Run Gate A in the background with checkpoints.
   - Meanwhile prepare the main runs and the serendipity ledger.
8. **After the gate decision: main runs, or the research phase.**
   - Keep the NOTEBOOK current, and commit at least hourly.
   - At the end, write `lab/SESSION_REPORT_PHASE7.md`.
   - Tell the user plainly whether the LoRA earned credit. If it did not, name the pre-registered test that stopped it.

---

## 12. Decisions left to the user

- Approving the downloads and installs requested in the batch.
- A preferred target family. Default: §5's recommendation.
- Whether the previous session should also copy `lab/artifacts/` (old adapters) and the old untracked run outputs
  into this folder. They stay available for about a week. The git history is already restored.
- Any submission of a verified result to a public table, repository or forum. That is outward-facing, so the user
  decides.
- Model and cost policy: Fable 5.2 throughout, or a cheaper model for routine phases.
