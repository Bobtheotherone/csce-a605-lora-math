# Handoff: a serendipitous mathematical discovery made by LoRA, in David's framework

Packed 2026-11-13 16:01:10 (system clock) by the previous agent (Claude Fable 5.2, later Opus 5.5), at the user's request.

## 0. In one page

**The user's request for this handoff (2026-11-13, verbatim).** "Look, I think that we just need to make a handoff
that will task a very strong model with trying to make a serendipitous discovery with LoRA using the framework that
David provided. I will be honest, it feels like our current direction is addindg too much governance and not just
allowing any serendipitous math to be discovered by LorA. I say we take everything we learned, make a complete
handoff.zip, along with certain verified invariants that the other agent must consider regardless of
implementation, and we give this other agent the freedom to be smarter, and do things with a fresh start/perspective".

**The goal.** A mathematical discovery that is certified, open in the public record, unrequested, and made by a
LoRA-adapted language model. It should come out of the framework of David Rathbun and Radames Mercado-Barbosa: the
paper `framework/mathematical_discovery_final.pdf` and its implementation specification
`framework/lora_discovery_specification.md`.

**Where it stands.**
- There is no LoRA-made discovery yet.
- Learning has had one clear success here, in phases 1–2: proposers trained on certified answers, with the LoRA
  recipe D1, cut verifier effort on benchmark tasks by a large factor.
- Everything since was either beaten by symbolic search or came out null. Phase 7 spent most of its time on
  retention mathematics and pre-registration machinery; that work is summarised in §3 and is history.

**What you inherit.**
- Sound exact checkers, and Lean templates for certifying their output.
- A pure-PyTorch Qwen3 runtime with masked decoding and LoRA training.
- A trained clause LoRA on Qwen3-8B.
- A frozen list of 4,016 open targets.
- One live lead: the clause LoRA's programs were accepted by the lab's checker for 63 ALPS hard-tier laws, which ALPS
  lists as unresolved. None of these is post-checked yet (§5).
- The approvals listed in §7.

**What is fixed.** Only `INVARIANTS.md` Part A. Everything else is your decision: domain, model, DSL, training method,
search, compute split, and what to keep or discard from this lab.

**The previous agent's view [J], to be argued with.**
- The fastest path to *a* certified result is the ALPS hard tier.
- The path to *LoRA credit* lies where enumeration fails. The LoRA must find objects a cheap symbolic search does not:
  multi-clause programs, larger structures, other domains. The one mechanism that has worked for LoRA here, learning
  across many related instances from certified outcomes, should be turned on in rounds. That is David's loop (D12.1,
  T12.3), and it has never been run on a discovery task.

---

## 1. What counts (definitions from the charter, `history/frontier_charter.md` §1)

- **Genuinely open:** open in every public record checked on the day of the claim (INVARIANTS A7).
- **Discovery:** a certified object or proof that changes the public record on a genuinely open question. It is
  *progress* if it gives a new best-known value, and a *resolution* if it settles the question.
- **LoRA-made:** the LoRA arm produced it, no matched control at the same budget did, and symbolic search at 10 times
  the budget did not (INVARIANTS A7).
- **Serendipitous** (paper D6.9, level L3): certified, nontrivial, useful (it strictly improves a public record) and
  not specified in advance. Example: an object found while working on entry A that settles entry B. Every certified
  object is checked against the whole frozen record (INVARIANTS A6).
- **Meaningful LoRA breakthrough:**
  - Q1: a measured LoRA advantage on held-out instances with known answers;
  - Q2: a LoRA-made discovery;
  - Q1 and Q2 together are the breakthrough. Q2 alone is a discovery whose advantage is unproven; Q1 alone is a
    measured advantage without a discovery.

## 2. David's framework in brief

- **Thesis.** LoRA-adapted proposers, trained only on machine-certified artifacts and gated by exact checkers, make
  verified, serendipitous discoveries.
- **The loop.**
  - The model proposes; exact checkers accept (I1, I2).
  - Certified outcomes become training data (D12.1, I7).
  - Training raises the probability of valid candidates, which provably cuts search effort (T12.3).
  - The objective combines task losses, the KL anchor ℓ_ret and an RL objective whose rewards are certified (D12.8,
    P12.9).
  - Retention of old abilities can be exact (T11.7) or controlled (T13.x); learning pays off after a computable
    number of problems (T9.3).
- **What is proved and what is open.** The paper proves the guarantees (status K or P in
  `framework/theorem_verification.json`). Its claims of *advantage* are conjectures C14.1–C14.4, with pre-registered
  tests in the specification §9.
- **Where the statements are.** `framework/blueprint.md`, one line per result. The anchors that matter most, by line:
  - D6.3 repair (123), T6.4 countermodel pruning (124), D6.9 discovery levels (129), D6.13 the discovery operator;
  - T9.3 break-even (159), T11.7 (185), T11.9 (187);
  - D12.1 learning interface (192), T12.3 mass ⇒ effort (194), D12.8 objectives and P12.9 (198);
  - T13.1–T13.4 projected updates, P13.5 (207).

## 3. History in one table

| phase | what was tried | result | lesson |
|---|---|---|---|
| 1–2 | learned proposers for exhaustively checkable repair tasks; LoRA transfer recipe D1 | **success**: mean log-rank 0.033 against 1.19–1.29 without learning; transfer held on held-out families | learning across many related instances from certified outcomes works (T12.3) |
| 3–4 | Qwen3-4B LoRA proposing laws in small finite algebras | laws certified, but all elementary rediscoveries; enumeration matched or beat the LoRA | small spaces belong to enumeration |
| 5 | ETP order-five Austin laws; hints plus completion; 32 Trace-Tree classifications as a calibration ladder | go/stop rule triggered: every arm settled the same 2 of 16 classes | the channel could not reach the new laws |
| 6 | 84 "open" order-five laws; Qwen3-8B; Trace-Tree clause-model channel and checker | six classes got Lean-verified infinite models, **all from symbolic arms**, all already claimed in an unrefereed repository; every LLM/LoRA arm scored 0; the clause LoRA arms never finished (reboot) | check openness first; fine-tuning on symbolic outputs imitates them |
| 7, R0–R4 | covering-design plan (paused, never run); mathematics of LoRA retention (R1–R4, four Lean files) | proofs stand; a covering-design breakthrough was estimated at 3–8 % | — |
| 7, V0–V7 | pre-registered validation of retention methods on Qwen3-0.6B (dev only, never frozen) | the paper's null-space adapter wins on dev, by lexical routing; per-prompt certified projection is null (V7) | retention machinery did not move discovery |
| 7, Stage 0 + hunt | calibration ladder (symbolic, retrieval, LoRA arms); clause LoRA on Qwen3-8B hunting 4,016 frozen open targets | order five: 0 of 52; ALPS hard tier: 63 checker-accepted laws in the first 199 checked; stopped when the machine was needed elsewhere | the ALPS hard tier is reachable; LoRA credit is unproven |

Sources: `history/SESSION_REPORT*.md`, `history/frontier_charter.md` §2–3, `history/phase7/`, `history/NOTEBOOK.md`.

## 4. Lessons

1. **Symbolic enumeration wins small, structured spaces.** On the clause channel, single masks settle most laws
   within a few checker calls (INVARIANTS B2). A LoRA can earn credit only where enumeration explodes or fails:
   multi-clause programs, patches, generalisations, or other domains. In the phase-7 hunt, 57 of 220 distinct
   order-five proposals had more than one clause, but only 5 of the 106 programs accepted on the ALPS hard tier did.
2. **Imitating the symbolic generator teaches the LoRA to be a worse symbolic generator.** Every LoRA here was trained
   on outputs of the symbolic arms, and diversity collapsed: 207 distinct hints per law for the base model against
   14.3 after LoRA; 4.2 distinct programs per law from 256 samples. Training on the system's *own* certified
   successes, in rounds, with diversity kept up, is untested here.
3. **"Open" lists go stale.** Check the record before investing in a target, and again on the day of a claim.
4. **Retention was not the bottleneck.** The paper's null-space adapter is exact but works by lexical routing. The
   lab's per-prompt certificates are sound mathematics, but as a method they gave a null result. If you consolidate
   in rounds, the tanh(ε/4) bound (B1) is a cheap guarantee that verified success is kept; do not build machinery
   around it before there is a discovery to protect.
5. **Governance before signal cost most of phase 7.** The user's direction now is to get a signal first (a certified
   object, ideally one the controls do not find), then run attribution properly.
6. **Rigour that paid off.**
   - Independent Lean verification made the six phase-6 results unambiguous.
   - Checking the record caught that those results had already been claimed.
   - Reading the stored tables, not log tails, caught a false claim.

   Keep these at claim time.
7. **The machine.** It is shared with another LLM; it has a battery and power-cap modes; it has rebooted once. Make
   every long job resumable, run the power watchdog, and stop at once when the user needs the hardware.

## 5. Leads (not instructions; ranked by the previous agent [J])

1. **Finish the ALPS hard tier. Cheap; likely to give certified settlements; LoRA credit unlikely.**
   - State: 736 of the 3,964 targets are sampled. 199 are fully checked, 61 of them with an accepted program; 63
     laws are accepted in all, by operations 6: 11, 7: 32, 8: 20. Data in `data/hunt/`.
   - Next steps:
     1. finish the checks;
     2. run the serendipity pass, the Trace-Tree check and the ALPS judge;
     3. run the symbolic masks on the accepted laws, which takes CPU minutes and sorts LoRA-unique hits from shared
        ones;
     4. Lean-certify a few hits with the phase-6 template, using one independent verifier per candidate;
     5. check the public record.
   - If about 30 % of the hard tier holds, that is on the order of a thousand laws that ALPS lists as unresolved.
     That would be progress on a published record, very likely shared with symbolic search.
2. **Run David's learning loop where enumeration fails. The most promising route to LoRA credit [J].**
   - Take the laws that symbolic masks do *not* settle. Five calibration classes, about 10 % of the ALPS proven-Austin
     laws, and the remaining hard tier qualify.
   - Iterate: propose, certify, add the certified programs to training, retrain. This is expert iteration, or RL with
     a certified reward, anchored by ℓ_ret.
   - Measure effort per round (T12.3) and diversity.
   - This is the phase 1–2 mechanism, which learns across thousands of related instances, applied where cheap search
     stops.
3. **Change the channel or domain** to one where a model's priors about structure matter and enumeration does not
   reach the record. One option is the long tail of record tables, such as covering designs (paused plan
   `history/phase7/PHASE7_PLAN.md`, DRAFT; R0 estimated a full breakthrough at 3–8 %).
4. **Order-five laws open everywhere** (E9663/E36487, E23357/E23653, infinite side). The clause LoRA found nothing in
   256 samples each. The finite side of Table 20.3 needs finite-model search; Mace4 and SAT tools are not approved.
5. **Moonshot:** E677 ⇒ E255 for finite magmas. Mace4 exhausts size 8; linear routes are excluded.

## 6. What exists and how to use it

**The project** is `D:\Claude\Project_LoRA`. The lab is `lab/`, a git repository on branch `agent/phase7-20261109`.
`lab_repo.bundle` in this package holds its full history; restore it with `git clone lab_repo.bundle lab`.

**Environment** (from `lab/`, Windows PowerShell 5.1):
```
$env:PYTHONPATH = "D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab"
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"      # Python 3.13; torch 2.14.1+cu130, transformers, peft, scipy (HiGHS), sympy, z3
& $py -m tools.gpu_preflight                                      # before any GPU work; exit 1 = capped, ask the user
powershell -NoProfile -ExecutionPolicy Bypass -File tools\power_watchdog.ps1   # next to long jobs
```
- **Shell quirks.** PowerShell 5.1 has no `&&`. Quotes inside native-exe arguments are stripped, so write Python to
  files instead of using `python -c` with quotes. Use `python -u` for live logs. `*>>` writes UTF-16. Never
  round-trip UTF-8 through `Get-Content | Set-Content`.
- **Not installed:** trl, python-sat, ortools, numba, vllm, bitsandbytes.
- **Models.** `C:\Users\dimen\mdtools\models\Qwen3-{0.6B,1.7B,4B,8B}`. Qwen3-8B is huggingface.co/Qwen/Qwen3-8B,
  revision b968826d9c46dd6066d109eabc6255188de91218.
- **Lean 4.35 with Mathlib.** `cd C:\Users\dimen\mdtools\lean\MDProofs; lake env lean <absolute path>`. Core-only
  files: `C:\Users\dimen\.elan\bin\lean.exe +leanprover/lean4:v4.35.0 <file>`.
- **WSL2.** Ubuntu with python3 3.14. Vampire 5.1.0 for Linux is at `lab/external/vampire_linux/vampire`.

**Code** (all in `lab_repo.bundle`; copies of the key files are in `tools_snapshot/`):

| what | where |
|---|---|
| Qwen3 runtime: `load`, `generate` with a character mask, `train_lora` | `src/qwen5.py` |
| clause-model checker: `check_law`, `semantic_test`, `mask_search` | `protected/phase6/clause6.py` |
| clause DSL, masks, generalisations, patching, symbolic stream | `protected/phase6/clausedsl6.py` |
| law parsing, duality, canonical classes | `protected/phase5/terms5.py` |
| law lists and dated status | `protected/phase5/record5.py`, `protected/phase6/record6.py` |
| proposer prompt p6clause-v1 and arm | `src/clausearm6.py` |
| clause LoRA training (asserts the training-data firewall) | `tools/train6c.py`; data in `tools/clausedata6.py` |
| hunt: freeze, sample, check, postcheck, status | `tools/hunt7.py`, `tools/hunt_queue.ps1` |
| calibration ladder: symbolic, retrieval and LLM arms; report | `tools/ladder7.py` |
| Trace-Tree check (quarantined) and its index | `tools/tt_check.py`, `tools/tt_index.py` |
| ALPS law extract and ALPS judge under WSL | `tools/alps_extract.py`, `tools/alps_judge.py` |
| ETP history scan (law texts only) | `tools/etp_scan.py` |
| timestamps from the clock | `tools/stamp.ps1` |
| mechanical invariant checks | `tools/check_invariants.py` |

**Data in this package** (`data/`):

| file | contents |
|---|---|
| `hunt_open_list.json` | the frozen open list: 4,097 entries, law texts and status, frozen 2026-11-12 11:06:36, sha256 f58e653d… |
| `alps_sanitized.json` | ALPS law texts and class ids only |
| `clause_rows*.json`, `clause_shots.json` | the clause LoRA's training rows and its 3 in-context examples |
| `hunt/` | raw proposals with provenance, checker results, queue log |
| `ladder/` | ladder results and logs |
| `v7/` | retention-study tables |

**Large assets on this machine only** (not in the package):
- the adapter `lab/artifacts/phase7/L2c-8B` (333 MB);
- `lab/external/ALPS` (commit e831af76);
- `lab/external/equational_theories` (full history, HEAD 8b87204d);
- `lab/external/vampire_linux`;
- the quarantined Trace-Tree clone (commit cb07143b) and its index.

On another machine, re-clone at those commits, after the user's OK (§7).

## 7. Approvals, decisions and the user's preferences

- **Approved by the user:**
  - Qwen3-8B (downloaded 2026-11-09; approval confirmed 2026-11-12);
  - the ETP repository, ALPS, and Vampire 5.1.0 (Windows build 2026-11-12; it does not start, so the Linux build
    under WSL2 was approved the same day);
  - Trace-Tree, quarantined (2026-11-12).
- **Not approved:** Twee, E, Prover9/Mace4, Cygwin DLLs, python-sat, ortools, Olmo 3. Ask for any download or
  install in one batch, with name, source and size.
- **Paused, not cancelled:** the covering-design plan (`history/phase7/PHASE7_PLAN.md`, DRAFT).
- **Stopped:** the retention validation V0–V7. It was never frozen and no confirmation data was touched.
- **The user's preference since 2026-11-09:** no "ultracode", no Workflow tool and no subagent swarms, because
  subagents burn tokens. Subagents are used for:
  - independent verification of a candidate, one per candidate;
  - status-only record checks;
  - at most one literature subagent per research phase.

  Ask the user if you want to change this.

## 8. If you continue the stopped hunt

From `lab/`, with the environment of §6, on AC power and only when the user says the machine is free:
```
& $py -m tools.hunt7 check --batch L2_alps_00000_01000_k32_s0 --mb 3000   # CPU: finishes the checks, then serendipity + Trace-Tree + ALPS judge
& $py -m tools.hunt7 status
& $py -m tools.ladder7 llm --name L2 --model Qwen3-8B --adapter artifacts/phase7/L2c-8B   # CPU: writes the ladder L2 result from its cache
powershell -NoProfile -ExecutionPolicy Bypass -File tools\hunt_queue.ps1                # GPU: resumes sampling (hunt and ladder L0)
```
These are the previous agent's tools. You are free to replace them.

## 9. Contents of this package

See `README.md`. `MANIFEST.sha256` lists every file with its hash, and `INVARIANT_CHECKS.txt` is the output of the
invariant checks at packing time.
