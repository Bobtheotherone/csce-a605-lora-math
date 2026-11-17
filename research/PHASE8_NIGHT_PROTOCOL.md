# Phase 8, night run of 2026-11-16/17: protocol (written before any target is touched)

Goal (the user, 2026-11-16 22:15): one verified piece of new mathematics made by the LoRA, within the framework of
Rathbun and Mercado-Barbosa. Rules in force: `handoff/INVARIANTS.md` Part A. This file fixes the machinery and the
controls before the open laws are used (A1, A7). Times in the notebook come from the system clock.

## 1. Channel

Collapse channel. For a magma law L, the proposer offers candidate equations; Vampire 5.1.0 decides every step
(`p8.chain2.legs2`); a solved chain is a list of proved lemmas followed by a proof of x = y, and compiles to a core-Lean
certificate of ALPS's `Problem.TrivialGoal` (`p8.lean_cert`, `p8.arm8b cert`).

## 2. Arms (all through `p8.arm8b run`, identical settings)

| arm | proposer |
|---|---|
| L1 | Qwen3-4B + LoRA `artifacts/phase8/step-4B-r0` (trained on `runs8/data/step_rows.json`, sha256 52045bab...) |
| L0 | untrained Qwen3-4B, same prompt and decoding |
| Srand | random small equations |
| Senum | canonical small equations in size order (`p8.controls8`) |
| Sretr | lemmas of the nearest training laws (`p8.controls8`, retrieval of the training programs) |
| none | no candidates: the prover alone at leg time (inside every arm: x = y alone from the law) |
| P10 | the prover alone at 10 times the budget (section 5) |

Settings: prompt `p8step-v1`, k = 32 candidates per law and round, T = 1.0, top-p 0.95, at most 72 new tokens,
6 rounds, patience 3, leg time b = 2 s, strategies D10 and LRS, budget 150 prover-seconds per law, seed 0, leg engine
`single_c` (every candidate alone for 0.3 s, up to 2 passes; then the rest through multi-goal legs and x = y alone).
The engine was chosen on non-target laws only (`runs8/night/leverage/`: on the 39 slowest stored proofs at 0.5 s,
prover alone 1, lemmas of the stored proof through multi-goal legs 7, through `single_c` 20-21).

## 3. Law sets

- `known` (115 laws, non-target): laws resolved in the public record but hard for quick provers (103 ALPS
  evaluation-pool rows outside the frozen list, 12 ALPS TRIVIAL rows our clean strategies did not prove at 5 s). No
  resolution or witness is read. It is the benchmark for "does the LoRA beat the prover on hard laws": measured first.
- `hard_c*` (targets): ALPS hard-tier entries of the frozen open list (sha256 f58e653d...) without a
  checker-accepted clause program in the symbolic sweep `p8.sweep8` at the time the set is built.
- `open_c*`: laws the ALPS release lists as OPEN (unclassified by its screening). They are not benchmark entries and
  not in the frozen list; a result on them is labelled exactly so.
- The phase-5 development set `dev` (ids below L0300) is secondary: 106 of its unsolved laws have finite models.

## 4. What counts

- checker-accepted: Vampire refutations for every link. Verified: the core-Lean certificate compiled here, axioms
  within propext, Classical.choice, Quot.sound, no sorry, sha256 recorded (A2).
- Before a hit is reported: ALPS judge on the certificate (`p8.alps_judge8`), Trace-Tree check for frozen-list ids
  (`tools.tt_check`), and a public-record check on that day (A7).
- Serendipity (A6): every proved cut of every solved chain is offered to all other laws of the same pool, and every
  newly proved-trivial law A is tested against the open laws B for B |- A.

## 5. Credit (A7), fixed before any candidate exists

For a law X solved by L1 with settings S and charged cost c (prover seconds of X in the L1 run, plus X's share of
the sampling time, plus its share of the training time):
1. L0, Srand, Senum, Sretr on X with the same settings S (L0 and Srand with seeds 0, 1, 2);
2. P10: `--mode casc`, D10 and LRS, each with a time limit of 10 c (at least 600 s).
LoRA-made only if none of them solves X. If any does, the credit is shared or the control's, reported with equal
prominence. Symbolic results (clause programs of the sweep, laws the prover alone proves) are control results.

## 5b. Version 2 of the engine (2026-11-16 23:45, still before any target is touched)

Measured on non-target laws only (the 39 slowest stored proofs and the `known` benchmark):
- Vampire has no hint mechanism; Prover9 has one (Veroff's hints, "proof sketches"). With the lemmas of the stored
  proof as hints, Prover9 at 1 s proves 22 of the 39 slowest laws (alone: 2; 30 % of the lemmas: 11).
- `known`, Prover9 at 10 s, round 0: no hints 7 of 115, LoRA hints 14, retrieval hints 15. Vampire alone: 6 at 5 s,
  9 with `--mode casc` at 60 s.

So the arms on the open laws use the leg engine `hints9`: all candidates of a law (all rounds) are hints of one
Prover9 run per round (conjecture x = y, b = 10 s). A hint is never assumed, it only orders the search. A Prover9
proof is then re-proved link by link by Vampire (`certify_chain`), and only that chain counts as solved and compiles
to the Lean certificate. Provers (downloads approved by the user at 23:10): Prover9 2009-11A (Ubuntu package),
Twee 2.6.1 (GitHub release, sha256 fe5159ba...).

Settings on the open laws: k = 32, first pass 2 rounds (more rounds may follow in the same run directories), b = 10 s,
T = 1.0, top-p 0.95, at most 72 new tokens, seed 0, sampling over the allowed token columns (same distribution).

Credit for a law X solved by the LoRA-hint arm (replaces section 5, items 1 and 2):
1. the same engine and settings with hints from L0 (untrained model), Srand, Senum and Sretr (L0 and Srand with
   seeds 0, 1, 2);
2. no hints: Prover9 alone at the arm's Prover9 time on X and at 10 times that (at least 600 s);
3. other provers alone at 10 times (at least 600 s): Vampire `--mode casc`, Twee.
LoRA-made only if none of them proves X. The retrieval-hint arm is run on the open laws as well; a law it solves is a
control result (hint-guided symbolic search), reported with equal prominence.

## 6. Human-written machinery to credit next to any result

The prompt, the leg engines, the equation alphabet mask, the prover strategies, the certificate translator and the
training-row sampler are human/agent-written. The LoRA contributes the candidate equations only.
