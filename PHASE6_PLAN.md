# PHASE 6 PLAN — settle an open order-5 magma law, with the LoRA proposer as the demonstrable discoverer

Written 2026-11-09 09:05, before any phase-6 run. **Re-read after every compaction** (with the NOTEBOOK tail).
Phase 5 is closed (K1 triggered, 0 ledger hits); nothing here changes its results.

## 0. The user's instruction (09:00)
"push harshly for solving at least one of the 84 open order 5 magma laws ... combine our intelligence with the
strongest Model we can reasonably use ... Be careful not to solve it yourself, we need to be able to demonstrate that
the LoRA implementation we are pushing for is the thing that was able to make the discovery and not you ... If you're
failing continue the loop and add in a research phase ... succeed as quickly as reasonable."
Smart App Control was turned off by the user: z3, scipy, transformers, peft and Lean load again (checked 09:00).

## 1. Targets
The 84 open laws of phase 5's observation set (record5.open_96(): 62; UNKNOWN_FINITE_24 minus E17260/E28740: 22) are
now DECLARED TARGETS (42 duality classes; a settlement of one member settles its dual by the opposite magma).
Settlement = a certified nontrivial model (for the 62 Table-20.2 laws, with ETP's finite triviality, the law is
Austin) or a certified proof that the law forces triviality.  A structure built for target A that also satisfies
another open law B is recorded as a cross-hit (B was not the target at that moment).

## 2. Firewall: the agent does not solve anything
- The agent writes no construction, hint, operation, seed or in-context example for any open law, and does not
  study open laws to tailor a DSL, prompt, ordering or limit.  DSLs, prompts, decoding, budgets and acceptance code
  are fixed and logged before an arm touches an open law.
- Prompts are generic; the only open law a prompt may contain is the target itself.  In-context examples and
  training rows come only from machine-certified artifacts of non-open laws (generated laws, the 10 Table-20.1 laws,
  published constructions for other laws re-certified by our checker).  An automatic check asserts this.
- Every prompt and every proposal is stored with its provenance.

## 3. Attribution (who made the discovery)
A settlement is credited to **the LoRA** iff (1) an L2 arm (Qwen3 + LoRA trained only on certified artifacts of
non-open laws) produced it; (2) the matched controls on that law at at least the budget L2 used -- L0 (same base
model, prompt and decoding, no LoRA) and the symbolic arms of the same channel -- did not; (3) the symbolic arms at
10x that budget did not (reach audit).  Otherwise it is credited to the arm(s) that found it ("shared" if several);
control discoveries are reported with equal prominence.

## 4. Channels and stages
- **Stage A (immediate):** the phase-5 hint channel (C2: extra equation -> unfailing completion -> ground-convergent
  certificate) aimed directly at the 42 class representatives: arms L2 (phase-5 LoRA), L0, S1 (enumeration), S0
  (random), k = 256 hints per law each; LLM arms T 1.0, oversample 4.  Frozen phase-5 acceptor.
- **Stage B (main):** an integer-model channel (C3).  A proposal is a binary operation on Z written as one Presburger
  expression (x, y, integer constants, + - , constant *, // and % by positive constants, abs, min, max, comparisons,
  conditional expressions) -- the family of the ETP's published infinite models (e.g. x*y = 2x - floor(y/2);
  x*y = x - sgn(y - x)).  Graded fitness = violation rate of the law on a fixed finite sample of integer tuples;
  zero violations -> z3 proof that the law holds for ALL integers (negation unsatisfiable) -> Lean 4 certificate
  (omega).  Search: FunSearch-style evolution per law (archive of best programs; the proposer sees the law and the best
  programs with their scores).  Arms: L2-int (LoRA trained on certified integer models of non-open laws), L0-int,
  S-GP (symbolic mutation of the same archive), S-rand; matched by number of evaluated programs.
- **Stage R (if no settlement):** a research phase on methods (not on specific open laws), then new channels.
- **Model:** Qwen3-4B (local).  Qwen3-8B only after the user's explicit download approval (filename/source/size).

## 5. Certificates and vetting
C2: convergent system re-checked by rewrite5 and the independent stdlib checker.  C3: z3 unsat of the negated law
over Z, Lean 4 `omega` proof compiled by the kernel, and an independent numeric re-evaluation.  Before any claim: the
record re-checked on the day (blueprint ch. 20, Trace-Tree repo/abstract, ALPS, web search for the E-number); label
"settles open entry E#### of the ETP record (as of 2026-11-09)" -- "new to mathematics" only after that check.

## Additions after the research phase (09:35-09:55; logged in NOTEBOOK before any LLM arm touched the new channel)
- **C5 clause models** (protected/phase6/clause6.py, clausedsl6.py): the Trace-Tree family with our own sound checker.
  Symbolic arm S-mask = all single-clause masks of the law and its dual (Trace-Tree's search); S-gen/S-patch =
  generalisations and greedy patching.  LLM arms: L0c (Qwen3-8B, prompt p6clause-v1, 3 in-context examples from
  certified programs of Table-20.1 laws), L2c (Qwen3-8B + LoRA trained on certified programs of non-open laws only).
  Attribution as in section 3: a program found by L2c counts for the LoRA only if S-mask/S-gen/S-patch do not certify
  the same law and L0c does not either.
- C3 (integer models) is dropped as the main channel: no Presburger map Z^2 -> Z is injective (research agent).

## Progress
- [x] 09:01-10:05 Stage A (hint channel, 42 classes, k 256): S1 0, S0 0, L0 (4B) 0, L2 (4B LoRA) 0, L0 (8B) 0
- [x] 09:21-09:42 deep completion of the 42 classes alone (symbolic, 10-30x limits): 168/168 LIMIT
- [x] 09:47 S-mask on the 84 open laws: E5833/E40070 certified (SYMBOLIC credit; provisional; vetting running)
- [x] 10:31 checker induction (back-links + joint premise re-checks): calibration 10/32 -> 22/32
- [x] 10:35 S-mask v2 on the 84: 5 classes certified (E5833, E36514, E11205, E11280, E21714 + duals); 10:43 S-patch:
      E5837/E40221 (2 clauses).  10:12-11:06 all six independently VERIFIED (Lean 4, re-compiled).  SYMBOLIC credit.
- [x] 10:52-11:01 8B hint LoRA (L2h-8B) on the 42 classes: 0/42
- [ ] clause arms L0c-8B / L2c-8B: NOT RUN TO COMPLETION -- the PC rebooted at 12:55 during L0c-8B (no output)
- [x] 11:25-11:30 record check: all six classes already claimed in an unrefereed Sep-2026 repository (status only read);
      open everywhere: E9663/E36487, E23357/E23653 (infinite side) + finite side of five Table-20.3 pairs
- [x] ~13:15 PHASE 6 CLOSED, INCONCLUSIVE (user's decision; no re-run). Report: SESSION_REPORT_PHASE6.md.
      Continuation: frontier.md (Phase 7 charter for a fresh Fable 5.2 session).
