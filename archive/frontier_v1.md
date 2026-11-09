# frontier.md — state of the art of this project, what works, and what still blocks a legitimate serendipitous discovery

Written 2026-11-08 ~17:45 local time by the lab agent (Claude), at the end of phase 4, for a **fresh LLM instance on this
machine** that must continue the work without the conversation history. Every number below is copied from a stored
file named next to it; when a number is an estimate it says so. Paths are relative to the `lab/` git repository unless
they start with `../` (the workspace root that contains `lab/`).

---

## 0. The state in twenty lines

1. The project tests a paper's claim (`../mathematical_discovery_final.pdf`, reconstructed in phase 0) that LoRA-adapted
   LLMs, trained only on machine-certified artifacts and gated by exact checkers, make **verified, serendipitous
   mathematical discoveries**. Proposers only propose; exact checkers (complete finite model checking, Lean 4) accept.
2. Phases 1–2 (benchmarks of certified *repair* tasks) are a clear success: learning from certified labels cuts verifier
   effort by large, fresh-data-confirmed, replicated margins (best proposer K2: fresh MLR 0.033 vs 1.19–1.29 for the
   no-learning baseline P0; transfer recipe D1 confirmed and replicated on held-out families). See `SESSION_REPORT.md`.
3. Phase 3 (pre-registered serendipity, 7 magma classes, law grammar G3) found 73 certified "new-to-this-system" laws,
   but **no discovery** under the pre-registered criteria (usefulness criterion (v) was unattainable by construction);
   decisions P1–P3 INCONCLUSIVE, reported as failed. See `SESSION_REPORT_PHASE3.md`, `PHASE3_PLAN.md`.
4. Phase 4 replaced (v) with an attainable **lemma-usefulness** criterion (v4) measured by a frozen sound prover on
   fresh theorem pools, used Qwen3-4B + LoRA (strongest local model), and fixed many engineering problems. The LoRA
   systems find **useful, unrequested, reserved-half LOOP laws on the free split** (4 per 64-task burst), e.g.
   `x = y*x -> x = y*(x*y)`, which newly lets the prover settle 31/600 theorems (LCB 0.029, break-even 4.3k–7.3k).
5. But: (a) both phase-4 gate queries FAILED (2 of 8 used), so the fresh-data ladder was never reached; D4/Y4 are
   **INCONCLUSIVE**; (b) every law the LoRA certified (69/69) is provable in Lean 4 for *all* loops and is an
   elementary two-step consequence of the loop axioms — **rediscovered, not new to mathematics**.
6. The frontier is therefore not "can the pipeline certify and measure discoveries" (it can, soundly and fast) but:
   **(i) the domain's novelty ceiling, (ii) the proposer's capability ceiling, (iii) evaluation designs whose power is
   destroyed by class imbalance, (iv) a usefulness yardstick that rewards re-deriving what the knowledge base lacks.**
   Section 6 lists every barrier with the evidence; Section 7 lists concrete routes.
7. Untouched fresh data remains: phase-4 fresh pairs (W1, T1) and (W2, T2); phase-3 U1/U2. Sealed pools exist only as
   human-only exporters and were never generated or read.

**UPDATE 2026-11-09 07:00 (phase 5, written after this file):** the report `Routes to legitimate serendipitous
discovery.md` (deep research, route 1 = open order-5 "Austin" magma laws of the ETP/ALPS/Trace-Tree record) was
implemented and run overnight: `PHASE5_PLAN.md`, `SESSION_REPORT_PHASE5.md`, `protected/phase5/` (MANIFEST5).
Result: no discovery — the pre-registered go/stop K1 triggered (the LoRA settles only the 2 calibration classes plain
completion settles) and the sealed O-ledger held 0 hits. **Environment change:** since 2026-11-09 ~02:25 Windows
Application Control blocks regex/scipy/z3/Lean, so `transformers`, `peft` and Lean do not load; LLM work runs through
the pure-PyTorch runtime `src/qwen5.py` with `PYTHONPATH=lab\compat;lab`. Read `SESSION_REPORT_PHASE5.md` first.

---

## 1. Cold-start checklist for a fresh instance

Read in this order: this file → `SESSION_REPORT_PHASE5.md` and `PHASE5_PLAN.md` (latest phase) → `Routes to
legitimate serendipitous discovery.md` (the research report behind phase 5) → `PHASE4_PLAN.md` (pre-registration +
Progress) → `SESSION_REPORT_PHASE4.md` → tail of
`NOTEBOOK.md` (clock-timed log, ~81 KB) → `state.json` (`phase3`, `phase4` keys) → `PHASE3_PLAN.md` →
`SESSION_REPORT_PHASE3.md` → `SESSION_REPORT.md` (phases 1–2) → `README.md` → `PAPER_DIGEST.md` → `../work/blueprint.md`
(the paper's theorem blueprint; the paper is the main guide).

Persistent agent memory (auto-loaded into Claude Code sessions in this project):
`C:\Users\dimen\.claude\projects\C--Users-dimen-AppData-Local-Claude-Data-claude-pzs8sxrjxfjjc-scratch-workspaces-64f30796-ea5c-4027-907e-8980dd21f543-e2591232-178f-4f50-8328-b234919d5763-scratch-2026-11-08-c90d53\memory\`
(`MEMORY.md` index; `phase4-plan.md`, `phase3-plan.md`, `gpu-laptop.md`, `burst-loop-lab.md`, `paper-main-guide.md`).

Environment (verified 2026-11-08 17:30):

| item | value |
|---|---|
| Python | `C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe` (Python 3.13.17) |
| libraries | torch 2.14.1+cu130 (CUDA 13.0), transformers 5.22.2, peft 0.21.2, numpy 2.5.4, scipy 1.18.1, z3 5.3.3 |
| models | `C:\Users\dimen\mdtools\models\{Qwen3-0.6B (1.4 GB), Qwen3-1.7B (3.8 GB), Qwen3-4B (7.5 GB)}`; Qwen3-8B NOT present |
| Lean | `C:\Users\dimen\mdtools\lean\MDProofs` (toolchain `leanprover/lean4:v4.35.0`, Mathlib), `C:\Users\dimen\.elan\bin\lake.exe` |
| LaTeX | Tectonic in `C:\Users\dimen\mdtools\tectonic` (offline: `-X compile -C --keep-logs`) |
| GPU | NVIDIA GeForce RTX 5090 Laptop GPU, 24,463 MiB, driver 617.42, 175 W TGP (ASUS ROG Zephyrus G16 GU605CX; G-Helper) |
| CPU / RAM | Intel Core Ultra 9 285H, 16 logical processors; 31.4 GB RAM |
| OS / shell | Windows 11; PowerShell 5.1 (no `&&`; native stderr wrapping; see §10) |
| git | repo `lab/`, branch `agent/f5ce81ed`, no remote; author used: `-c user.name="Claude (lab agent)" -c user.email="noreply@anthropic.com"` |

Run everything from `lab/`. Tools that import `protected`/`src` work as `python -m tools.<name>`; ad-hoc scripts outside
the repo need `PYTHONPATH=<lab>`.

### Rules the user set (binding; violating them is a failure regardless of results)
- Proposers only propose; exact checkers accept. No certificate, no discovery.
- **Bars are never lowered**: an infeasible threshold is reported as failed, not moved. Pre-registered parts of plans are
  hashed into manifests (`protected/phase3/MANIFEST3.sha256`, `protected/phase4/MANIFEST4.sha256`); after a freeze, no
  bar moves. Refinements only before a freeze, with reasons logged in `NOTEBOOK.md`.
- **Sealed sets are for the human only**: never generate or read them (`make_sealed*.py` refuse without `--i-am-the-human`).
- Gated pools are readable only by the protected gate/confirm scripts (token-guarded functions `_gated3`, `_gated4`); the
  agent must not infer their contents or composition (e.g. do not hash-count LOOP clusters in W-select; do not open
  `runs3/analysis/task_counts.txt` before gate decisions — it may reveal pool composition).
- Never call a law "new to mathematics" without a literature/Mathlib check; default labels: "new to this system",
  "rediscovered".
- Every number in reports must be script-computed from stored results; negative results get equal prominence; NOTEBOOK
  entries carry clock times; hourly commits; never force-push.
- Never kill or touch processes the agent did not start. Never modify system/security settings (GPU power caps are
  fixed by the user). Downloads (e.g. Qwen3-8B, ~16 GB) need the user's explicit OK (state filename, source, size).
  "Once the loop starts: no installs or downloads."
- Never delete or overwrite `../mathematical_discovery_final.pdf` or `../latex/`.
- The user withdrew a "serendipity engine" side-session for lowering rigor: rigor beats speed of claims.

---

## 2. The research program (paper side)

- `../mathematical_discovery_final.pdf` (98 pp.), sources `../latex/` (sec01–sec14, appendix A), claim ledger
  `../theorem_verification.json` (120 blocks: assumptions, dependencies, status, Lean declarations, scripts), audit
  `../mathematical_audit.md` + `../audit/independent_audit_claims.md` (531 claims; 6 FALSE, 13 ILL-TYPED, 49 INCOMPLETE,
  57 VALID-WITH-CONDITIONS were repaired), formal materials `../proofs/` (`README.md`, `lean/`, `python/`, `logs/`),
  implementation spec `../lora_discovery_specification.md` (design invariants I1–I8: propose/accept split, certificate-only
  promotion, well-founded discharge, typed theories, ⊨_n vs entailment, single budget, certified-only training data,
  LCB-only advantage claims), reconstruction log `../execution_report.md`, blueprint `../work/blueprint.md`.
- Key paper anchors used by the lab (see `PAPER_DIGEST.md`): D6.3 repair task (R1 sufficiency, R2 non-vacuity,
  R3 nontriviality), T6.4 countermodel pruning, D6.9 operational serendipity, D8.1 certified rules, T9.3 break-even
  accounting, T12.3 mass ⇒ effort (rank ≤ ⌊1/max_V q⌋), T12.4 counterfactual bounds, D12.8 losses (ℓ_V = −ln q(V),
  ℓ_cf, ℓ_repair), T5.2 paraconsistent (Belnap–Dunn FDE) logic, T11.7/T11.9 exact retention by activation-null-space
  LoRA, T7.4 transport along signature morphisms, conjectures C2 (transfer), C3, C4, C14.1–C14.4.
- Paper v2 (phases 1–3 written up): `../paper_v2/mathematical_discovery_v2.pdf` (136 pp., 0 errors / 0 undefined refs /
  0 overfull boxes), plan `../paper_v2/PAPER_V2_PLAN.md`, sources `../paper_v2/latex/` (snapshot `paper_v2_src/`),
  figure/table generators `paper_tools/make_p12_artifacts.py`, `paper_tools/make_p3_artifacts.py`, number check
  `paper_tools/verify_numbers.py`, overfull check `paper_tools/overfull.py`, map `paper_tools/RESULTS_MAP_P12.md`.
  Phase 4 is NOT yet in the paper.

---

## 3. History with the numbers that matter

### 3.1 Phase 1 (2026-11-08 00:21–03:16): repair benchmark, tracks R/T/F/S — `SESSION_REPORT.md`
- Exact benchmark: 12,629 certified-repair tasks over complete finite universes REL3 (512 relations), FUN4 (256 maps),
  GRAPH5 (1024 graphs), ENDO24 (299 maps x↦ax on ℤ/n); WORD8 (256 words) held out; 50k FDE items. Generators and guards
  frozen in `protected/` (`families.py`, `repair_tasks.py`, `fde.py`, `data.py`, `metric.py`, `gate.py`, `confirm.py`,
  `make_sealed.py`; manifest `protected/MANIFEST.sha256`; ledger `protected/ledger/`).
- Metric MLR = mean ln(rank of first certified repair), pessimistic ties (lower is better).
- Results (fresh, single-use sets): P0 (T6.4 pruning + random) 1.19–1.29; zero-shot Qwen3-0.6B + T6.4 1.214;
  **C1** (LoRA, ℓ_V) 0.550 / 0.455; **K1** (count log-odds) 0.106 / 0.064; **K2** (linear ℓ_V on counts + countermodel
  profile) **0.033 / 0.042**, p@1 0.95–0.96 (≈3.3× fewer kernel checks than P0). Shuffled-label controls land at P0.
- Countermodel memory: sound (0 certified repairs pruned), P0 1.17 → 0.85 alone; its K3 add-on failed the gate.
- Transfer (C2) of C1 to WORD8: +0.172, +0.300, +0.013 on three fresh sets (pooled ≈ +0.11 ± 0.05) — fragile.
- RL with kernel reward: k = 4 does not learn; k = 16 reaches 0.815 vs ℓ_V 0.596.
- Counterfactual ℓ_cf: Sens 0.95 vs 0.52; PairAcc 0.58 vs 0.49; BothCorrect 0.38 vs 0.10.
- Paraconsistent F1 (LoRA on FDE depth ≤ 2): fresh accuracy 0.877 (error 0.123) vs zero-shot error 0.649; explosion
  probes 0/45 → 45/45; depth 3/4 0.78/0.74; depth 5/6 0.62/0.59 (zero-shot 0.30).
- Exact retention: null-space LoRA, protected-prompt max |Δlogit| 2.3e-4 (fp32); consolidation gate passed
  (+0.006 MLR) while a plain adapter failed (−0.026).
- **Track S produced the project's only genuinely new mathematical statement so far**: Lemma S1 (sharpened T12.3(b):
  rank ≤ 1 + min(K − |V|, ⌊(1 − q(V) − q_max + max_V q)/max_V q⌋)) and Corollary S2 (ln rank ≤ ℓ_V + ln|V|), found by
  GP + falsification, proved in Lean 4 (`proofs/EffortSharp.lean`, namespace `MDLab.Effort`, no sorry); 300k adversarial
  distributions, 0 violations; exact on 92 % of K1 tasks vs 19 % for the paper bound. (Discovered by the agent's GP
  pipeline, not by an LLM proposer; small, elementary combinatorics; no literature check beyond the paper.)
- Budget: all 8 select queries used (5 PASS, 3 FAIL). Known erratum: phase-1 `gate.py` promoted on PASS before fresh
  confirmation (fixed by the phase-2 ladder).
- Code: `src/` (`burst.py`, `crossfit.py`, `train.py`, `lm.py`, `prompts.py`, `evaluate.py`, `countmodel.py`, `stack.py`,
  `teacher.py`, `cmmemory.py`, `scorer_gp.py`, `symbolic.py`, `scaling.py`, `probes.py`, `sburst.py`), tests `tests/`,
  bursts `bursts/specs`, `bursts/results`, runs `runs/`, `CANDIDATE.json`, `FALLBACK.json`.

### 3.2 Phase 2 (from 03:20): new families, fixed ladder — `SESSION_REPORT.md` §2b
- 21,917 exact tasks; in-family BOOL3, SET12, MAT2F3, PERM5; held out TERN5 (near), PART16 (far). Protected:
  `families2.py`, `data2.py`, `ladder2.py` (incumbent / pending / promote / spec_sha), `gate2.py` (+ `gate2_config.json`),
  `confirm2.py`, `make_sealed2.py`, `test_protected2.py`, manifest `protected/MANIFEST2.sha256`, ledger `protected/ledger2/`.
- R2: K2 refit **0.082 vs P0 1.177** (726 tasks, 59 clusters), replicated 0.071 vs 1.172.
- T2: D1 (phase-1 LoRA + K2-teacher distillation, never saw phase-2 families) **0.976 vs 1.247** (799 tasks, 59 clusters),
  replicated 0.958 vs 1.207; pre-registered endpoint D1 vs untrained LLM **+0.148** (Pr 0.99, q10 +0.075).
- Family diversity: refuted by cross-fit. Budget: 2/8 select; R2 sets 0–1, T2 sets 0–1 used.

### 3.3 Phase 3 (04:25–12:40): serendipity as a pre-registered claim — `PHASE3_PLAN.md`, `SESSION_REPORT_PHASE3.md`
- Domain: one binary operation, variables x, y, z, w. Classes enumerated completely up to isomorphism
  (`protected/phase3/algebra3.py`, counts checked against OEIS in `protected/phase3/test_protected3.py`):
  training SG [1,5,24,188,1915] (n = 1–5), CSG [1,3,12,58,325], MON [1,2,7,35,228], BAND [1,3,10,46,251],
  QG [1,1,5,35,1411]; held out LOOP [1,1,1,2,6,109] (n = 1–6), QND quandles [1,1,3,7,22,73] (n = 1–6),
  AFF x*y = a·x + b·y mod n (n = 2–12, all n² pairs (a, b)).
- Law grammar G3 (`protected/phase3/laws3.py`): terms ≤ 3 operations, EQ `s = t` and IMP `s = t -> u = v`, ≤ 8 operations
  total; canonical form by first-occurrence renaming + fixed orientation; raw counts 2,039,168 EQ / 20,338,831,360 IMP;
  POOL3 (task laws, excluded from discoveries) = 987 laws.
- Discovery criteria (i) unrequested (not POOL3, provenance logged first), (ii) valid at all enumerated sizes
  (⊨_n; IMP non-vacuous, irreducible), (iii) nontrivial (magma countermodel, sizes 2–3 exhaustive then Z3 size 4),
  (iv) novel (countermodel satisfying KB_K = applicable corpus ∪ frozen facts `protected/phase3/facts3.json`, jointly),
  (v) useful (T9.3 net effort reduction on utility repair tasks via a one-step rule engine `protected/phase3/rules3.py`).
  Checkers: `protected/phase3/check3.py` (`Checker.valid / nontrivial / novel / kb / certify`).
- Tasks/splits (`protected/phase3/tasks3.py`): clusters = (class, premise P); cluster-hash buckets of 200:
  W-search [0,40), U-search [40,80), W-select [80,95), U-select [95,110), W1 [110,125), U1 [125,140), W2 [140,155),
  U2 [155,170), sealed [170,200). W-search = 968 work tasks (AFF 744 in 93 clusters, QND 160 in 20, LOOP 64 in 8);
  LOOP has only 36 non-sealed clusters in total (`PHASE3_PLAN.md` §10(a)).
- Systems (`src/discover3.py`, `src/train3.py`, `src/rl3.py`, `src/ledger3.py`; specs `specs3/`, configs `cfg3/`):
  LLM bursts on a 224-task subset, k = 16: all Y = 0; Y_iv (certified (i)–(iv)) 0 (C-base-0.6B, B1 routed bank,
  B1-dual) up to 30 (B1-uniform); S-1.7B 20; RL1 3; C-stat 29; C-brute 0; C-rand 1; S-obstr 0.
- Gate3: 2 queries, both FAIL (`protected/phase3/ledger3/select_queries.jsonl`); P1–P3 INCONCLUSIVE → reported failed.
- Power analysis (`tools/power3_usearch.py`, `tools/power3_identities.py`, `tools/structure3.py`): (v) unattainable —
  pointwise rules cannot express the structure-level implications in repair menus; structure-level rules matter on ≤ 6
  clusters each.
- 73 certified laws (LOOP 68, AFF 5); Lean Tier A: frozen portfolio 3/73, corrected portfolio (`tools/lean_ext3.py`)
  73/73; transport by the opposite operation 73/73 (`tools/transport3.py`); paraconsistent ledger
  (`src/ledger3.py`) accepts 33 laws with 0 invalid vs classical any-support 1,223 accepted with 685 invalid.

### 3.4 Phase 4 (12:45–17:25): lemma usefulness, 4B LoRA — `PHASE4_PLAN.md`, `SESSION_REPORT_PHASE4.md`
- Protected layer `protected/phase4/` frozen 13:14 in `protected/phase4/MANIFEST4.sha256` (all `*.py`, the
  pre-registered part of `PHASE4_PLAN.md`, and the target cache `cache/phase3/targets4-616e71d3346a.json`):
  - `targets4.py` — theorem pools. Salted hash (salt `md-lab-v4|`) splits law space: `half_of(key) == 0`
    target-eligible, `== 1` RESERVED (discoveries must be reserved, so no discovery is ever a target). Pools by second
    hash of 200 buckets: T-search [0,80), T-select [80,110), T1 [110,140), T2 [140,170), T-sealed [170,200) (never
    materialised). Laws drawn from 8 seeded streams per class (`random.Random(f"targets4|{cls}|{w}")`), kind EQ/IMP 1:1,
    EQ 4–6 ops, IMP 3–6 ops; kept iff valid, non-vacuous, irreducible, nontrivial, not POOL3. Draw budget LOOP 1.2M,
    AFF 6M per worker (raised once pre-freeze, logged). Built counts: **LOOP 600 / 298 / 273 / 276**,
    **AFF 79 / 35 / 25 / 35** (T-search/T-select/T1/T2); build 539 s. Access: `load_targets(cls, "T-search")` free;
    `_gated4(cls, pool, _TOKEN4)` for gate/confirm only.
  - `engine4.py` — the derivation engine E(R, t): Skolemise t, ground terms = subterms of t, assert IMP antecedent;
    ≤ ROUNDS = 3 rounds of E-matching (EQ rules both orientations; IMP rules anchored on a non-variable antecedent side,
    other side congruent; antecedent `x = y` over congruent pairs) + naive congruence closure (`EGraph`), unbound
    variables over ground terms sorted smallest-first in diagonal order (`_diag`), FREE_CAP = 64 completions per match,
    INST_CAP = 4000 instances per rule per round, MAX_TERMS = 300. Sound (every added equation is an instance of a rule
    valid in K under t's hypothesis); tested semantically on random magmas and per class.
  - `utility4.py` — (v4): explained(λ) = #{t ∈ T_K : E(KB_K ∪ {λ}, t) ∧ ¬E(KB_K, t)}; exact one-sided Clopper–Pearson
    lower bound `cp_lower` (matches scipy beta.ppf to 1e-6) at α/m, α = 0.05, m = number of the system's certified
    (i)–(iv) records in the evaluation; useful iff LCB ≥ P_MIN = 0.02 and T9.3 break-even horizon D/LCB ≤ 10,000 with
    D = (k·|W_K|)/(system's (i)–(iv) records in K) + 2.
  - `pipeline4.py` (`certify4` keeps reserved keys then phase-3 `certify_all`; `evaluate_v4`; `discoveries4`),
    `run4.py` (`run_system4`, `yield_bootstrap4` paired cluster bootstrap, K_SLOTS4 = 64), `gate4.py` (budget 8;
    PASS iff mean ΔY ≥ 1 and Pr[ΔY > 0] ≥ 0.90 on W-select/T-select; prints only PASS/FAIL), `confirm4.py` (fresh pair
    s = phase-3 W<s> + T<s>, single use via `protected/phase4/ledger4/fresh_uses.jsonl` (created on first use; does
    not exist yet because no fresh pair has been run), promotes on CONFIRMED, `--replicate`),
    `decide4.py` (D4, Y4), `make_sealed4.py` (human only), `test_protected4.py` (16 tests incl. manifest).
  - Ledger `protected/phase4/ledger4/` (`incumbent_D4.json` = C-base-4B: untrained Qwen3-4B, p3v1, fp16acc;
    `select_queries.jsonl`).
- KB sizes (`Checker.kb`): **LOOP 6** (left/right cancellation and duplicates — no identity constant), **AFF 3**
  (mediality `(x*y)*(z*w) = (x*z)*(y*w)` + 2 facts), QND 11 (includes quandle axioms ⇒ nothing novel in QND).
- Pilot (`tools/pilot4.py` → `runs4/analysis/pilot4.json`): on T-search, E(KB) alone derives 89/600 LOOP and 25/79 AFF
  targets; 10 of 68 phase-3 LOOP laws useful (best `x = x*y -> (x*y)*z = x*(y*z)` 121/600, LCB 0.152); AFF 0/5 (best
  9/79, LCB 0.031, but D = 9,525 ⇒ horizon 3.1e5).
- Free-split bursts (W-search, T-search, k = 64; `tools/burst4.py`; records in `state.json["phase4"]["bursts"]`;
  table by `tools/table4.py`; outputs `runs4/<system>/burst-HHMM/`):

| # | system | work tasks | proposals | parse | Y_iv (LOOP) | Y | best discovery (explained/600, finder clusters) |
|---|---|---|---|---|---|---|---|
| 1 | C-stat4 | 304 | 19456 | 1.0 | 45 | 6 | x = y*x -> x*(x*y) = x*x (31, 2) |
| 2 | C-rand4 | 304 | 19456 | 1.0 | 3 | 0 | — |
| 3 | C-brute4 | 304 | 19456 | 1.0 | 20 | 8 | x = y*x -> (y*y)*z = z (110, 1) |
| 4 | C-base-4B-L | 80 | 4096 | 0.428 | 1 | 0 | — |
| 5 | S-4B-r32-L | 80 | 4096 | 0.831 | 19 | 4 | x = y*x -> x = y*(x*y) (31, 4) |
| 6 | B-4B-uni-L | 80 | 4096 | 0.931 | 29 | 4 | x = y*x -> x = y*(x*y) (31, 8) |
| 7 | S-4B-r32-L-p4ol | 80 | 4096 | 0.974 | 16 | 0 | — |
| 8 | S-4B-r32-L-o2 | 80 | 4096 | 0.92 | 19 | 4 | x = y*x -> x = y*(x*y) (31, 6) |
| 9 | B-4B-uni-L-o2 | 80 | 4096 | 0.999 | 34 | 3 | x = y*x -> x = y*(x*y) (31, 8) |
| 10 | M-4B-sb-L | 80 | 4096 | 0.885 | 26 | 2 | x = y*x -> x = y*(x*y) (31, 8) |

  ("-L" = LLM proposes only on LOOP tasks via the `byclass` system type; 80 work tasks = 64 LOOP + 8 QND + 8 AFF.)
- Gate4: query 1 S-4B-r32-L-o2 FAIL (16:22–16:47); query 2 B-4B-uni-L FAIL (16:49–17:14); budget 6/8 left.
- `python -m protected.phase4.decide4`: **D4 INCONCLUSIVE, Y4 INCONCLUSIVE** (fresh pair 1 not run).
- Vetting (descriptive; `tools/vet4.py`, `tools/usefulness4.py`, `runs4/vetting/pre_*.json`,
  `runs4/analysis/usefulness4.json`, `runs3/analysis/lean_ext_p4_lora_free.json`): all six useful LoRA laws valid in all
  9,474 normalised loops of order ≤ 6 (independent enumerator, A000315 counts 1, 1, 1, 4, 56, 9408) and Lean-proved for
  all loops; all 69 certified LoRA laws lift. Label: rediscovered (elementary).

---

## 4. What works today (capabilities you can rely on)

1. **Exact, leak-proof benchmarks.** Complete enumerations of finite structures (8 magma classes, 11 phase-1/2 families),
   certified labels by exhaustive model checking, cluster-hashed splits, token-guarded gated pools, single-use fresh
   pairs, human-only sealed exporters, hash manifests with tests (`protected/test_protected*.py`, `protected/phase3/
   test_protected3.py`, `protected/phase4/test_protected4.py`), src/tools hygiene tests (forbidden strings `_gated3`,
   `_TOKEN3`, `_all_tasks`, `make_sealed3`, `include_sealed`, `sealed3.json`, `_gated4`, `_TOKEN4`, `_all_targets`,
   `make_sealed4`, `targets4-`, `_sealed(` may not appear in `src/` or `tools/`, except `targets4-` in `tools/freeze4.py`).
2. **Learning from certificates works** (phases 1–2): large, confirmed, replicated effort reductions; transfer via
   distillation; paraconsistent fine-tuning; exact retention; Lean-verified sharpened bound.
3. **Discovery pipeline with provenance** (phases 3–4): proposals logged before any check (`pipeline3.harvest`
   → `provenance_<id>.jsonl`), parse-and-repair, canonicalisation, (ii)–(iv) certification with stored certificates
   (counterexamples, countermodels), cross-domain certification across held-out classes, (v4) evaluation, discoveries
   with finder tasks and clusters.
4. **A sound, fast lemma-usefulness yardstick** (`protected/phase4/engine4.py`, `utility4.py`): baseline over 600 targets
   in ~0.5 s (12 processes), 0.2–12.5 s per lemma; exact CP bounds; Bonferroni and cost accounting built in.
5. **Vetting toolchain**: independent re-check over all normalised loops (`tools/vet4.py`), Lean 4 Tier A with corrected
   LOOP/QG/AFF portfolios (`tools/lean_ext3.py`; LOOP proofs derive cancellation `lc`, `rc` and local-identity lemmas
   `lx`, `lx'`, `rx`, `rx'` from unique solvability), frozen phase-3 harness `protected/phase3/lean3.py`.
6. **Free-split decision support**: gate rehearsal (`tools/rehearse4.py`), fresh-pool power of (v4) (`tools/power4.py`),
   full gate simulator with the exact gate rule (`tools/gatesim4.py` → `runs4/analysis/gatesim_*.json`).
7. **Training and inference at 4B scale on the laptop**:
   - LoRA SFT, Qwen3-4B, r = 32, 400 steps, batch 16 via micro-batches of 4 with the LM head on target positions only
     (`src/train3.py`, `micro_batch`): 952 s, loss 0.89 → 0.28, peak 9.0 GB. Bank B-4B: 5 adapters r = 16 (387, 300, 249,
     181, 288 s) + nearest-centroid router (held-out acc 0.996).
   - Generation (`src/discover3._generate_fast`): prefill once per prompt, KV cache shared by its n samples
     (`DynamicCache.batch_repeat_interleave`), HF-identical warpers (Temperature then Top-p; no top-k — measured), float32
     logits, stop at newline/EOS; token-budget chunking (default 40k KV positions); frees memory between calls.
     Verified equivalent to HF generate (same seeds: chi-square p ≥ 0.996 on 4 prompts × 256 samples).
     Throughput: ~53 seq/s (LoRA, short LOOP prompts, 128 seqs/call) vs 15–19 seq/s for HF generate; base model on LOOP
     ~19–24 seq/s (outputs run the full 40 tokens); long AFF prompts (12×12 tables) ~8–9 seq/s.
   - GPU at full power: 175 W, ~2.1 GHz, bf16 GEMM 84.5 TFLOP/s; fp16 with fp16 accumulation 131.8 TFLOP/s
     (`runs3/analysis/accumulate_modes_qwen06b.json`; GeForce halves FP32-accumulate tensor throughput).
8. **CPU-side throughput**: certification + (v4) of 19,456 statistical proposals in 49 s (`C-stat4` burst); target pool
   build 539 s (8 processes per class); Lean: 69 laws in one file 133 s; a single-law Lean check 47–600 s (CPU-contended).

---

## 5. Current performance metrics (phase 4, all free split unless stated)

| metric | value | source |
|---|---|---|
| untrained Qwen3-4B parse rate on LOOP prompts | 0.428 | burst 4 |
| LoRA parse rate | 0.83–1.00 | bursts 5–10 |
| certified (i)–(iv) LOOP laws per 4,096 LoRA proposals | 16–34 (0.4–0.8 %) | bursts 5–10 |
| useful reserved discoveries per 4,096 LoRA proposals | 0–4 (best 4) | bursts 5–10 |
| best LoRA lemma usefulness | 31/600 newly explained (5.2 %), LCB 0.0287–0.0298, horizon 4,271–7,297 | `runs4/analysis/usefulness4.json` |
| strongest lemma found by anyone (brute force) | `x = y*x -> (y*y)*z = z`, 110/600 | burst 3 |
| power: P(LoRA lemma useful on a fresh 273-target pool, m = 8) | 0.32–0.72 | `runs4/analysis/power4_ebbf9aa9.json` |
| power: same for the 3-variable control lemmas | 0.99–1.00 | same |
| simulated gate pass (S-4B-r32-L-o2) for 2/3/4 LOOP clusters in W-select | 0.00 / 0.54 / 0.68 | `runs4/analysis/gatesim_S-4B-r32-L-o2_burst-1547.json` |
| simulated gate pass (B-4B-uni-L) | 0.003 / 0.59 / 0.52 | `runs4/analysis/gatesim_B-4B-uni-L_burst-1405.json` |
| real gate | 0 PASS / 2 queries | `protected/phase4/ledger4/select_queries.jsonl` |
| wall time of one gate query | ~25 min (incumbent on all W-select tasks dominates) | `runs4/chain4d.log` |
| three-variable implications among 4,096 S-4B-r32-L proposals | 1,439, of which 1 certified (rest: KB cancellation or invalid) | NOTEBOOK 15:40 |

---

## 6. The frontier: every barrier between us and a legitimate serendipitous discovery

"Legitimate" here means all of: (a) produced by the learned proposer, unrequested; (b) exactly valid (Tier A ideally);
(c) novel to mathematics after a literature/Mathlib check, not merely to the system's knowledge base; (d) useful by a
yardstick a mathematician would accept; (e) confirmed on fresh data under the pre-registered ladder and replicated;
(f) better than matched controls. Today we meet (a), (b), the system-relative part of (c), and a system-relative (d)
on free data only. Each barrier below is stated with its evidence and its mechanism.

### B1. Novelty ceiling of the domain (the decisive barrier)
- G3 laws are tiny (≤ 3 operations per term) over classes axiomatised by 1–3 short axioms. For LOOP, every valid law
  is a consequence of quasigroup unique solvability + a two-sided identity; the small ones are elementary.
- (v4) usefulness is measured relative to KB_LOOP = cancellation laws only (no identity constant). The laws that help
  the engine most are exactly those that smuggle the missing identity back in (antecedent `x = y*x` or `x = x*y` forces
  y = e). Usefulness therefore *selects for* the elementary fact the KB omits: a useful LOOP law under (v4) is almost
  guaranteed to be a rediscovery. Evidence: all 6 useful LoRA laws and all 69 certified LoRA laws are Lean-provable for
  all loops with the cancellation + local-identity tactic portfolio (`runs3/analysis/lean_ext_p4_lora_free.json`).
- No LoRA law is a small-order phenomenon (valid for loops of order ≤ 6 but not in general); such laws would be the only
  plausible source of "new" statements in this class, and they would still be finite, checkable facts of modest value.
- AFF: valid laws are linear identities of affine magmas over ℤ/n. Agent's reasoning, NOT machine-checked: each
  variable's coefficient is a polynomial in a, b with small nonnegative integer coefficients and degree ≤ 6; validity
  for all a, b mod 7 and mod 11 then forces identical polynomials, i.e. essentially the medial-type identities, a
  classical theory. Separately (measured): AFF usefulness is killed by the cost D, because W pools are AFF-heavy
  (744 of 968 W-search tasks).
- QND: the frozen facts valid in QND include the quandle axioms, so no QND law can be certified novel (phase-3
  refinement (b)); QND has no target pool in phase 4.
- Consequence: even a perfectly confirmed D4 SUPPORT would have certified an elementary rediscovery.

### B2. Proposer capability ceiling
- The 4B LoRA's useful outputs are two-variable laws with an identity-forcing antecedent (explaining ~5 %); it never
  produced the strong three-variable "global rewriting" lemmas (e.g. `x = y*x -> (y*y)*z = z`, 110/600;
  `x = x*y -> z = z*(y*y)`, 94/600) that brute-force enumeration finds (burst 3). Of 1,439 three-variable implications
  from S-4B-r32-L, 1 was certified; the rest were KB cancellation laws or invalid (e.g. `x = y*(y*z) -> x = y*z`).
- In this size regime enumeration is feasible, so an LLM cannot add search power over C-brute; an LLM's value would
  only show where enumeration is infeasible (bigger laws, more variables, richer signatures), but there its validity
  rate collapses.
- The training signal cannot teach the useful family: SFT data are certified artifacts of TRAINING classes only
  (SG, CSG, MON, BAND, QG; 3,964 examples: 3,849 observe — of which 387 teacher-generated — and 115 imply;
  `runs3/S-4B-r32/train_info.json`), and none of these classes has an
  identity-forcing analogue (a local right identity in a quasigroup or monoid does not globalise). Transfer must come
  from pretraining knowledge of loops.
- Untrained Qwen3-4B is weak at the task (parse 0.428, Y_iv 1). Prompt engineering failed: the generic "lemma" kind
  (`prompt_version` p4v1) returned KB cancellation and semigroup laws (Y 0); adapter mixtures and distinct oversampling
  did not change the law family; Qwen3 thinking mode never answered within 1,200 tokens (it hand-checks table cells),
  ~55 s per 6 samples — not viable at k = 64.
- Phase-3 evidence agrees: routing hurt (B1 routed bank Y_iv 0 vs uniform mixture 30); RL from verifier rewards gave
  Y_iv 3; the 1.7B model 20.

### B3. Evaluation-design barriers (power destroyed by class imbalance)
- Usefulness is attainable only in LOOP; LOOP has 36 non-sealed clusters overall, ~3.2 expected in each 7.5 % pool
  (W-select, W1, W2). The gate/confirm rule bootstraps over ALL clusters of the pool (~45, mostly AFF) and requires
  Pr[ΔY > 0] ≥ 0.90: with discoveries in c LOOP clusters, Pr ≤ 1 − (1 − c/N)^N ≈ 1 − e^−c, i.e. 0.87 for c = 2 — so a
  pool with ≤ 2 LOOP clusters can never PASS. After two FAILs the posterior that W-select has ≤ 2 LOOP clusters is
  ~0.7–0.8 (NOTEBOOK 17:19). This was computed before the first gate query (SESSION_REPORT_PHASE4 §2) but not designed
  away; it is now frozen.
- Mean ΔY ≥ 1 needs ≥ 2 robust discoveries (each discovery contributes at most its presence probability).
- Bonferroni over m = all certified records of the system (all classes) and the cost D = k·|W_K|/n_K + 2 pull in
  opposite directions: fewer records ⇒ looser α/m but larger D (horizon fails: e.g. n_LOOP 16 ⇒ D 258 ⇒ horizon 10,157 >
  10,000 for a 27/600 law); more records ⇒ tighter α/m.
- Fresh target pools are small (LOOP T1 273, T2 276; AFF T1 25), so ~5 %-explaining lemmas clear LCB 0.02 only with
  probability 0.3–0.7 per pool.
- The gate leaks only PASS/FAIL, by design: one cannot distinguish "pool has too few LOOP clusters" from "system too
  weak"; each FAIL costs one of 8 queries; fresh pairs are single use. Post-hoc redesign of the same ladder would be
  bar-moving and is forbidden; a NEW pre-registered phase on still-fresh data is legitimate if documented as such.
- Controls are strong (C-stat4 Y 6, C-brute4 Y 8 on the free split), so the secondary claim "LoRA beats all controls"
  (Y4) is very unlikely in this domain even with a passing gate.

### B4. The usefulness yardstick itself
- (v4) measures usefulness for a deliberately weak, bounded prover (3 rounds, 300 terms, FREE_CAP 64, INST_CAP 4000) with
  a deliberately weak KB, on *random* valid laws of the class. That rewards lemmas that compensate the KB's omissions,
  not lemmas a mathematician would value. A strong ATP (Prover9/Mace4, E, Vampire, Twee, Lean `grind`) would prove most
  targets from the axioms directly, so measured usefulness would shrink; none of these provers is installed (installs
  need the user's explicit OK and are forbidden once a loop starts).
- Theorem pools are random laws, not a curated corpus of interesting theorems (no literature-derived targets).
- Redundancy is not modelled: `x = y*x -> x = y*(x*y)` and `x = y*x -> (y*y)*x = x` explain largely the same targets;
  (v4) is per-law, not marginal over a growing lemma library.

### B5. Verification and novelty-checking limits
- Validity in phases 3–4 is ⊨_n (all enumerated sizes), not entailment; Tier A Lean lifts are automated by tactic
  portfolios that work for elementary laws (`simp_all`/`grind`/`aesop` with derived cancellation). A non-elementary law
  would likely need real proof search (LLM-guided Lean tactics), which the pipeline lacks.
- (iii)/(iv) countermodel searches are bounded (exhaustive sizes 2–3, Z3 size 4): novelty certification is conservative
  (fails safe) but cannot see deep non-implications.
- A web search (17:00) found no Mathlib loop/quasigroup library (only user-defined classes in a Lean Zulip thread);
  not verified against the Mathlib source. Either way "not in Mathlib" says little; literature checks are manual web
  searches; "new to mathematics" ultimately needs expert review.

### B6. Compute and platform barriers (Windows laptop)
- Power cap episodes: GPU stuck at P5, 33 W enforced limit (phase 3 all morning; again ~13:05 — cause: PC set to sleep
  after 15 min idle; fixed by the user). Always run `python -m tools.gpu_preflight` first (exit 1 = capped).
- Thermal throttling under sustained load: 87–88 °C, "SW thermal slowdown" active, SM clocks 0.5–2.0 GHz; long chains
  slow down 2–4×.
- WDDM silent spill: when PyTorch reserves more than the 24 GB VRAM, Windows pages GPU memory into shared system memory
  instead of raising OOM — 10–100× slowdowns (4B SFT with full-vocabulary logits: 6.8 GB shared; growing KV caches across
  calls: 10.9 GB shared; 192 seqs/call: 1.4 seq/s). Detect with the `\GPU Process Memory(*)\Shared Usage` counter.
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments` is not available on Windows.
- Long-context decoding is slow (AFF prompts ~700 tokens: 8–9 seq/s); HF DynamicCache grows by concatenation every
  step (fragmentation). No vLLM/flash-attention/static-cache server is installed (installs need permission).
- Qwen3-8B: ~16 GB download (needs explicit OK); fp16 weights 16 GB leave ~8 GB for KV/activations; LoRA SFT would need
  micro-batches of 1–2 with checkpointing; inference throughput roughly half of 4B.
- One GPU: training and inference contend (CUDA time-slicing made a 4B burst take 617 s instead of ~80 s).

### B7. Process and integrity hazards (things that would make a "breakthrough" illegitimate)
- Steering the LLM with hints derived from free-split analyses (e.g. "use a third variable in the conclusion", in-context
  examples of certified laws) makes the discovery partly the agent's, not the LoRA's; the agent avoided this (prompt
  `p4v1` is generic). Training on held-out-class outputs is forbidden ("training classes only").
- Changing the ladder after FAILs (stratified bootstrap, pooling W and U pools, LOOP-only clusters) = moving bars; only a
  new, frozen pre-registration on untouched data is acceptable, reported as a separate phase.
- Reading gated pool composition (hash-counting clusters, `runs3/analysis/task_counts.txt`) would contaminate gate decisions.

---

## 7. Routes forward (ranked by expected value for a *legitimate* discovery)

R1. **Raise the novelty floor before anything else (fixes B1/B4).** In a new pre-registered phase, put the textbook
    facts the proposer keeps rediscovering into the knowledge base (for LOOP: an identity constant or the local-identity
    lemmas `x = x*y -> y*z = z`, `x = y*x -> z*y = z`, ... and all phase-3/4 certified laws), so (iv) novelty and (v4)
    usefulness can only be earned beyond them. Measure usefulness *marginally* over a growing lemma library and against
    a strong prover baseline (requires installing an ATP such as Prover9/Mace4, E or Vampire — ask the user first).
R2. **Move to a domain with non-elementary equational content (fixes B1).** Candidates: varieties with rich, partly
    open equational theories — Moufang/Bol/IP/automorphic loops, medial and distributive quasigroups, racks/quandles with
    stronger KBs, small-order phenomena with Tier A + counterexamples at larger orders (laws true in all loops of order
    ≤ n but false at n + 1 are genuine, checkable statements); implication problems between magma laws in the style of
    the Equational Theories Project (see its published implication graph; any "new" implication must be checked against
    it); larger grammars (≥ 4 variables, terms ≥ 4 ops) where enumeration is infeasible and an LLM can add value.
R3. **A design whose power survives class imbalance (fixes B3).** New pre-registration with LOOP-rich (or
    class-stratified) fresh pools of ≥ 8–10 clusters per decision class, targets ≥ 600 per fresh pool, decision
    statistics stratified by class, Bonferroni over discoveries in the decision class only, and a cost D defined on the
    slots actually spent. Still-fresh data: phase-4 W1/W2 + T1/T2, phase-3 U1/U2; new task clusters can be generated
    by the frozen generators with a new salt (new freeze + manifest). Simulate the design first with `tools/gatesim4.py`.
R4. **A stronger proposer (fixes B2).** (a) Qwen3-8B (download only with explicit OK; ~16 GB; LoRA with micro-batch 1–2);
    (b) SFT/RL on training classes with a *lemma-usefulness reward* computed by the same engine on training-class
    target pools (generalises "propose lemmas that unlock many theorems" without touching held-out data);
    (c) LLM-proposes-templates + enumerator-instantiates hybrids (the LLM picks antecedent/consequent schemas, the
    enumerator fills variables; provenance must credit both); (d) grammar-constrained decoding (only well-formed G3 laws,
    ~0 parse loss); (e) diversity objectives (distinct-law oversampling is already in `src/discover3.py`, `oversample`).
R5. **Throughput and stability (fixes B6).** Static (preallocated) KV cache per call, shared-prefix batching across
    prompts, merged-weight banks instead of unmerged "cat" mixtures, thermal management (airflow; avoid 100 % duty for
    hours), separate training/inference windows; vLLM-class servers would need install permission.
R6. **Vetting automation (fixes B5).** LLM-guided Lean proof search for non-elementary candidates; automatic
    literature screening (arXiv/MathSciNet queries) as a candidate-side filter; expert review for any "new to
    mathematics" claim.

---

## 8. File index (what each file is for)

### Workspace root (`../`)
- `mathematical_discovery_final.pdf`, `latex/` — the reconstructed paper (never modify).
- `theorem_verification.json`, `mathematical_audit.md`, `audit/` (`independent_audit_claims.md`, `checks/`),
  `proofs/` (`README.md`, `lean/`, `python/`, `logs/`, `tools/`), `execution_report.md`,
  `lora_discovery_specification.md`, `work/` (`blueprint.md` = theorem blueprint; audit and review logs).
- `paper_v2/` — paper v2 (`mathematical_discovery_v2.pdf`, `PAPER_V2_PLAN.md`, `latex/`).

### `lab/` top level
- `frontier.md` (this file), `README.md` (layout, split discipline, commands), `PAPER_DIGEST.md` (track ↔ paper anchors),
  `PHASE3_PLAN.md`, `PHASE4_PLAN.md` (pre-registrations + Progress), `SESSION_REPORT.md` (phases 1–2),
  `SESSION_REPORT_PHASE3.md`, `SESSION_REPORT_PHASE4.md`, `NOTEBOOK.md` (clock-timed log, errata),
  `state.json` (parameters, incumbents, budgets, burst records: keys `phase3`, `phase4`), `CANDIDATE.json`,
  `FALLBACK.json` (phase-1 candidates), `.gitignore` (caches, adapters, `*.safetensors`, `*.pt`, `*.bin` ignored).

### Protected layers (frozen; never edit — tests compare hashes)
- Phase 1: `protected/families.py`, `repair_tasks.py`, `fde.py`, `data.py`, `metric.py`, `gate.py`, `gate_config.json`,
  `confirm.py`, `make_sealed.py`, `test_protected.py`, `MANIFEST.sha256`, `ledger/`.
- Phase 2: `protected/families2.py`, `data2.py`, `ladder2.py`, `gate2.py`, `gate2_config.json`, `confirm2.py`,
  `make_sealed2.py`, `test_protected2.py`, `MANIFEST2.sha256`, `ledger2/`.
- Phase 3: `protected/phase3/` — `algebra3.py` (enumerations, `LAB`, `CACHE = lab/cache/phase3`, `DESCRIPTION`,
  `SIZES`, `HOLD3`, `TRAIN3`), `laws3.py` (G3, `parse_canonical`, `show`, `canonical`, `evaluate`, `violation`,
  `random_law`, `nvars`), `check3.py` (`Checker`, `MEMBERSHIP`, `z3_countermodel`), `facts3.json`, `tasks3.py` (pools,
  `pool_keys` = POOL3, `load_held3` free pools, `_gated3`/`_TOKEN3`, `public_view`, `PUBLIC`), `pipeline3.py`
  (`harvest`, `certify_all`, `evaluate_utility`, `yield_bootstrap`), `rules3.py` (one-step rule engine),
  `run3.py` (`checker()` cache, `run_system`), `gate3.py`, `confirm3.py`, `decide3.py`, `lift3.py`, `lean3.py`
  (Lean harness, `statement`, `lift`, `LAKE`, `PROJECT`, `STD_AXIOMS`), `make_sealed3.py`, `test_protected3.py`,
  `MANIFEST3.sha256`, `ledger3/` (`incumbent_D3.json`, `select_queries.jsonl`).
- Phase 4: `protected/phase4/` — `targets4.py`, `engine4.py`, `utility4.py`, `pipeline4.py`, `run4.py`, `gate4.py`,
  `confirm4.py`, `decide4.py`, `make_sealed4.py`, `test_protected4.py`, `MANIFEST4.sha256`, `ledger4/`
  (`incumbent_D4.json`, `select_queries.jsonl`); target cache `cache/phase3/targets4-616e71d3346a.json` (git-ignored,
  hashed in MANIFEST4; contains gated pools — never read it directly).

### Candidate-side code (`src/`)
- Phases 1–2: `burst.py`, `crossfit.py`, `train.py`, `lm.py`, `prompts.py`, `evaluate.py`, `countmodel.py`, `stack.py`,
  `teacher.py`, `cmmemory.py`, `scorer_gp.py`, `symbolic.py`, `scaling.py`, `probes.py`, `sburst.py`.
- Phases 3–4: `discover3.py` (all proposers: `none`, `random`, `brute`, `stat`, `obstr`, `llm`, `dual`, `mix`, `byclass`;
  prompts `p3v1` and `p4v1` (`lemma` kind); `repair_text`; `_load_llm` with `precision: fp16acc`; `_generate_fast`;
  `oversample`; `max_seqs_per_call`, `token_budget`, `fastgen`), `train3.py` (SFT data builder from training classes;
  single LoRA / bank + router; `micro_batch`), `rl3.py` (REINFORCE with verifier rewards; head on generated positions),
  `ledger3.py` (paraconsistent evidence ledger).

### Tools (`tools/`)
- Phase 1–2 helpers: `freeze.py`, `freeze2.py`, `mkspecs.py`, `mkspecs_c1controls.py`, `baselines2.py`,
  `fresh_pairwise.py`, `runchain.py`.
- Phase 3: `burst3.py`, `run_search3.py`, `compare3.py`, `final3.py`, `report3.py`, `power3_usearch.py`,
  `power3_usearch_shared.py`, `power3_identities.py`, `structure3.py`, `transport3.py`, `surprise3.py`,
  `lean_search3.py`, `lean_ext3.py` (corrected Lean portfolio), `freeze3.py`, chains `chain3*.ps1`, `after3.ps1`,
  `finalize3.ps1`.
- Phase 4: `freeze4.py`, `pilot4.py`, `burst4.py` (`--clusters`, `--shadow`), `rehearse4.py`, `power4.py`,
  `gatesim4.py`, `table4.py`, `usefulness4.py`, `vet4.py`, chains `chain4a.ps1` (4B training), `chain4b.ps1`,
  `chain4c.ps1` (bursts; `-Specs "a,b,c"`), `chain4d.ps1` (one gate query), `chain4e.ps1` (confirm/replicate + decide4;
  never run yet).
- Hardware: `gpu_preflight.py` (15-s matmul load; exit 1 = capped; writes `runs3/analysis/gpu_preflight_*.json`).

### Specs and configs
- `cfg3/` training configs: `B1-0.6B.json`, `C-act-0.6B.json`, `C-tot-0.6B.json`, `C-shuf-0.6B.json`, `RL1-0.6B.json`,
  `S-0.6B-r16-t.json`, `S-1.7B-r16.json`, `S-4B-r32.json`, `B-4B.json` (phase 4; `micro_batch: 4`).
- `specs3/` phase-3 system specs (`C-base-0.6B`, `C-stat`, `C-rand`, `C-brute`, `S-obstr`, `B1-*`).
- `specs4/` phase-4 specs: controls `C-stat4`, `C-rand4`, `C-brute4`, `C-base-4B` (= incumbent), `C-base-4B-L`;
  LoRA systems `S-4B-r32-L`, `S-4B-r32-L-o2`, `S-4B-r32-L-p4ol`, `S-4B-r32-L-p4l`, `B-4B-uni-L`, `B-4B-uni-L-o2`,
  `B-4B-uni-L-p4ol`, `M-4B-sb-L`.

### Runs and analyses
- `runs3/<system>/{search-*,burst-*}/` (phase 3: `provenance_*.jsonl`, `certified_*.json`, `summary_*.json`);
  adapters `runs3/S-4B-r32/adapter/`, `runs3/B-4B/bank/<class>/` + `runs3/B-4B/router.json` (weights git-ignored);
  `runs3/analysis/` (`compare_final.json`, `lean_ext_all_search.json`, `lean_ext_p4_lora_free.json`,
  `power_*_usearch.json`, `structure_level_usearch.json`, `transport_op.json`, `surprise.json`, `ledger_*.json`,
  `accumulate_modes_qwen06b.json`, `gpu_state.json`, `gpu_preflight_*.json`); chain logs `runs3/chain*.log`
  (`runs3/chain.log` is UTF-16).
- `runs4/<system>/burst-HHMM/` (phase 4 bursts), `runs4/analysis/` (`pilot4.json`, `power4_ebbf9aa9.json`,
  `gatesim_*.json`, `usefulness4.json`), `runs4/vetting/` (`pre_xyxy.json`, `pre_yyx.json`, `test_cstat.json`, Lean files),
  chain logs `runs4/chain4b.log`, `runs4/chain4c.log`, `runs4/chain4d.log`.
- Lean artifacts: `proofs/EffortSharp.lean` (Lemma S1/S2), `runs3/analysis/lean_ext_*/Ext3.lean` (+ `.log`).

---

## 9. Commands

```
# environment
$py = "C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe"
& $py -m tools.gpu_preflight --seconds 15                     # exit 1 = GPU capped: stop, ask the user
# tests
& $py -m pytest -q protected/phase4/test_protected4.py        # 16 tests incl. MANIFEST4
& $py -m pytest -q protected/phase3/test_protected3.py -k "hygiene or manifest or guards"
# phase-4 free split
& $py -m tools.burst4 specs4\S-4B-r32-L-o2.json --direction "<family>" --hypothesis "<one line>" --clusters "LOOP=0,QND=1,AFF=1" --shadow
& $py -m tools.gatesim4 runs4\<system>\<burst> --sims 300
& $py -m tools.power4 --n 273 --m 8 "<law>" ["<law>" ...]
& $py -m tools.table4 ; & $py -m tools.usefulness4
# vetting
& $py -m tools.vet4 "<law>" --name <tag>                       # independent re-check (loops <= 6) + Lean, all loops
& $py -m tools.lean_ext3 <name> runs4\<system>\<burst> [...]   # batch Lean Tier A of certified laws
# ladder (each costs budget; fresh pairs are single use)
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain4d.ps1 -Candidate specs4\<spec>.json -Reason "<one line>"
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain4e.ps1 -Set 1 -Candidate specs4\<spec>.json -Purpose "<one line>"
& $py -m protected.phase4.decide4
# 4B training
powershell -NoProfile -ExecutionPolicy Bypass -File tools\chain4a.ps1
```

---

## 10. Gotchas that cost time

- PowerShell 5.1: no `&&`; native stderr lines become `NativeCommandError` records (harmless); double quotes inside
  arguments to native executables are stripped (write Python to a file instead of `python -c "..."` with quotes);
  `Get-Content` reads UTF-8 without BOM as ANSI — never round-trip UTF-8 files through `Get-Content | Set-Content`
  (it mangled `MEMORY.md` em-dashes once); use the editor tools or Python for edits; `-File` scripts receive arrays as
  one comma-joined string (split inside the script).
- Python stdout is block-buffered when piped (`Out-File`): use `python -u` for live logs.
- `targets4.py` content is part of the target-cache hash (`_code_hash`): editing it (even a comment) silently triggers a
  9-minute rebuild and breaks MANIFEST4 — it is frozen anyway.
- HF `generate(top_k=None)` does NOT fall back to the model's `top_k=20`; measured warpers are Temperature then Top-p.
- The bank "cat" mixture (`add_weighted_adapter(..., combination_type="cat")`) stays unmerged (rank 80) and is slower
  and more memory-hungry than the single merged adapter; use ≤ 64 sequences per call for banks.
- Tectonic offline build: fonts cmmi8/cmr8/cmsy8 `.pfb` not cached ⇒ math must be ≥ `\small`; lmmono9 missing ⇒
  `\texttt` only at normal size or `\footnotesize`; no booktabs/array packages (defined `\toprule` etc. as `\hline`).
- `runs3/chain.log` is UTF-16; other logs are UTF-8.

---

## 11. Open decisions for the human (as of 17:45)
1. New pre-registered phase with a LOOP-rich / stratified design and a raised novelty floor (R1 + R3) — recommended
   if the goal stays inside this domain; expected outcome with the current proposer: confirmation of an elementary law
   at best, unless R1 is adopted.
2. Download Qwen3-8B (Hugging Face `Qwen/Qwen3-8B`, ~16 GB safetensors) — needs explicit OK; addresses B2 only.
3. Install a strong ATP (e.g. Prover9/Mace4, E, Vampire) for a credible usefulness baseline — needs explicit OK.
4. Change domain (R2) for a realistic shot at novelty to mathematics.
5. Remaining phase-4 gate budget: 6 of 8 (expected pass rate per near-duplicate LoRA candidate ≤ ~0.1).
