# Session report — phase 5 (open ETP magma laws; serendipity against a dated public record)

Status: CLOSED 08:05 (ledger opened at 06:47 for rounds 1–3 and at 08:04 for round 4; no hit either time). Every
number below is copied from the file named.

**Bottom line.** The report's route 1 was implemented locally and run all night. No serendipitous discovery was made:
none of the 114 certified structures produced tonight settles any of the 84 open order-5 laws (or the E677/E255 and
E854/E10 entries), and the pre-registered go/stop test K1 triggered — on Trace-Tree's 32 published classifications
the LoRA proposer settles exactly what plain completion settles and nothing more. No claim of new mathematics is made.

## 1. What was asked and what was implemented
User (2026-11-09 01:40, then away): implement the deep-research report (`Routes to legitimate serendipitous
discovery.md`, route 1) and run all night for one non-trivial serendipitous discovery by the model that is not in its
training data. Pre-registration: `PHASE5_PLAN.md` (02:20, before any proposer saw a calibration law), frozen with the
layer in `protected/phase5/MANIFEST5.sha256` (03:40, 33 files, sha256 36b4413e…).

Implemented:
- **Record R0** (`protected/phase5/record5.py`): ETP blueprint ch. 20 (10 Austin laws, 96 candidates, 24 laws with
  unknown finite side), Trace-Tree v3 (32 certified), ALPS (E12857/E33436), ETP v2 (E677 ⇒ E255 finite). Transcribed
  from the public pages (no downloads); all 130 laws parse with order 5 and every listed dual pair checks.
- **Observation set O** (`observe5.py`): 62 open laws of Table 20.2 + 22 of Table 20.3 (+ E17260/E28740 finite side,
  E677/E255, E854/E10), checked automatically against every certified structure; hits sealed in an obfuscated ledger.
- **Generator** (`pools5.py`): ALPS-style one-step extensions of the 12 known Austin laws (never of calibration or
  open laws), salted splits; dev pools of order 6–7, exploration pools of order 8–10.
- **Engine** (`rewrite5.py`): unfailing Knuth–Bendix completion (KBO/LPO, both lexicographic directions,
  definitional constants). Certificate = ground-convergent system in which the law is joinable → a nontrivial model
  (the ALPS judge's construction standard). Re-checked by `check_convergent` and by an independently written stdlib
  checker (`tools/indep_check5.py`; agreement 40/40).
- **Arms**: S0 random equations, S1 enumerated equations, L0 untrained Qwen3-4B, L1 4.8M-parameter transformer
  trained from scratch only on certified artifacts, L2 Qwen3-4B + LoRA r32 on the same 144 certified artifacts; same
  budget (k = 64 hint proposals per law, ≤ 4 checker calls each), same token mask and decoding for the LLM arms.

Not implemented, and why: downloads/installs (ETP repository, ALPS corpus/judge, Trace-Tree code, ATP portfolio,
Olmo) need your explicit OK with filename, source and size; Lean certificates (Lean is blocked on this machine, §2);
the trace-tree construction channel; the RL arm (L3).

## 2. Environment change found tonight — needs your attention
Since about 02:25 Windows Application Control blocks native modules that loaded yesterday: `regex` (_regex.pyd),
scipy (`_linalg_pythran`), z3 (`libz3.dll`) and Lean (`lean.exe`, exit 0xC0E90002). As a result `transformers`
and `peft` no longer import. No setting was changed and no blocked file was loaded. The LLM arms ran through a
pure-PyTorch Qwen3 implementation written tonight (`src/qwen5.py`, same architecture and sampler; "The capital of
France is" → " Paris"; 51 samples/s; LoRA training 300 steps in 667 s). This looks like Smart App Control (or another App Control policy) enforcing; what
to do about it is your decision. Check Microsoft's current guidance first: turning Smart App Control off has
historically been one-way.

## 3. Engine reproduction and the narrowness of the channel
- Completion of the law alone settles all 10 Austin laws of ETP Table 20.1 and the ALPS-known Trace-Tree pairs; it
  settles none of the 28 Trace-Tree-new laws (as Twee in Trace-Tree's Table 5) and not E12857/E33436.
- Hints settle about 1 % of the hard tier: train split S1 6/538, S0 4/538; search split 2/80 at k = 144 (ALPS's
  eight ATP configurations: 2.8 % of their unresolved tier).

## 4. K1 (pre-registered go/stop) — TRIGGERED
Units: the 16 duality classes of the 32 calibration laws; k = 64 per arm (`runs5/ladder/k1.json`). Every arm settles
the same 2 classes, the ALPS-known pairs E19966/E26105 and E22619/E22634, which completion of the law alone already
settles. No arm settles any of the 14 Trace-Tree-new classes. D = D′ = 0, sign-test p = 1.0. As pre-registered: no
confirmation pool; at matched budget the LoRA adds no search power on the calibration set. Parse rate L0 0.89,
L2 0.98, L1 0.08; distinct hints per law L0 35.4, L2 9.3, L1 4.7.

## 5. Exploration (descriptive; K1 had triggered)
Rounds 1–4: 1,157 hard laws of orders 8–11, k = 64 (`runs5/explore/`, `tools/report5`).

| arm | laws settled | unique to the arm | checker calls | parse rate |
|---|---|---|---|---|
| L0 untrained Qwen3-4B | 9 | 5 | 109,901 | 0.91 |
| L2 LoRA | 7 | 3 | 50,289 | 0.93 |
| S1 enumeration | 5 | 1 | 111,230 | — |
| L1 from scratch | 1 | 0 | 5,278 | 0.13 |

Rounds 1–3 settled eleven distinct laws. Round 4 (355 order-11 laws) added one settlement each for L0 and S1, and
none for L2 or L1. The LLM arms' unique settlements in rounds 1–3 have plain explanations:
- L2's three come from one memorised training artifact. The hint
  `((((((x*x)*x)*y)*(((x*x)*x)*y))*(((x*x)*x)*y))*z)*y = z` is a rule of the certified systems of 7 training laws,
  all extensions of E28770. L2 transferred it to three new extensions of the same seed.
- L0's four come from shrinking the target back to its seed law, or a near-seed law, and proposing that as the hint.
  For example, it proposed `x = (((y*y)*y)*x)*(y*z)`, which is E28770 itself.

These settle freshly generated laws (capability, not value): nobody has asked about them, and their finite side is
not proven.

## 6. The O-ledger
- **First (pre-registered) opening, 06:47.** It covers every structure produced by the screening, base completions,
  harvest, calibration ladder and exploration rounds 1–3. The ledger file did not exist, because the acceptor writes
  only when a structure satisfies an O-entry. So 0 lines and **0 hits** (`runs5/oledger_opened.json`).
- **Second opening, 08:04** (round 4, run as a separate block from 06:47:45): the ledger file still did not exist,
  so 0 lines and **0 hits**.
- **Positive control** (`runs5/analysis/known5.json`, all four rounds): 45 of the 114 certified structures satisfy at
  least one of the 44 laws whose answer is public. Each of those structures satisfies its generator seed (E28770,
  E22818, E41082) or its calibration target (E26105, E22634). None satisfies a known law that is neither its seed nor
  its target, and none satisfies a Trace-Tree-new law.
  - So the channel works, but tonight it only ever met structural relatives of the target. The O-laws are never
    seeds, by design.

## 7. What this means, and what would change it
- Measured on calibration at matched budget, the hint DSL plus completion cannot reach the models that make the
  Trace-Tree laws Austin. Neither can the LLM inside it. This is the report's predicted failure mode: LLMs at 0 % on
  the construction side in ALPS; Twee at 0/28.
- A real chance at the open laws needs one of these:
  1. **A trace-tree construction channel**, where the proposer suggests masks and clauses and a sound checker proves
     functionality and non-exception. Trace-Tree's code would make this a reimplementation instead of research. It is
     a download that needs your OK: github.com/YanbiaoLab/trace-tree-magmas, licence not stated, size unknown.
  2. **The ALPS corpus and judge**, for fresh admissible pools with certified finite triviality
     (github.com/EricX22/ALPS, licence not stated).
  3. **Lean, back**, for certificates, which depends on the Application Control decision in §2.
- Route 2 (record-table combinatorics) remains the report's fallback.

## Files
`PHASE5_PLAN.md`, `NOTEBOOK.md` (2026-11-09 block), `protected/phase5/*` (frozen), `src/qwen5.py`, `src/discover5.py`,
`src/tiny5.py`, `tools/{screen5,burst5,burst5x,sft5,train5,mkspecs5,ladder5,report5,known5,open5,indep_check5,
freeze5}.py`, `runs5/{pools,harvest,sft,ladder,explore,analysis}/`, `runs5/oledger_opened.json`.
