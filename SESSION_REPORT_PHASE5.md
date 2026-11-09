# Session report — phase 5 (open ETP magma laws; serendipity against a dated public record)

Status: IN PROGRESS (exploration rounds running; the O-ledger is still sealed). Numbers are copied from the files named.

## 1. What was asked and what was implemented
User (2026-11-09 01:40, then away): implement the deep-research report (`Routes to legitimate serendipitous
discovery.md`, route 1) and run all night for one non-trivial serendipitous discovery by the model that is not in its
training data. Pre-registration: `PHASE5_PLAN.md` (02:20, before any proposer saw a calibration law), frozen with the
layer in `protected/phase5/MANIFEST5.sha256` (03:40).

Implemented: a dated record R0 transcribed from the ETP blueprint ch. 20, Trace-Tree v3, ALPS and ETP v2
(`protected/phase5/record5.py`); an observation set O of 84 open order-5 laws plus three finite-side entries, checked
automatically against every certified structure and sealed (`observe5.py`); an ALPS-style law generator
(`pools5.py`); an unfailing Knuth–Bendix completion engine whose certificates (ground-convergent rewriting systems in
which the law is joinable) are the ALPS judge's construction standard (`rewrite5.py`, `accept5.py`); proposers S0
(random equations), S1 (enumerated equations), L0 (untrained Qwen3-4B), L1 (4.8M-parameter transformer trained from
scratch on certified artifacts only), L2 (Qwen3-4B + LoRA r32 on the same artifacts); the K1 calibration ladder on
Trace-Tree's 32 published classifications; an independent certificate checker written separately from a spec.

Not implemented, and why: no downloads or installs (ETP repository, ALPS corpus/judge, Trace-Tree code, ATP portfolio,
Olmo) — each needs the user's explicit OK with filename/source/size; no Lean certificates — Windows Application
Control blocks Lean on this machine since about 02:25 (see §2); no trace-tree construction channel; no RL arm (L3).

## 2. Environment change found tonight (needs the user's attention)
Since about 02:25 Windows Application Control blocks native modules that loaded yesterday: `regex` (_regex.pyd),
scipy (`_linalg_pythran`), z3 (`libz3.dll`) and Lean (`lean.exe`, exit 0xC0E90002). As a result `transformers` and
`peft` no longer import. No setting was changed and no blocked file was loaded. The LLM arms ran through a
pure-PyTorch Qwen3 implementation written tonight (`src/qwen5.py`: same architecture, same sampler; sanity: "The
capital of France is" → " Paris", 51 samples/s). This is probably Smart App Control switching to enforcement; only the
user can decide what to do about it.

## 3. Engine reproduction and calibration of the channel
- Completion of the law alone converges on 10/10 Austin laws of ETP Table 20.1 and on the ALPS-known Trace-Tree laws,
  on none of the 28 Trace-Tree-new laws (as Twee in Trace-Tree's Table 5); it does not reproduce ALPS's E12857/E33436.
- Independent checker (`tools/indep_check5.py`): agrees with ours on 40/40 certificates (20 accepted, 20 corrupted
  rejected).
- The hint channel is narrow: on the train split S1 (k 64) settles 6/538 order-7 HARD laws and S0 (k 32) 4/538; on the
  search split 2/80 at k 144. For comparison, ALPS's eight ATP configurations settle 2.8 % of their unresolved tier.

## 4. K1 (pre-registered go/stop) — TRIGGERED
16 duality classes of the 32 calibration laws, k = 64 per arm. Every arm settles the same 2 classes (the ALPS-known
pairs E19966/E26105 and E22619/E22634), which completion of the law alone already settles; no arm settles any of the
14 Trace-Tree-new classes. D = D' = 0, p = 1.0. As pre-registered: no confirmation pool; the LoRA adds no search power
here at matched budget. Diagnostics: parse rate L0 0.89, L2 0.98, L1 0.08; distinct hints per law L0 35.4, L2 9.3,
L1 4.7.

## 5. Exploration (descriptive) — pending
## 6. The O-ledger — sealed until the end of the runs
## 7. Vetting — pending
