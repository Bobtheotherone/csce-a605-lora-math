# RUNBOOK — phase 7, from "plugged in" to the Gate A decision

Written in R0, 2026-11-09 ~15:05. Plan: `PHASE7_PLAN.md` (DRAFT). Memo: `research/PHASE7_R0.md`.
Run everything from `lab/` with `C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe` and
`PYTHONPATH=D:\Claude\Project_LoRA\lab\compat;D:\Claude\Project_LoRA\lab`. PowerShell 5.1: no `&&`; write Python to
files, never `python -c` with quotes; `python -u` for logs. Durations are estimates, to be replaced by measurements.

## 0. Power and housekeeping (2 min)
1. `(Get-CimInstance -Namespace root\wmi -ClassName BatteryStatus).PowerOnline` must be `True`. If not: stop.
   (At 14:41 on 2026-11-09 it already read True, 40 %; by 14:51 60 %.)
2. No lab Python process running: `Get-Process python -ErrorAction SilentlyContinue` (touch nothing you did not start).
3. `git -C . status --short` clean; branch `agent/phase7-20261109`.
4. `python -m tools.gpu_preflight` → exit 0. Exit 1: ask the user to check power settings; change nothing.

## 1. Apply the user's answers to the R0 batch (5 min)
Family preference; approved downloads and installs. Log them in `NOTEBOOK.md`. Nothing unapproved is fetched.

## 2. Method check (≤ 3 web pages left of the R0 allowance, ≤ 15 min, read directly, methods only)
TTT-Discover (arXiv 2601.16175) was read in R0 (memo §6); its Appendix A.1 (adaptive β) is worth one page if the
smooth weights are adopted. PatternBoost (2411.00566):
global/local alternation, elite fraction. FunSearch: islands, prompt construction. The repository's page on general
methods and bounds (not entry pages). Write differences from memo §4 into `research/PHASE7_R0_addendum.md`.

## 3. Record check (status-only subagent; 30–45 min)
Brief file: `research/RECORD_CHECK_BRIEF7.md` (write it first). The subagent returns a CSV
`cache/record7_snapshot.csv` with (v, k, t, value, lower bound, last-improved date) and a short report: eligible count
under the filter, improvement activity in the last 12 months, any 2026 automated or LLM campaign on this table
(arXiv, GitHub incl. unrefereed, forum, web). It returns **no object and no method label** for any entry.
Decision: eligible ≥ 400 → continue; 250–399 → shrink TRAIN; < 250 or a sweep of the range → fallback family, log.

## 4. Build (3–4 h; CPU only until step 6)
Order matters: verifier first, engine on synthetic parameters, record opened last.
| file | content |
|---|---|
| `protected/phase7/cover7.py` | verifier: block list → uncovered t-set count and size (numpy bitsets) |
| `protected/phase7/derive7.py` | frozen derivation rules, each output re-verified |
| `protected/phase7/record7.py` | snapshot loader, eligibility, salted splits TRAIN / GATE / T_req / O |
| `protected/phase7/ledger7.py` | serendipity ledger; sealed O-hits; opening command |
| `protected/phase7/gate7.py` | Q1 decision from stored per-instance results (exact binomial) |
| `src/dsl7.py` | grammar, parser, evaluator of group generators, canonical form, token mask |
| `src/inst7.py` | orbits of k- and t-sets; weighted orbit set cover (greedy + bounded improvement; `milp` when small) |
| `src/loop7.py` | round runner: sample → dedup → solve (process pool, timeouts) → verify → archive → elites; **checkpoint after every round** (`runs7/<arm>/<seed>/round_<r>.json` + adapter) and `--resume` |
| `src/lora7.py` | on-policy elite-CE update on `qwen5` (one pass per fresh batch, KL anchor, mixture sampling, rollback) |
| `src/sgp7.py`, `src/slib7.py`, `src/sa7.py` | S-GP learner, S-lib enumeration, classical annealing |
| `tools/pilot7.py`, `tools/gateA7.py`, `tools/report7.py`, `tools/power7.py`, `tools/freeze7.py` | pilot/G0, gate driver, tables, power simulation, manifest |
| `tools/chain7a.ps1` | background chain: preflight → arms in order → report; each step skips finished rounds |

## 5. Unit tests (`tests/test_phase7.py`; 20 min to run)
- Verifier: accepts complete coverings built by brute force at tiny synthetic parameters; rejects after removing any
  block; agrees with a second, naive implementation on 200 random cases.
- DSL: parse/print round trip; canonical form invariant under generator reordering; every sampled masked decode parses.
- Instantiation: output always passes the verifier; deterministic for fixed (program, instance); respects c_max.
- Derivation rules: each on synthetic objects, output verified.
- Ledger: a planted improvement on an O entry is recorded sealed and is invisible to the loop.
- Loop: kill after round 1, `--resume`, final archive identical to an uninterrupted run with the same seeds.
- Firewall: training-set builder raises if any GATE, T_req or O entry is present.
- Space size: distinct well-typed programs of length ≤ L exceed 10⁴ × (10B/c).
- Manifest test (after the freeze).

## 6. Calibration and pilot G0 on TRAIN only (GPU; 1.5–2 h; background, checkpointed)
1. Timings on synthetic parameters → K_max, T_max, c_max. Then open the snapshot and build the splits.
2. L0 sampling throughput for 4B and 8B (proposals/s, parse rate, distinct count).
3. Pilot: 40 TRAIN entries, 4 rounds, L2 vs S-GP vs L0: η̂ per round, distinct, duplicate rate, seconds per round.
4. Classical curve p_C(b) at B, 3B, 10B on the same 40 entries.
5. Decide G0 (plan §5). PASS → step 7. FAIL → research phase (charter §9), design A2.
6. `tools/power7.py`: joint power of the six tests at the pilot effect → final n_A.

## 7. Freeze (15 min)
Fill the open items of plan §11, change the plan header to FROZEN with the time, run `tools/freeze7.py`, run the
manifest test, write the NOTEBOOK line, commit. Only then may an arm touch GATE.

## 8. Warm start and Gate A (background chain; ~10–12 h total with defaults; resumable)
`powershell -File tools\chain7a.ps1` runs, each with logs in `runs7/logs/` and per-round checkpoints:
1. Warm start on TRAIN (R_w rounds), 3 seeds; S-GP fit on TRAIN — ~2 h.
2. L2 test-time ladder on GATE, 3 seeds — ~2.5 h (80 entries × 32 proposals × 5 rounds; ~10–20 min per round).
3. L0, L0-ICL, S-GP, S-lib, C-1× — ~3 h. 4. C-10× — ~3–4 h. 5. Secondary arms if time allows.
6. `tools/report7.py` + `protected/phase7/gate7.py` → `runs7/gateA/decision.json`.
While it runs: prepare the Main configuration and the verification-subagent brief; do not poll with sleep loops.
Watch: GPU temperature, `\GPU Process Memory(*)\Shared Usage` (WDDM spill), battery state at each notification.

## 9. After the decision
- SUPPORTED → open the O-ledger (first opening), then Main (plan §5) with the reach audit; candidates go through plan §9.
- FALSIFIED / INCONCLUSIVE → `research/PHASE7_R1.md`, new frozen design, at most 3 designs in total.
- Always: NOTEBOOK current, commit hourly, `SESSION_REPORT_PHASE7.md` at the end, plain statement of who earned credit.
