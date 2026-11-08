# MD lab — burst-loop research on the paper's learning mechanism

Python: `C:\Users\dimen\mdtools\venv-lab\Scripts\python.exe` (torch 2.14 + CUDA 13, transformers 5.22, peft 0.21).
Models: `C:\Users\dimen\mdtools\models\Qwen3-0.6B` (primary), `Qwen3-1.7B`.  Run everything from `lab/`.

## Layout
- `protected/` — FROZEN (hash manifest `protected/MANIFEST.sha256`, checked by `protected/test_protected.py`):
  benchmark generators (`families.py`, `repair_tasks.py`, `fde.py`), the data guard (`data.py`), the metric
  (`metric.py`), the select gate (`gate.py`, `gate_config.json`), fresh confirmation (`confirm.py`), the
  human-only sealed exporter (`make_sealed.py`), and the append-only `ledger/`.
- `src/` — research code (prompts, scoring, LoRA training, burst runner, cross-fit, symbolic GP).
- `tests/` — tests for `src` (off-switch bit-for-bit, batch == single, canonical order, GP sanity).
- `bursts/specs`, `bursts/results` — one JSON per burst; `runs/<id>/` — adapters (git-ignored) and per-item losses.
- `NOTEBOOK.md` (clock-timed log, dated errata), `state.json` (parameters, incumbents, bars, tabu, budgets),
  `PAPER_DIGEST.md` (paper anchors of every track).

## Split discipline
| pool | share | who may read it |
|---|---|---|
| search (folds A/B), t-search, FDE search | 40% | everyone (bursts, cross-fit) |
| select, t-select, FDE select | 20% | `python -m protected.gate` only; PASS/FAIL output; 8 queries per session |
| fresh, t-fresh, FDE fresh | 20% | `python -m protected.confirm` only; 4 single-use sets; ledgered |
| sealed, t-sealed, FDE sealed | 20% | the human only: `python -m protected.make_sealed --out <dir> --i-am-the-human` |

Clusters (family + premise set; the axiom is excluded so counterfactual pairs stay together) are hashed into
pools, so no cluster straddles two pools.

## Commands
```
python -m pytest -q                                   # all tests (protected + src)
python -m src.burst bursts/specs/B012.json            # one burst
python -m src.crossfit B012 --full                    # two-fold screen (+ gate adapter on A+B)
python -m protected.gate --track R --candidate runs/B012f0/spec.json --reason "..."
python -m protected.confirm --track R --set 0 --candidate ... --control ... --purpose "..."
```

## Phase 2 (from 2026-11-08 03:20)
New protected files with their own manifest `protected/MANIFEST2.sha256`: `families2.py` (BOOL3, SET12, MAT2F3,
PERM5 in-family; TERN5, PART16 held out), `data2.py`, `ladder2.py`, `gate2.py` + `gate2_config.json`, `confirm2.py`,
`make_sealed2.py`, `test_protected2.py`; ledger in `protected/ledger2/`. The ladder is fixed: `gate2` PASS only
records a pending candidate; `confirm2` promotes on CONFIRMED and stores per-item fresh losses.
```
python -m protected.gate2 --track R2 --candidate runs/<id>/spec.json --reason "..."
python -m protected.confirm2 --track R2 --set 0 --candidate ... [--control ...] [--negative ...] --purpose "..."
python -m protected.confirm2 --track T2 --set 1 --replicate --candidate <incumbent spec> --baseline <spec> --purpose "..."
python tools/fresh_pairwise.py T2 1 "incumbent|control:Z0H"      # post-hoc comparisons on a burned fresh set
```
Phase-2 sealed test (human only): `python -m protected.make_sealed2 --out <dir> --i-am-the-human`.

## For the human: the sealed test
`python -m protected.make_sealed --out D:\sealed_md_lab --i-am-the-human` writes the sealed packs and a manifest.
Score a final candidate with `src.evaluate.score_for_gate(spec, items, kind)` and `protected.metric`.
