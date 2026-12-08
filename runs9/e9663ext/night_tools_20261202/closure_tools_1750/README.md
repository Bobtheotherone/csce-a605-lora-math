# Closure tools, state of 2026-12-02 17:50 (agent-derived, rule A1)

Copies from the session scratchpad (`g9663`). Nothing here is "Verified" (rule A2).
The order of the pipeline, the reasons behind each tool, and every outcome are in `lab/NOTEBOOK.md` (entries
2026-12-02 13:30-18:00) and in `lab/SESSION_REPORT_NIGHT_2026-12-02.md`.

| Tool | Role |
|---|---|
| `pre.py` | step model `l2_sr_p2g`, exact pre-images, matcher v4, GA sampling |
| `mincore.py` | greedy minimal cores, limit reduction R1/R2 (no dangling atoms), validation |
| `closure2.py` | closure v8b: targets to cores; bank + one-step vetting; core sharing between processes |
| `onestep.py` | one-step check of a core (each variable as the newest element), GA-confirmed; `safe_ren` (fresh names) |
| `classify2.py`, `injnorm.py` | pre-images with pending pairs, coverage, injectivity normalisation of f_s |
| `round2.py` | the next round's targets for a set of cores |
| `houdini.py`, `houdini_req.py`, `houdini_merge.py` | largest self-supporting subset (parallel version checked equal) |
| `altcores.py`, `nearmiss_L.py` | experiments: choice of core; essential atoms of an open pre-image |
| `danglecheck.py`, `bankcheck.py`, `clean_cores.py`, `valcores.py`, `integrate.py` | fake-core checks, validation, integration |
| `hard_states.txt` | bank: seeds of GA states where a core had a real hit (rebuild with `pre.ga_sample(10**6, s, 1)`) |
| `clean_spec4.txt` | the 159 clean cores (after removing T0K79 and C5K34) |
| `cl6_targets_fixed.txt` | the 8,749 open family targets (corrected Lq) |
