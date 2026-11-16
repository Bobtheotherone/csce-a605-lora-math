# Public record check of 2026-11-16 (INVARIANTS A7), status only

Checked by the attribution-bundle agent (Claude Opus 5.5) on the takeover of the 'record-status' deliverable; the
stopped builder (2026-11-13) never wrote its document. Rows and times: `runs8/agents/record-status/observations_20261116.jsonl`
(14 rows, written by `log_obs_day.py`); every web request of today's check was made inside the window
2026-11-16 09:41:44 to 09:44:52 (local clock, UTC-9). The window start is the modification time of a file written
by a script before the first request, the end is the clock when the rows were logged; no time in this file was
typed. The table in section 3 is `runs8/agents/record-status/table_20261116.txt`, generated from the rows.

**Firewall statement.** STATUS check only. No construction, model, witness, proof chain or certificate of any law
was requested, copied or summarised; every page was read through a status-only question, and only 'law id, claimed
status, source, date' was recorded. No target file of the lab was opened. One web-search answer volunteered a
construction for laws outside this check; it was not recorded.

## 1. The answer

**Is any ALPS hard-tier law, or any of E9663, E36487, E23357, E23653, claimed settled anywhere, and on which side?**

- **E9663, E36487, E23357, E23653: no claim on the infinite (model) side in any record checked today.** The
  Order5 repository lists all four under 'infinite-model certificates pending', infinite side 'Not archived'
  (row O1); its newest commit is of 2026-09-17 and none of its 10 newest commits names them (row O2). The ETP
  blueprint chapter lists 9663 and 36487 in Table 20.2 and 23357 and 23653 in Table 20.3, with no statement that any
  listed law was resolved (row E1); no commit has touched the chapter sources since 2026-07-05 (row E2). Neither the
  arXiv search nor the web search found a 2026 claim (rows X1, X2).
- **Finite side:** the Order5 README states 'proved trivial (Lean)' for E9663 and E36487 (no nontrivial finite
  model; consistent with the blueprint's Table 20.2) and 'Unknown' for E23357 and E23653 (row O1).
- **ALPS hard tier: no public claim of a resolution found.** ALPS has one commit (2026-08-16) and one arXiv version
  (rows A1, A2); no leaderboard or results page was found (row X3). Trace-Tree's abstract counts 4 'ALPS-known'
  cases among its 32 certified laws (row T1); those are laws ALPS already knew, not hard-tier resolutions.
- **Caveat that matters (not checked, it needs target texts).** An ALPS hard-tier law that is (up to renaming and
  duality) one of the order-five laws with a public model claim would be claimed settled on the model side: the
  Order5 repository claims 122 infinite models (row O1) and Trace-Tree 32 (row T1). Before any hard-tier hit is
  called open, a key-only script must compare its class key with the class keys of the blueprint's order-five laws,
  and `tools/tt_check.py` must be run on it (A4, A7).

**Compared with the builder's notes of 2026-11-13** (`runs8/agents/record-status/record_body.md`, unpublished):
no change in any source that could be read on both days: ALPS still at e831af76, Trace-Tree still at v3 and commit
cb07143b, Order5 still at 2026-09-17 with the same four pending laws, the blueprint chapter unchanged. **Compared
with INVARIANTS B2 (2026-11-09):** no status change; the counts there are consistent with today's rows, with two
precisions that the builder also noted: the blueprint's 130 order-five laws are 10 known Austin laws plus 120 open
ones (96 + 24, row E1), and the finite side has ten open laws in five pairs, the fifth pair being E17260 / E28740
(row O1).

## 2. What could not be checked today

- **Lean Zulip, September to November 2026: NOT CHECKED.** The live channel view did not load anonymously (row Z1)
  and the static archive stops on 2026-02-28 (row Z2). The builder's notes of 2026-11-13 report keyword searches of
  the live server (a claim on 2026-08-05 of an infinite model for E5093, and no thread about ALPS); I could not
  repeat them, so they are unverified today. A7 requires the forum on the day of a claim: this source must be read
  with a working client (or by the user) before any claim.
- **arXiv full text of the last 12 months:** only the arXiv metadata search (row X1) and a general web search
  (rows X2, X3) were used.
- **GitHub as a whole:** only the named repositories (rows A2, T2, O2, E2, E3); no code search (it needs a login).
  Issues, pull requests and branches of the Order5 repository were not listed today.
- **Papers citing ALPS:** not checked today (the builder found two on 2026-11-13).
- **The key comparison** between ALPS's hard tier and the order-five laws with public claims (section 1, caveat).
- **Reliability:** each page was read once, through a tool in which a small model answers a question about the
  page; a transcription error is possible. The ALPS commit (row A2) and the Order5 pending list (row O1) agree with
  the builder's independent readings of 2026-11-13.

## 3. Table of sources

Column 'seen': the row was read on the web between the two clock values.

### 1. ALPS (arXiv 2608.15979, github.com/EricX22/ALPS)

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| A1 | arXiv abstract page of ALPS | https://arxiv.org/abs/2608.15979 | 2026-11-16 09:41:44 to 09:44:52 | v1 only, submitted 2026-08-17 00:14:53 UTC; no later version; comments '14 pages, 3 figures'; no erratum or update note. |
| A2 | GitHub API, commits of EricX22/ALPS | https://api.github.com/repos/EricX22/ALPS/commits?per_page=10 | 2026-11-16 09:41:44 to 09:44:52 | Exactly 1 commit: e831af76, 2026-08-16T13:18:49Z, 'ALPS init'. No commit after 2026-08-16 (same commit as the lab's local copy). |

### 2. Trace-Tree (arXiv 2609.05690, github.com/YanbiaoLab/trace-tree-magmas)

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| T1 | arXiv abstract page of Trace-Tree | https://arxiv.org/abs/2609.05690 | 2026-11-16 09:41:44 to 09:44:52 | Versions v1 2026-09-04, v2 2026-09-21, v3 2026-09-22 (current). Abstract: 96 order-five Austin candidates assessed; 28 new classifications (14 duality classes); 32 certified counting 4 ALPS-known cases. |
| T2 | GitHub API, commits of YanbiaoLab/trace-tree-magmas | https://api.github.com/repos/YanbiaoLab/trace-tree-magmas/commits?per_page=10 | 2026-11-16 09:41:44 to 09:44:52 | 7 commits; newest cb07143b 2026-10-14T08:00:59Z (merge of a Chinese README); the others are the arXiv v1-v3 snapshots of 2026-09-04 to 2026-09-22. Same as on 2026-11-13. |

### 3. YanbiaoLab/Order5-Austin-Law-Proofs

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| O1 | GitHub README of YanbiaoLab/Order5-Austin-Law-Proofs | https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs | 2026-11-16 09:41:44 to 09:44:52 | 130 equations (65 dual pairs) of Blueprint Tables 20.1-20.3; infinite-model certificates claimed 122; proved impossible or trivial 4 (E5834, E40037, E12294, E33856); INFINITE-MODEL CERTIFICATES PENDING 4: E9663, E36487, E23357, E23653 (infinite side 'Not archived'); finite side: E9663 and E36487 'proved trivial (Lean)', E23357 and E23653 'Unknown'; 10 equations open on the finite side: E13102, E33273, E17260, E28740, E20911, E25087, E23337, E23354, E23357, E23653. Latest explicit date in the README 2026-09-17. |
| O2 | GitHub API, commits of YanbiaoLab/Order5-Austin-Law-Proofs | https://api.github.com/repos/YanbiaoLab/Order5-Austin-Law-Proofs/commits?per_page=10 | 2026-11-16 09:41:44 to 09:44:52 | Newest commit 1db9879b 2026-09-17T03:34:34Z (docs: summary of infinite model families). No commit after 2026-09-17; no commit message in the 10 newest names E9663, E36487, E23357 or E23653. |

### 4. ETP blueprint and repository (teorth/equational_theories)

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| E1 | ETP blueprint, chapter 'Order 5 Austin laws' | https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html | 2026-11-16 09:41:44 to 09:44:52 | Three tables: 20.1 Austin laws (10), 20.2 trivial finite models, unknown infinite models (96), 20.3 unknown whether they admit finite models (24). 9663 and 36487 in Table 20.2; 23357 and 23653 in Table 20.3. No statement that a listed law has been resolved. |
| E2 | GitHub API, commits of teorth/equational_theories touching blueprint/src/chapter | https://api.github.com/repos/teorth/equational_theories/commits?path=blueprint/src/chapter&per_page=10 | 2026-11-16 09:41:44 to 09:44:52 | Newest commit touching the chapter sources 2026-07-05 (df8184f8, typo fix); none of the 10 newest names order 5, Austin or the four equations. |
| E3 | GitHub API, newest commits of teorth/equational_theories | https://api.github.com/repos/teorth/equational_theories/commits?per_page=8 | 2026-11-16 09:41:44 to 09:44:52 | Newest commit 8b87204d 2026-11-09T01:49:07Z (Higman-Neumann JSON fix); the 8 newest (2026-10-26 to 2026-11-09) are paper revisions for referee comments, CI and a missing dual; none names order 5, Austin laws, ALPS or the four equations. |

### 5. Lean Zulip, channel Equational

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| Z1 | Lean Zulip, live channel view (anonymous) | https://leanprover.zulipchat.com/#narrow/channel/458659-Equational | 2026-11-16 09:41:44 to 09:44:52 | NOT READABLE: the page returned a loading screen ('This view is still loading messages'); no topic could be read. |
| Z2 | Lean Zulip static archive, channel Equational (index) | https://leanprover-community.github.io/archive/stream/458659-Equational/index.html | 2026-11-16 09:41:44 to 09:44:52 | Archive last updated 2026-02-28 14:05 UTC; newest topic activity 2026-02-16. Topic titles matching order 5 or Austin: 'Some results from order 5' (latest 2025-11-11), 'Austin pairs' (latest 2024-12-07). No title names ALPS, Trace-Tree, collapse or the four equations. Does not cover September to November 2026. |

### 6. arXiv search and general web search

| row | source | URL | seen (clock, local) | status found |
|---|---|---|---|---|
| X1 | arXiv API search all:'Austin law' OR all:'Austin laws', newest first | http://export.arxiv.org/api/query?search_query=all:%22Austin%20law%22%20OR%20all:%22Austin%20laws%22&sortBy=submittedDate&sortOrder=descending&max_results=10 | 2026-11-16 09:41:44 to 09:44:52 | 2 entries: 2609.05690v3 (Trace-Tree, updated 2026-09-22) and 2608.15979v1 (ALPS, 2026-08-17). Neither title nor abstract names the four equations; Trace-Tree's abstract claims 28 new order-five classifications, not a hard-tier resolution. |
| X2 | General web search (WebSearch, standard mode) | WebSearch: Austin law magma order five infinite model 2026 E9663 OR E36487 OR E23357 OR E23653 | 2026-11-16 09:41:44 to 09:44:52 | No 2026 result on the four equations; the only relevant hit is the Zulip archive topic 'Some results from order 5' (2024-2025). |
| X3 | General web search (WebSearch, standard mode) | WebSearch: ALPS benchmark magma laws 'no nontrivial finite model' hard tier resolved 2026 | 2026-11-16 09:41:44 to 09:44:52 | No relevant result (unrelated benchmarks only): no leaderboard or results page for ALPS's hard tier found. |
