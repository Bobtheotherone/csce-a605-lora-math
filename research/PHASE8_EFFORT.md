# Phase 8: the effort of lemma chains (what is machine-checked, what is on paper)

Deliverable `effort-theory`. Lean file written by the stopped builder on 2026-11-13; reviewed, recompiled and documented
at the takeover of 2026-11-16 (learning-loop bundle). Nothing here touches a target law, a model or the GPU.

- Lean: `proofs/phase8/ChainEffort.lean`, core Lean 4.35.0, no Mathlib, no imports.
  sha256 `D6384C3D0BA4BC3C224856A0618B1DC0E6D28A991E5FC284CE82E5EDB19F0739`; compiled by
  `runs8/agents/effort-theory/compile_lean.py` (exit 0, record and clock time in `lean_compile.txt`, hash in
  `lean_sha256.txt`, hashed before and after the compile). `#print axioms` for all 11 theorems: `propext`,
  `Classical.choice`, `Quot.sound` (one_lemma_tail: `propext`, `Quot.sound`). No `sorry`, `admit`, `native_decide`.
- Numbers: `runs8/agents/effort-theory/effort_calc.py` -> `effort_tables.md` / `effort_tables.json` (regenerated
  2026-11-16 09:46:25); chain lengths of stored proofs: `m_stats.py` -> `m_stats.json`.
- Tests: `tests8/test_effort_theory.py` (9 tests: the Lean statements on 7,601 random integer instances, the meaning of
  `M` and `N` against exact fractions, the tables, the recorded hash and axioms).

## 1. Setting

A chain for a law needs `m` successive useful lemmas (cuts). At every state (law plus the cuts proved so far) the
proposer puts probability at least `q` on the set of useful next lemmas. A round draws `k` candidates independently;
the prover (one leg of `p8.chain.legs`) finds a useful one if one is present, at a cost of at most `c` per round.
`T_m` = number of rounds until `m` useful lemmas are found.

**Model assumptions (paper only, not in the kernel).** (A1) draws within a round are independent given the state;
(A2) a leg that is offered a useful lemma proves one (in the lab, a leg stops at the first provable disjunct and has a
time limit `b`, so A2 is an idealisation: in the dense-chain probe of `runs8/agents/lit-methods/chain_probe_table.json`
4 of 30 legs timed out at 3 s, each with a TRUE lemma as its goal, 5 non-target laws); (A3) a found lemma is never
lost (cuts are axioms from then on).

**Encoding in Lean.** Probabilities become natural-number weights: useful candidates weigh `u`, the others `v`, so
`q = u/(u+v)`; a round of `k` draws has total weight `(u+v)^k`, of which `v^k` has no useful candidate. A round with
`j` lemmas still needed and `R` rounds left has success weight `a j R` and failure weight `b j R`, `a + b = W`. Then
`M W a b j R = W^R E[min(T_j, R)]` and `N a b j R = W^R P(T_j > R)` are defined by the one-step recursions
(`M(j+1,R+1) = W^(R+1) + a M(j,R) + b M(j+1,R)`, `N(j+1,R+1) = a N(j,R) + b N(j+1,R)`); the test
`test_M_and_N_mean_what_the_document_says` checks both against exact fractions (`N/W^R` equals the negative-binomial
tail; `M/W^R` tends to `m/p` from below).

## 2. Statements

**(1) Expected rounds.** `E[T_m] <= m / (1 - (1-q)^k) <= m (1 + 1/(kq))`.
Proof: per round the success probability is `p >= 1 - (1-q)^k` (A1, A2); `1 - (1-q)^k >= kq/(1+kq)` because
`(1-q)^k <= 1/(1+kq)` (induction on `k`); the recursion for `E[min(T_j,R)]` gives `p E[min(T_j,R)] <= j` for every
horizon `R` (induction on `R`, step lemma `step_arith`); let `R -> infinity` (monotone convergence).

**(1') Tail.** `P(T_1 > R) <= (1-p)^R`; `P(T_{j+1} > L+R) <= (1-p)^L + P(T_j > R)`; hence
`P(T_m > m L) <= m (1-q)^(kL)`. So `L = ceil(ln(m/delta) / (k q))` rounds per lemma give success within `mL` rounds
with probability at least `1 - delta` (union form; `effort_tables.md` T2 and T3 compare it with the exact tail and a
Chernoff form, which is computed only, not proved).

**(2) Learned proposer against a rank-`r` enumerator.** An enumerator that needs rank `r` per useful lemma checks at
least `r` candidates, i.e. at least `r/k` rounds of `k`, per lemma (`m r / k` in all; by the paper's T12.3 a
decreasing-probability enumerator has `r <= 1/max_V q`, sharpened in `proofs/EffortSharp.lean` to
`r <= 1 + (1 - q(V))/max_V q`). If `r >= 10 (k + 1/q)`, then `10 E[T_m] <= m r / k`: the proposer needs at least ten
times fewer rounds (sufficient condition: the proposer's UPPER bound against the enumerator's LOWER bound). The
exact threshold (from the exact expectation) lies between `10 max(k, 1/q) - k` and `10 (k + 1/q)`; for example
`q = 0.01, k = 32`: exact 1,153, closed 1,320 (`effort_tables.md` T4).

**(3) Break-even (paper T9.3) for this system.** Training cost `D` (GPU seconds, charged once in the loop ledger),
per-law cost `mu0` without and `mu` with the adapter: the trained system is cheaper on `n` laws iff `D + n mu < n mu0`,
i.e. `n > D / (mu0 - mu)`. Against the rank-`r` enumerator, with cost `c` per round: `mu <= c m (1 + 1/(kq))`,
`mu0 >= c m r / k`, so a sufficient condition is
`n > D k q / (c m (q r - q k - 1))` (when `q r > q k + 1`).
In the ledger of `p8.iterate8`, `D` = `gpu_seconds_train` of the round that trained the adapter, and `mu0`, `mu` are
the per-law totals of `cost_view` for the control arm and the LoRA arm at equal settings; T9.3 is then evaluated from
stored numbers, never from these bounds.

## 3. What is machine-checked [K] and what is on paper only [P]

| claim | Lean theorem | form in Lean | status |
|---|---|---|---|
| `(1-q)^k <= 1/(1+kq)` | `round_fail_le` | `v^k ((u+v) + k u) <= (u+v)^(k+1)` | K |
| `1-(1-q)^k >= kq/(1+kq)` | `round_success_ge` | `(u+v)^k (k u) <= ((u+v)^k - v^k)((u+v) + k u)` | K |
| `E[min(T_j,R)] <= j/p`, every `R` | `expected_rounds_le` | `a0 M j R <= j W^(R+1)` for all weights with `a0 <= a`, `a + b = W` | K |
| same with `k` draws | `expected_rounds_draws` | `p = ((u+v)^k - v^k)/(u+v)^k` | K |
| `E[min(T_j,R)] <= j (1 + 1/(kq))` | `expected_rounds_chain` | `k u M j R <= j ((u+v) + k u) W^R` | K |
| `P(T_1 > R) <= (b0/W)^R` | `one_lemma_tail` | `N 1 R <= b0^R` | K |
| tail split | `N_split` | `N (j+1) (L+R) <= b0^L W^R + W^L N j R` | K |
| `P(T_j > jL) <= j (b0/W)^L` | `chain_tail`, `chain_tail_draws` | `N j (jL) W^L <= j b0^L W^(jL)`; with `b0 = v^k` | K |
| ten times fewer rounds if `r >= 10(k + 1/q)` | `ten_times` | `10 (k u M) <= j (r u) W^R` given `10((u+v) + k u) <= r u` | K |
| T9.3 break-even | `break_even_iff` | `D + n mu < n (mu + s) <-> D < n s` | K |
| chain break-even | `chain_break_even` | `D k u + n c m (u+v+ku) < n c m r u <-> D k u < n c m (r u - (u+v+ku))` | K |
| weights model probabilities; the success weight depends only on (lemmas still needed, rounds left) | - | - | P: the kernel statements quantify over every such weight function; a proposer whose success probability depends on the whole history is covered by the standard domination argument (each round succeeds with probability at least `p` given the past, so `T_m` is dominated by a sum of `m` geometric variables), which is not formalised |
| `E[T_m]` itself (not `E[min(T_m,R)]`) | - | - | P: monotone convergence, `R -> infinity` |
| irrational `q` | - | - | P: Lean takes `q = u/(u+v)` rational; monotonicity in `q` covers the rest |
| assumptions A1-A3 | - | - | P: modelling assumptions about the proposer and the prover |
| enumerator needs `>= r/k` rounds per lemma | - | - | P: definition of rank |
| Chernoff tail, exact thresholds, best `k`, break-even tables | - | - | computed (`effort_calc.py`), not proved |

## 4. Numbers that the loop can use (computed, not measured on a LoRA)

- Rounds per useful lemma, `1/(1-(1-q)^k)` (T1): `q = 0.01`: 100 (k 1), 12.9 (k 8), 3.64 (k 32); `q = 0.1`:
  10, 1.76, 1.04. The candidates checked per lemma grow slowly with `k` (101.5 -> 116 at `q = 0.01`, k 4 -> 32).
- Chain lengths of the stored clean proofs of 3,141 non-target trivial laws (`m_stats.json`): lemmas per proof
  median 7, mean 10.2, 90th percentile 22, maximum 73. A chain needs at most that many cuts if every lemma is a cut,
  and usually far fewer (the lit-methods probes: 3 given lemmas cut the direct proof time from 11.46 s to 0.16 s on
  5 laws, `runs8/agents/lit-methods/opt_probe_summary.json`).
- Break-even tables T5 and T6 use ILLUSTRATIVE `q` values and the phase-7 training cost `D = 1,989 s`
  (INVARIANTS B4); they show the shape, not a prediction: break-even after 0.3 to 3.1 laws when `q` rises from 0.001
  to 0.01, after 3.2 to 34 laws from 0.01 to 0.1, after 51 to 2,474 laws from 0.1 to 0.3 (over `m` 3, 5, 10 and
  `k` 8, 32).

## 5. What is not claimed

- No value of `q` has been measured for any adapter: no LoRA run has happened yet. The first GPU run
  (`p8/queue8.ps1`) and the expert-iteration rounds of `p8.iterate8` will give `q` per state (the share of a law's
  proposals that become cuts), and the ledger gives `c`, `D`, `mu0` and `mu`.
- The bounds say when learning CAN pay; INVARIANTS A7 still requires the matched controls and the 10x symbolic arm
  before any credit, and I8 a lower confidence bound on untouched data.
- Nothing here is new mathematics: these are elementary facts about geometric waiting times, checked in core Lean so
  that the lab's effort statements rest on a kernel-checked base.
