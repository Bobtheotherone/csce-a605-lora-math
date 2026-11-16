/-!
# ChainEffort: discrete core of the effort bounds for lemma chains (phase 8)

Core Lean 4 only (no Mathlib, no imports).  All statements are over `Nat`, obtained from the
probabilistic statements of `research/PHASE8_EFFORT.md` by clearing denominators.

Weights.  A proposal distribution is a weighted finite sample space: useful candidates have total
weight `u`, the others `v`, so `q = u / (u + v)`.  A round draws `k` candidates independently, so
the sample space of a round has weight `(u + v) ^ k` and the rounds with no useful candidate have
weight `v ^ k`.  A round therefore has total weight `W`, success weight `a` and failure weight `b`
with `a + b = W`; the weights may depend on the state (number of lemmas still needed) and on the
number of rounds left.

* `round_fail_le`       : `(1 - q)^k ≤ 1 / (1 + k q)`            (cleared: `v^k (V + k u) ≤ V^(k+1)`)
* `round_success_ge`    : `1 - (1 - q)^k ≥ k q / (1 + k q)`
* `expected_rounds_le`  : `E[min(T_j, R)] ≤ j / p` for every horizon `R`, when every round succeeds
                          with probability at least `p = a0 / W` (state- and time-dependent weights)
* `expected_rounds_chain` : `E[min(T_j, R)] ≤ j (1 + 1 / (k q))`
* `one_lemma_tail`      : `P(T_1 > R) ≤ (b0 / W)^R`  (numerator form)
* `N_split`             : `P(T_{j+1} > L + R) ≤ (b0 / W)^L + P(T_j > R)`
* `chain_tail`          : `P(T_j > j L) ≤ j (b0 / W)^L`; `chain_tail_draws`: `≤ j (1 - q)^(k L)`
* `ten_times`           : if `r ≥ 10 (k + 1/q)` then `10 k E[min(T_j, R)] ≤ j r`
* `break_even_iff`, `chain_break_even` : T9.3 for this system, cleared of denominators
-/

namespace MDLab.ChainEffort

/-! ## 1. One round of `k` independent draws -/

/-- `(1 - q)^k ≤ 1 / (1 + k q)` with `q = u / (u + v)`, after clearing denominators. -/
theorem round_fail_le (u v : Nat) : ∀ k : Nat, v ^ k * ((u + v) + k * u) ≤ (u + v) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have key : v * ((u + v) + (k + 1) * u) ≤ (u + v) * ((u + v) + k * u) := by
      have e : (u + v) * ((u + v) + k * u)
          = v * ((u + v) + (k + 1) * u) + (u * u + k * (u * u)) := by
        grind
      omega
    calc v ^ (k + 1) * ((u + v) + (k + 1) * u)
        = v ^ k * (v * ((u + v) + (k + 1) * u)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ v ^ k * ((u + v) * ((u + v) + k * u)) := Nat.mul_le_mul_left _ key
      _ = (v ^ k * ((u + v) + k * u)) * (u + v) := by grind
      _ ≤ (u + v) ^ (k + 1) * (u + v) := Nat.mul_le_mul_right _ ih
      _ = (u + v) ^ (k + 1 + 1) := (Nat.pow_succ ..).symm

/-- `1 - (1 - q)^k ≥ k q / (1 + k q)`: the success weight `(u+v)^k - v^k` of a round. -/
theorem round_success_ge (u v k : Nat) :
    (u + v) ^ k * (k * u) ≤ ((u + v) ^ k - v ^ k) * ((u + v) + k * u) := by
  have h := round_fail_le u v k
  rw [Nat.pow_succ] at h
  rw [Nat.sub_mul, Nat.mul_add ((u + v) ^ k) (u + v) (k * u)]
  omega

/-! ## 2. Expected number of rounds -/

/-- `M W a b j R = W^R * E[min(T_j, R)]`, where `T_j` is the number of rounds needed to obtain `j`
successive useful lemmas.  With `j + 1` lemmas needed and `R + 1` rounds left, the next round has
success weight `a (j+1) (R+1)` and failure weight `b (j+1) (R+1)` (total `W`). -/
def M (W : Nat) (a b : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | j + 1, R + 1 =>
      W ^ (R + 1) + a (j + 1) (R + 1) * M W a b j R + b (j + 1) (R + 1) * M W a b (j + 1) R

theorem step_arith (a0 P x y A B j : Nat) (h0 : a0 ≤ x) (h1 : a0 * A ≤ j * P)
    (h2 : a0 * B ≤ (j + 1) * P) :
    a0 * (P + x * A + y * B) ≤ (j + 1) * (P * (x + y)) := by
  have e1 : a0 * (P + x * A + y * B) = a0 * P + x * (a0 * A) + y * (a0 * B) := by grind
  have e2 : x * P + x * (j * P) + y * ((j + 1) * P) = (j + 1) * (P * (x + y)) := by grind
  have i1 : a0 * P ≤ x * P := Nat.mul_le_mul_right P h0
  have i2 : x * (a0 * A) ≤ x * (j * P) := Nat.mul_le_mul_left x h1
  have i3 : y * (a0 * B) ≤ y * ((j + 1) * P) := Nat.mul_le_mul_left y h2
  omega

/-- **Expected rounds.**  If every round succeeds with weight at least `a0` out of `W`
(probability at least `p = a0 / W`, whatever the state and the time), then for every horizon `R`
`E[min(T_j, R)] ≤ j / p`; cleared: `a0 * (W^R E[min(T_j, R)]) ≤ j * W^(R+1)`. -/
theorem expected_rounds_le (W a0 : Nat) (a b : Nat → Nat → Nat)
    (hW : ∀ j R, a j R + b j R = W) (ha : ∀ j R, a0 ≤ a j R) :
    ∀ R j, a0 * M W a b j R ≤ j * W ^ (R + 1) := by
  intro R
  induction R with
  | zero =>
    intro j
    cases j <;> simp [M]
  | succ R ih =>
    intro j
    cases j with
    | zero => simp [M]
    | succ j =>
      have h := step_arith a0 (W ^ (R + 1)) (a (j + 1) (R + 1)) (b (j + 1) (R + 1))
        (M W a b j R) (M W a b (j + 1) R) j (ha _ _) (ih j) (ih (j + 1))
      rw [hW] at h
      simp only [M]
      rw [Nat.pow_succ W (R + 1)]
      exact h

/-- **Expected rounds with `k` draws per round.**  If at every state the proposer puts weight at
least `u` out of `u + v` on useful lemmas and a round draws `k` candidates (so the round succeeds
with weight at least `(u+v)^k - v^k` out of `W = (u+v)^k`), then
`E[min(T_j, R)] ≤ j / (1 - (1 - q)^k)`, `q = u/(u+v)`;
cleared: `((u+v)^k - v^k) * (W^R E[min(T_j, R)]) ≤ j * W^(R+1)`. -/
theorem expected_rounds_draws (u v k : Nat) (a b : Nat → Nat → Nat)
    (hW : ∀ j R, a j R + b j R = (u + v) ^ k)
    (ha : ∀ j R, (u + v) ^ k - v ^ k ≤ a j R) :
    ∀ R j, ((u + v) ^ k - v ^ k) * M ((u + v) ^ k) a b j R ≤ j * ((u + v) ^ k) ^ (R + 1) :=
  expected_rounds_le ((u + v) ^ k) ((u + v) ^ k - v ^ k) a b hW ha

/-- **Expected rounds of a chain, closed form.**  If at every state the proposer puts weight at least `u` out of
`u + v` on useful lemmas and a round draws `k` candidates (so the round succeeds with weight at
least `(u+v)^k - v^k` out of `(u+v)^k`), then `E[min(T_j, R)] ≤ j (1 + 1/(k q))`, `q = u/(u+v)`;
cleared: `k u * (W^R E[min(T_j, R)]) ≤ j (u + v + k u) W^R`. -/
theorem expected_rounds_chain (u v k : Nat) (hV : 0 < u + v) (a b : Nat → Nat → Nat)
    (hW : ∀ j R, a j R + b j R = (u + v) ^ k)
    (ha : ∀ j R, (u + v) ^ k - v ^ k ≤ a j R) :
    ∀ R j, (k * u) * M ((u + v) ^ k) a b j R ≤ j * ((u + v) + k * u) * ((u + v) ^ k) ^ R := by
  intro R j
  have h1 := expected_rounds_le ((u + v) ^ k) ((u + v) ^ k - v ^ k) a b hW ha R j
  have h2 := round_success_ge u v k
  have hWpos : 0 < (u + v) ^ k := Nat.pow_pos hV
  rw [Nat.pow_succ] at h1
  generalize (u + v) ^ k = W at *
  generalize M W a b j R = E at *
  generalize W ^ R = P at *
  generalize W - v ^ k = a0 at *
  generalize (u + v) + k * u = Z at *
  generalize k * u = ku at *
  apply Nat.le_of_mul_le_mul_left _ hWpos
  calc W * (ku * E) = (W * ku) * E := by rw [Nat.mul_assoc]
    _ ≤ (a0 * Z) * E := Nat.mul_le_mul_right E h2
    _ = Z * (a0 * E) := by grind
    _ ≤ Z * (j * (P * W)) := Nat.mul_le_mul_left Z h1
    _ = W * (j * Z * P) := by grind

/-! ## 3. Tail for one lemma -/

/-- `N a b j R = W^R * P(T_j > R)`: weight of the outcomes of `R` rounds in which fewer than `j`
useful lemmas were found. -/
def N (a b : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 1
  | j + 1, R + 1 => a (j + 1) (R + 1) * N a b j R + b (j + 1) (R + 1) * N a b (j + 1) R

/-- `P(T_1 > R) ≤ (b0 / W)^R` when every round fails with weight at most `b0`. -/
theorem one_lemma_tail (b0 : Nat) (a b : Nat → Nat → Nat) (hb : ∀ j R, b j R ≤ b0) :
    ∀ R, N a b (0 + 1) R ≤ b0 ^ R := by
  intro R
  induction R with
  | zero => simp [N]
  | succ R ih =>
    simp only [N, Nat.mul_zero, Nat.zero_add]
    rw [Nat.pow_succ, Nat.mul_comm (b0 ^ R) b0]
    exact Nat.mul_le_mul (hb _ _) ih

/-- `P(T_j > R) ≤ P(T_{j+1} > R)`. -/
theorem N_mono_state (W : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W) :
    ∀ R j, N a b j R ≤ N a b (j + 1) R := by
  intro R
  induction R with
  | zero =>
    intro j
    cases j <;> simp [N]
  | succ R ih =>
    intro j
    cases j with
    | zero => simp [N]
    | succ j =>
      simp only [N]
      have h1 := ih j
      have h2 := ih (j + 1)
      have e1 := hW (j + 1) (R + 1)
      have e2 := hW (j + 1 + 1) (R + 1)
      calc a (j + 1) (R + 1) * N a b j R + b (j + 1) (R + 1) * N a b (j + 1) R
          ≤ a (j + 1) (R + 1) * N a b (j + 1) R + b (j + 1) (R + 1) * N a b (j + 1) R :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
        _ = W * N a b (j + 1) R := by rw [← Nat.add_mul, e1]
        _ = a (j + 1 + 1) (R + 1) * N a b (j + 1) R
              + b (j + 1 + 1) (R + 1) * N a b (j + 1) R := by rw [← Nat.add_mul, e2]
        _ ≤ a (j + 1 + 1) (R + 1) * N a b (j + 1) R
              + b (j + 1 + 1) (R + 1) * N a b (j + 1 + 1) R :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _

/-- `P(T_j > R + 1) ≤ P(T_j > R)`. -/
theorem N_step_le (W : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W) :
    ∀ j R, N a b j (R + 1) ≤ W * N a b j R := by
  intro j R
  cases j with
  | zero => simp [N]
  | succ j =>
    simp only [N]
    have h1 := N_mono_state W a b hW R j
    have e1 := hW (j + 1) (R + 1)
    calc a (j + 1) (R + 1) * N a b j R + b (j + 1) (R + 1) * N a b (j + 1) R
        ≤ a (j + 1) (R + 1) * N a b (j + 1) R + b (j + 1) (R + 1) * N a b (j + 1) R :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
      _ = W * N a b (j + 1) R := by rw [← Nat.add_mul, e1]

/-- `P(T_j > L + R) ≤ P(T_j > R)`. -/
theorem N_shift_le (W : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W)
    (j R : Nat) : ∀ L, N a b j (L + R) ≤ W ^ L * N a b j R := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have h := N_step_le W a b hW j (L + R)
    have e : L + 1 + R = (L + R) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.mul_comm (W ^ L) W, Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left W ih)

/-- `P(T_j > R) ≤ 1`. -/
theorem N_le_total (W : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W) :
    ∀ R j, N a b j R ≤ W ^ R := by
  intro R
  induction R with
  | zero =>
    intro j
    cases j <;> simp [N]
  | succ R ih =>
    intro j
    cases j with
    | zero => simp [N]
    | succ j =>
      simp only [N]
      have e1 := hW (j + 1) (R + 1)
      calc a (j + 1) (R + 1) * N a b j R + b (j + 1) (R + 1) * N a b (j + 1) R
          ≤ a (j + 1) (R + 1) * W ^ R + b (j + 1) (R + 1) * W ^ R :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (ih j)) (Nat.mul_le_mul_left _ (ih (j + 1)))
        _ = W ^ (R + 1) := by rw [← Nat.add_mul, e1, Nat.pow_succ, Nat.mul_comm]

/-- `P(T_{j+1} > L + R) ≤ (b0/W)^L + P(T_j > R)`: either the first useful lemma takes more than
`L` rounds, or the remaining `j` take more than `R`. -/
theorem N_split (W b0 : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W)
    (hb : ∀ j R, b j R ≤ b0) (j R : Nat) :
    ∀ L, N a b (j + 1) (L + R) ≤ b0 ^ L * W ^ R + W ^ L * N a b j R := by
  intro L
  induction L with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_trans (N_le_total W a b hW R (j + 1)) (Nat.le_add_right _ _)
  | succ L ih =>
    have e : L + 1 + R = (L + R) + 1 := by omega
    rw [e]
    simp only [N]
    have hx := hW (j + 1) (L + R + 1)
    have hy := hb (j + 1) (L + R + 1)
    have h1 := N_shift_le W a b hW j R L
    rw [Nat.pow_succ, Nat.pow_succ]
    generalize a (j + 1) (L + R + 1) = x at *
    generalize b (j + 1) (L + R + 1) = y at *
    generalize N a b j (L + R) = A at *
    generalize N a b (j + 1) (L + R) = B at *
    generalize N a b j R = C at *
    generalize b0 ^ L = bL at *
    generalize W ^ L = WL at *
    generalize W ^ R = WR at *
    have e3 : x * (WL * C) + y * (bL * WR + WL * C) = y * (bL * WR) + WL * (x + y) * C := by
      grind
    have e4 : b0 * (bL * WR) + WL * (x + y) * C = bL * b0 * WR + WL * W * C := by
      rw [hx]; grind
    have i1 : x * A ≤ x * (WL * C) := Nat.mul_le_mul_left x h1
    have i2 : y * B ≤ y * (bL * WR + WL * C) := Nat.mul_le_mul_left y ih
    have i3 : y * (bL * WR) ≤ b0 * (bL * WR) := Nat.mul_le_mul_right _ hy
    omega

/-- **Tail bound for a chain.**  If every round fails with weight at most `b0` out of `W`, then
`P(T_j > j L) ≤ j (b0 / W)^L`; cleared: `N(j, j L) * W^L ≤ j * b0^L * W^(j L)`. -/
theorem chain_tail (W b0 L : Nat) (a b : Nat → Nat → Nat) (hW : ∀ j R, a j R + b j R = W)
    (hb : ∀ j R, b j R ≤ b0) :
    ∀ j, N a b j (j * L) * W ^ L ≤ j * b0 ^ L * W ^ (j * L) := by
  intro j
  induction j with
  | zero => simp [N]
  | succ j ih =>
    have e : (j + 1) * L = L + j * L := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hs := N_split W b0 a b hW hb j (j * L) L
    rw [e, Nat.pow_add]
    generalize N a b (j + 1) (L + j * L) = X at *
    generalize N a b j (j * L) = Y at *
    generalize b0 ^ L = bL at *
    generalize W ^ L = WL at *
    generalize W ^ (j * L) = WJ at *
    have e5 : (bL * WJ + WL * Y) * WL = bL * WJ * WL + WL * (Y * WL) := by grind
    have e6 : bL * WJ * WL + WL * (j * bL * WJ) = (j + 1) * bL * (WL * WJ) := by grind
    have i1 : X * WL ≤ (bL * WJ + WL * Y) * WL := Nat.mul_le_mul_right WL hs
    have i2 : WL * (Y * WL) ≤ WL * (j * bL * WJ) := Nat.mul_le_mul_left WL ih
    omega

/-- **Tail bound for a chain with `k` draws per round.**  Useful weight at least `u` out of
`u + v` at every state: `P(T_j > j L) ≤ j (1 - q)^(k L)`. -/
theorem chain_tail_draws (u v k L : Nat) (a b : Nat → Nat → Nat)
    (hW : ∀ j R, a j R + b j R = (u + v) ^ k) (hb : ∀ j R, b j R ≤ v ^ k) :
    ∀ j, N a b j (j * L) * ((u + v) ^ k) ^ L ≤ j * (v ^ k) ^ L * ((u + v) ^ k) ^ (j * L) :=
  chain_tail ((u + v) ^ k) (v ^ k) L a b hW hb

/-! ## 4. Comparison with an enumerator of rank `r`, and break-even (T9.3) -/

/-- **Ten times less budget.**  An enumerator that needs rank `r` per useful lemma spends at least
`r / k` rounds of `k` candidates per lemma, `j r / k` in all.  If `r ≥ 10 (k + 1/q)`
(cleared: `10 (u + v + k u) ≤ r u`), then ten times the proposer's expected number of rounds is
at most that: `10 k E[min(T_j, R)] ≤ j r` (cleared and multiplied by `u`). -/
theorem ten_times (u v k r : Nat) (hV : 0 < u + v) (a b : Nat → Nat → Nat)
    (hW : ∀ j R, a j R + b j R = (u + v) ^ k)
    (ha : ∀ j R, (u + v) ^ k - v ^ k ≤ a j R)
    (hr : 10 * ((u + v) + k * u) ≤ r * u) :
    ∀ R j, 10 * ((k * u) * M ((u + v) ^ k) a b j R) ≤ j * (r * u) * ((u + v) ^ k) ^ R := by
  intro R j
  have h := expected_rounds_chain u v k hV a b hW ha R j
  generalize M ((u + v) ^ k) a b j R = E at *
  generalize ((u + v) ^ k) ^ R = P at *
  generalize (u + v) + k * u = Z at *
  generalize k * u = ku at *
  generalize r * u = ru at *
  calc 10 * (ku * E) ≤ 10 * (j * Z * P) := Nat.mul_le_mul_left 10 h
    _ = j * (10 * Z) * P := by grind
    _ ≤ j * ru * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left j hr)

/-- **Break-even (paper T9.3).**  Training cost `D`, per-law cost `mu` after training and
`mu + s` before (saving `s` per law): on `n` laws the trained system is cheaper in total exactly
when `D < n s`, that is `n > D / s`. -/
theorem break_even_iff (D n mu s : Nat) : D + n * mu < n * (mu + s) ↔ D < n * s := by
  rw [Nat.mul_add]
  omega

/-- **Break-even for lemma chains.**  Cost `c` per round, `m` lemmas per law.  Per-law costs
multiplied by `k u`: proposer at most `c m (u + v + k u)` (from `expected_rounds_chain`),
enumerator at least `c m r u` (rank `r`, at least `r / k` rounds per lemma).  The trained
proposer is cheaper on `n` laws iff `D k u < n c m (r u - (u + v + k u))`, that is
`n > D q k / (c m (q r - q k - 1))`. -/
theorem chain_break_even (D n c m k u v r : Nat) (h : u + v + k * u ≤ r * u) :
    D * (k * u) + n * (c * m * (u + v + k * u)) < n * (c * m * (r * u)) ↔
      D * (k * u) < n * (c * m * (r * u - (u + v + k * u))) := by
  have e : c * m * (r * u)
      = c * m * (u + v + k * u) + c * m * (r * u - (u + v + k * u)) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [e]
  exact break_even_iff _ _ _ _

end MDLab.ChainEffort

#print axioms MDLab.ChainEffort.round_fail_le
#print axioms MDLab.ChainEffort.round_success_ge
#print axioms MDLab.ChainEffort.expected_rounds_le
#print axioms MDLab.ChainEffort.expected_rounds_chain
#print axioms MDLab.ChainEffort.one_lemma_tail
#print axioms MDLab.ChainEffort.N_split
#print axioms MDLab.ChainEffort.chain_tail
#print axioms MDLab.ChainEffort.chain_tail_draws
#print axioms MDLab.ChainEffort.ten_times
#print axioms MDLab.ChainEffort.break_even_iff
#print axioms MDLab.ChainEffort.chain_break_even
