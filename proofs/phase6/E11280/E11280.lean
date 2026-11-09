/-
  Magma law E11280:   x = y * ((y * (z * y)) * (x * y))
  Trace-tree magma.  Carrier: finite binary trees over atoms (Nat) with free pairing `node`.
  S, C := the LEAST relations closed under
      S a b (node a b)          C a b o → S a b o          S z y w → S x y u → C y (node (node y w) u) x
  Operation: a ⋆ b = o if C a b o, otherwise node a b.
  Core Lean 4 only (no Mathlib), no sorry, no native_decide.
-/
namespace E11280

inductive Tree where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq, Repr

open Tree

def size : Tree → Nat
  | atom _ => 1
  | node a b => size a + size b + 1

theorem size_pos (t : Tree) : 0 < size t := by
  cases t <;> simp only [size] <;> omega

/-! ## 1. Least fixed point as a mutual inductive definition -/
mutual
  inductive S : Tree → Tree → Tree → Prop where
    | free (a b : Tree) : S a b (node a b)
    | exc {a b o : Tree} : C a b o → S a b o
  inductive C : Tree → Tree → Tree → Prop where
    | mk {x y z w u : Tree} : S z y w → S x y u → C y (node (node y w) u) x
end

/- Leastness: (S, C) is contained in every pair of relations closed under the rules. -/
mutual
theorem S_least (S' C' : Tree → Tree → Tree → Prop)
    (h1 : ∀ a b, S' a b (node a b)) (h2 : ∀ a b o, C' a b o → S' a b o)
    (h3 : ∀ x y z w u, S' z y w → S' x y u → C' y (node (node y w) u) x) :
    ∀ {a b o : Tree}, S a b o → S' a b o
  | _, _, _, .free a b => h1 a b
  | _, _, _, .exc hc => h2 _ _ _ (C_least S' C' h1 h2 h3 hc)
theorem C_least (S' C' : Tree → Tree → Tree → Prop)
    (h1 : ∀ a b, S' a b (node a b)) (h2 : ∀ a b o, C' a b o → S' a b o)
    (h3 : ∀ x y z w u, S' z y w → S' x y u → C' y (node (node y w) u) x) :
    ∀ {a b o : Tree}, C a b o → C' a b o
  | _, _, _, .mk hz hx => h3 _ _ _ _ _ (S_least S' C' h1 h2 h3 hz) (S_least S' C' h1 h2 h3 hx)
end

/-! ## 2. Inversion and the key structural lemma -/
theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ w u, b = node (node a w) u ∧ (∃ z, S z a w) ∧ S o a u := by
  cases h with
  | mk hz hx => exact ⟨_, _, rfl, ⟨_, hz⟩, hx⟩

theorem S_inv {p q r : Tree} (h : S p q r) : r = node p q ∨ C p q r := by
  cases h with
  | free => exact Or.inl rfl
  | exc hc => exact Or.inr hc

/-- An S-value is the free pair, or the 2nd argument is `node (node p _) _` and the value is
    strictly smaller than the 2nd argument. -/
theorem S_cases {p q r : Tree} (h : S p q r) :
    r = node p q ∨ ((∃ w u, q = node (node p w) u) ∧ size r < size q) := by
  rcases S_inv h with h1 | hc
  · exact Or.inl h1
  · right
    obtain ⟨w, u, hq, -, hs⟩ := C_inv hc
    refine ⟨⟨w, u, hq⟩, ?_⟩
    rw [hq]
    rcases S_inv hs with h2 | hc2
    · rw [h2]; simp only [size]; omega
    · obtain ⟨w', u', hp, -, -⟩ := C_inv hc2
      rw [hp]; simp only [size]; omega

/-! ## 3. Functionality of C -/
theorem C_functional {a b o1 o2 : Tree} (h1 : C a b o1) (h2 : C a b o2) : o1 = o2 := by
  obtain ⟨w, u, hb, -, hs1⟩ := C_inv h1
  obtain ⟨w', u', hb', -, hs2⟩ := C_inv h2
  rw [hb] at hb'
  injection hb' with _ hu
  rw [← hu] at hs2
  rcases S_inv hs1 with e1 | c1 <;> rcases S_inv hs2 with e2 | c2
  · rw [e1] at e2
    injection e2 with h _
  · exfalso
    obtain ⟨w5, u5, ha, -, hs5⟩ := C_inv c2
    rcases S_cases hs5 with h6 | ⟨⟨w6, u6, ho⟩, -⟩
    · have s1 := congrArg size ha; have s2 := congrArg size e1; have s3 := congrArg size h6
      simp only [size] at s1 s2 s3; omega
    · have s1 := congrArg size ha; have s2 := congrArg size e1; have s3 := congrArg size ho
      simp only [size] at s1 s2 s3; omega
  · exfalso
    obtain ⟨w5, u5, ha, -, hs5⟩ := C_inv c1
    rcases S_cases hs5 with h6 | ⟨⟨w6, u6, ho⟩, -⟩
    · have s1 := congrArg size ha; have s2 := congrArg size e2; have s3 := congrArg size h6
      simp only [size] at s1 s2 s3; omega
    · have s1 := congrArg size ha; have s2 := congrArg size e2; have s3 := congrArg size ho
      simp only [size] at s1 s2 s3; omega
  · obtain ⟨_, _, ha1, -, -⟩ := C_inv c1
    obtain ⟨_, _, ha2, -, -⟩ := C_inv c2
    rw [ha1] at ha2
    injection ha2 with h3 _
    injection h3 with h4 _

/-! ## 4. The two inner products of the law are always free -/
/-- If S z y w then y ⋆ w is free. -/
theorem claimA {y z w o : Tree} (hw : S z y w) : ¬ C y w o := by
  intro hc
  obtain ⟨w', u', hwe, -, hs⟩ := C_inv hc
  rcases S_cases hw with h1 | ⟨-, h2⟩
  · rw [h1] at hwe
    injection hwe with _ hy
    rw [← hy] at hs
    rcases S_cases hs with h3 | ⟨-, h4⟩
    · have := congrArg size h3; simp only [size] at this; omega
    · omega
  · rw [hwe] at h2; simp only [size] at h2; omega

/-- If S z y w and S x y u then (node y w) ⋆ u is free. -/
theorem claimB {x y z w u o : Tree} (hw : S z y w) (hu : S x y u) : ¬ C (node y w) u o := by
  intro hc
  obtain ⟨w'', u'', hue, -, hs⟩ := C_inv hc
  rcases S_cases hu with h1 | ⟨-, h2⟩
  · rw [h1] at hue
    injection hue with _ hy
    rw [← hy] at hs
    -- hs : S o (node y w) y
    rcases S_inv hs with h3 | hc2
    · have := congrArg size h3; simp only [size] at this; omega
    · obtain ⟨w3, u3, he, -, hs2⟩ := C_inv hc2
      injection he with hy3 hw3
      rw [← hw3] at hs2
      -- hs2 : S y o w,   hy3 : y = node o w3
      rcases S_cases hs2 with h5 | ⟨⟨w4, u4, ho⟩, -⟩
      · rcases S_cases hw with h7 | ⟨-, h8⟩
        · rw [h5] at h7
          injection h7 with _ h10
          rw [h10] at hy3
          have := congrArg size hy3; simp only [size] at this; omega
        · rw [h5] at h8; simp only [size] at h8; omega
      · rw [ho] at hy3; have := congrArg size hy3; simp only [size] at this; omega
  · rw [hue] at h2; simp only [size] at h2; omega

/-! ## 5. The law for ANY operation meeting the specification (given S-membership of values) -/
theorem law_core (op : Tree → Tree → Tree)
    (hexc : ∀ a b o, C a b o → op a b = o)
    (hfree : ∀ a b, (∀ o, ¬ C a b o) → op a b = node a b)
    {x y z w u : Tree} (hw : S z y w) (hu : S x y u) :
    op y (op (op y w) u) = x := by
  rw [hfree y w (fun _ => claimA hw), hfree (node y w) u (fun _ => claimB hw hu)]
  exact hexc y _ x (C.mk hw hu)

/-! ## 6. Decidable recursive characterization (structural recursion on the 2nd argument:
    every recursive call is on its left-left subtree) -/
def ll : Tree → Option Tree
  | node (node z _) _ => some z
  | _ => none

def rightIs (w a : Tree) : Bool :=
  match w with
  | node _ r => decide (r = a)
  | atom _ => false

def optApp (f : Tree → Bool) : Option Tree → Bool
  | some z => f z
  | none => false

/-- cB a b o = true  ↔  C a b o. -/
def cB (a b o : Tree) : Bool :=
  match b with
  | node (node a' w) u =>
      decide (a' = a) &&
      (rightIs w a' || optApp (fun z0 => cB z0 a' w) (ll a')) &&
      (decide (u = node o a') || cB o a' u)
  | _ => false

def sB (a b o : Tree) : Bool := decide (o = node a b) || cB a b o

theorem cB_atom (a o : Tree) (k : Nat) : cB a (atom k) o = false := rfl
theorem cB_node_atom (a o u : Tree) (k : Nat) : cB a (node (atom k) u) o = false := rfl
theorem cB_node (a a' w u o : Tree) :
    cB a (node (node a' w) u) o =
      (decide (a' = a) &&
      (rightIs w a' || optApp (fun z0 => cB z0 a' w) (ll a')) &&
      (decide (u = node o a') || cB o a' u)) := rfl

theorem ll_some {a z : Tree} (h : ll a = some z) : ∃ w u, a = node (node z w) u := by
  cases a with
  | atom k => cases h
  | node l u =>
    cases l with
    | atom k => cases h
    | node z' w =>
      have h' : some z' = some z := h
      injection h' with h''
      exact ⟨w, u, by rw [h'']⟩

theorem rightIs_true {w a : Tree} (h : rightIs w a = true) : ∃ z, w = node z a := by
  cases w with
  | atom k => cases h
  | node l r =>
    have h' : decide (r = a) = true := h
    exact ⟨l, by rw [of_decide_eq_true h']⟩

theorem optApp_true {f : Tree → Bool} {c : Option Tree} (h : optApp f c = true) :
    ∃ z, c = some z ∧ f z = true := by
  cases c with
  | none => cases h
  | some z => exact ⟨z, rfl, h⟩

theorem cB_iff_aux (n : Nat) : ∀ a b o, size b ≤ n → (cB a b o = true ↔ C a b o) := by
  induction n with
  | zero => intro a b o h; exfalso; have := size_pos b; omega
  | succ n ih =>
    intro a b o hb
    cases b with
    | atom k =>
      rw [cB_atom]
      constructor
      · intro h; cases h
      · intro hc; obtain ⟨_, _, he, _, _⟩ := C_inv hc; cases he
    | node l u =>
      cases l with
      | atom k =>
        rw [cB_node_atom]
        constructor
        · intro h; cases h
        · intro hc
          obtain ⟨_, _, he, _, _⟩ := C_inv hc
          injection he with he1 _
          cases he1
      | node a' w =>
        have ha' : size a' ≤ n := by simp only [size] at hb; omega
        have IH : ∀ x y, cB x a' y = true ↔ C x a' y := fun x y => ih x a' y ha'
        have hE : (rightIs w a' || optApp (fun z0 => cB z0 a' w) (ll a')) = true
                    ↔ ∃ z, S z a' w := by
          rw [Bool.or_eq_true]
          constructor
          · intro h
            rcases h with h | h
            · obtain ⟨z, hz⟩ := rightIs_true h
              rw [hz]; exact ⟨z, S.free z a'⟩
            · obtain ⟨z0, -, hz0⟩ := optApp_true h
              exact ⟨z0, S.exc ((IH z0 w).1 hz0)⟩
          · rintro ⟨z, hz⟩
            rcases S_inv hz with h | h
            · left; rw [h]; show decide (a' = a') = true; exact decide_eq_true rfl
            · right
              obtain ⟨w1, u1, ha, -, -⟩ := C_inv h
              rw [ha]
              show cB z (node (node z w1) u1) w = true
              rw [← ha]; exact (IH z w).2 h
        have hS : (decide (u = node o a') || cB o a' u) = true ↔ S o a' u := by
          rw [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (h | h)
            · rw [h]; exact S.free o a'
            · exact S.exc ((IH o u).1 h)
          · intro h
            rcases S_inv h with h | h
            · exact Or.inl h
            · exact Or.inr ((IH o u).2 h)
        rw [cB_node, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, hE, hS]
        constructor
        · rintro ⟨⟨rfl, ⟨z, hz⟩⟩, hs⟩
          exact C.mk hz hs
        · intro hc
          obtain ⟨w1, u1, he, ⟨z, hz⟩, hs⟩ := C_inv hc
          injection he with he1 he2
          injection he1 with he3 he4
          subst he2 he4 he3
          exact ⟨⟨rfl, z, hz⟩, hs⟩

theorem cB_iff (a b o : Tree) : cB a b o = true ↔ C a b o :=
  cB_iff_aux (size b) a b o (Nat.le_refl _)

theorem sB_iff (a b o : Tree) : sB a b o = true ↔ S a b o := by
  unfold sB
  rw [Bool.or_eq_true, decide_eq_true_eq, cB_iff]
  constructor
  · rintro (h | h)
    · rw [h]; exact S.free a b
    · exact S.exc h
  · intro h; exact S_inv h

instance (a b o : Tree) : Decidable (C a b o) := decidable_of_iff _ (cB_iff a b o)
instance (a b o : Tree) : Decidable (S a b o) := decidable_of_iff _ (sB_iff a b o)

/-! ## 7. The operation, computed from the characterization -/
/-- The only possible C-values: the left child of u when b = <_, <o, _>>, or the left-left child of a. -/
def cand1 : Tree → Option Tree
  | node _ (node o1 _) => some o1
  | _ => none

def findC (a b : Tree) : Option Tree :=
  if optApp (cB a b) (cand1 b) then cand1 b
  else if optApp (cB a b) (ll a) then ll a
  else none

def mul (a b : Tree) : Tree := (findC a b).getD (node a b)

theorem C_cand {a b o : Tree} (hc : C a b o) : cand1 b = some o ∨ ll a = some o := by
  obtain ⟨w, u, hb, -, hs⟩ := C_inv hc
  rcases S_inv hs with h | h
  · left; rw [hb, h]; rfl
  · right
    obtain ⟨w', u', ha, -, -⟩ := C_inv h
    rw [ha]; rfl

theorem findC_some {a b o : Tree} (h : findC a b = some o) : C a b o := by
  unfold findC at h
  by_cases h1 : optApp (cB a b) (cand1 b) = true
  · rw [ite_eq_left h1] at h
    obtain ⟨z, hz, hcz⟩ := optApp_true h1
    rw [hz] at h; injection h with h'
    rw [← h']; exact (cB_iff a b z).1 hcz
  · rw [ite_eq_right h1] at h
    by_cases h2 : optApp (cB a b) (ll a) = true
    · rw [ite_eq_left h2] at h
      obtain ⟨z, hz, hcz⟩ := optApp_true h2
      rw [hz] at h; injection h with h'
      rw [← h']; exact (cB_iff a b z).1 hcz
    · rw [ite_eq_right h2] at h; cases h

theorem findC_none {a b : Tree} (h : findC a b = none) : ∀ o, ¬ C a b o := by
  intro o hc
  have hc' := (cB_iff a b o).2 hc
  unfold findC at h
  by_cases h1 : optApp (cB a b) (cand1 b) = true
  · rw [ite_eq_left h1] at h
    obtain ⟨z, hz, -⟩ := optApp_true h1
    rw [hz] at h; cases h
  · rw [ite_eq_right h1] at h
    rcases C_cand hc with h3 | h3
    · apply h1; rw [h3]; exact hc'
    · have h2 : optApp (cB a b) (ll a) = true := by rw [h3]; exact hc'
      rw [ite_eq_left h2, h3] at h; cases h

theorem mul_exc {a b o : Tree} (hc : C a b o) : mul a b = o := by
  unfold mul
  cases hf : findC a b with
  | none => exact absurd hc (findC_none hf o)
  | some o' => exact C_functional (findC_some hf) hc

theorem mul_free {a b : Tree} (h : ∀ o, ¬ C a b o) : mul a b = node a b := by
  unfold mul
  cases hf : findC a b with
  | none => rfl
  | some o' => exact absurd (findC_some hf) (h o')

theorem mul_S (a b : Tree) : S a b (mul a b) := by
  unfold mul
  cases hf : findC a b with
  | none => exact S.free a b
  | some o' => exact S.exc (findC_some hf)

/-- Every operation meeting the specification has its values in S (uses decidability, no choice). -/
theorem spec_S (op : Tree → Tree → Tree)
    (hexc : ∀ a b o, C a b o → op a b = o)
    (hfree : ∀ a b, (∀ o, ¬ C a b o) → op a b = node a b) (a b : Tree) : S a b (op a b) := by
  cases hf : findC a b with
  | none => rw [hfree a b (findC_none hf)]; exact S.free a b
  | some o => rw [hexc a b o (findC_some hf)]; exact S.exc (findC_some hf)

/-- The specification determines the operation uniquely, and `mul` meets it. -/
theorem spec_unique (op : Tree → Tree → Tree)
    (hexc : ∀ a b o, C a b o → op a b = o)
    (hfree : ∀ a b, (∀ o, ¬ C a b o) → op a b = node a b) (a b : Tree) : op a b = mul a b := by
  cases hf : findC a b with
  | none => rw [hfree a b (findC_none hf), mul_free (findC_none hf)]
  | some o => rw [hexc a b o (findC_some hf), mul_exc (findC_some hf)]

/-! ## 8. Main theorems -/
theorem law_any_spec_op (op : Tree → Tree → Tree)
    (hexc : ∀ a b o, C a b o → op a b = o)
    (hfree : ∀ a b, (∀ o, ¬ C a b o) → op a b = node a b) (x y z : Tree) :
    x = op y (op (op y (op z y)) (op x y)) :=
  (law_core op hexc hfree (spec_S op hexc hfree z y) (spec_S op hexc hfree x y)).symm

theorem law_E11280 (x y z : Tree) : x = mul y (mul (mul y (mul z y)) (mul x y)) :=
  law_any_spec_op mul (fun _ _ _ h => mul_exc h) (fun _ _ h => mul_free h) x y z

end E11280

open E11280 E11280.Tree in
#eval mul (atom 0) (node (node (atom 0) (node (atom 1) (atom 0))) (node (atom 1) (atom 0)))

#print axioms E11280.instDecidableEqTree
#print axioms E11280.cB
#print axioms E11280.S_least
#print axioms E11280.S_cases
#print axioms E11280.claimA
#print axioms E11280.claimB
#print axioms E11280.ll_some
#print axioms E11280.rightIs_true
#print axioms E11280.cB_iff_aux
#print axioms E11280.C_functional
#print axioms E11280.cB_iff
#print axioms E11280.law_any_spec_op
#print axioms E11280.law_E11280
