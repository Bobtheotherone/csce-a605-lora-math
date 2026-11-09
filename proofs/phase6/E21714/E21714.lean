/-
  Independent formal verification of magma law E21714
        x = (y * (y * x)) * (x * (x * z))
  in the "trace-tree magma": free binary trees over countably many atoms (Nat),
  relations S, C given as the LEAST fixed point (mutual inductive predicates),
    S a b o  <->  o = <a,b>  \/  C a b o
    C a b o  <->  exists x y z w u, a = <y,w>, b = <x,u>, o = x, S y x w, S x z u
  and  a.b = o  if C a b o,  otherwise <a,b>.
  Core Lean 4 only.  No sorry, no native_decide.
-/

inductive T : Type where
  | atom : Nat → T
  | node : T → T → T
  deriving DecidableEq, Repr

namespace T

def size : T → Nat
  | atom _ => 1
  | node a b => size a + size b + 1

/-- left component (identity on atoms; only ever applied to nodes) -/
def lft : T → T
  | atom n => atom n
  | node a _ => a

/-- `startsWith u x = true`  iff  `u = node x _` -/
def startsWith : T → T → Bool
  | atom _, _ => false
  | node l _, x => decide (l = x)

end T

open T

/-! ## 1. Literal specification: least fixed point = mutual inductive predicates -/

mutual
inductive S : T → T → T → Prop where
  | free (a b : T) : S a b (node a b)
  | ofC {a b o : T} : C a b o → S a b o
inductive C : T → T → T → Prop where
  | mk {x y z w u : T} : S y x w → S x z u → C (node y w) (node x u) x
end

/-! ## 2. Decidable recursive characterisation (well-founded recursion on tree size)

  isExc a b : a = <y,w>, b = <x,u>, sB y x w, pB x u        ("a.b is exceptional")
  sB a b o  : o = <a,b>  or  (isExc a b and o = left b)       (decides S a b o)
  pB x u    : u = <x,_>  or  (x = <y',w'> and sB y' u w')     (decides  exists z, S x z u)
  Recursive calls go to (y,x) and (y',u): size(arg1)+size(arg2) strictly decreases. -/

mutual
def sB (a b o : T) : Bool :=
  decide (o = node a b) || (isExc a b && decide (o = lft b))
termination_by 2 * (size a + size b) + 1
decreasing_by all_goals (try simp_wf); all_goals (try simp only [size]); all_goals omega

def pB : T → T → Bool
  | node y w, u => startsWith u (node y w) || sB y u w
  | atom n, u => startsWith u (atom n)
termination_by x u => 2 * (size x + size u)
decreasing_by all_goals (try simp_wf); all_goals (try simp only [size]); all_goals omega

def isExc : T → T → Bool
  | node y w, node x u => sB y x w && pB x u
  | atom _, _ => false
  | node _ _, atom _ => false
termination_by a b => 2 * (size a + size b)
decreasing_by all_goals (try simp_wf); all_goals (try simp only [size]); all_goals omega
end

/-- The operation. -/
def op (a b : T) : T := if isExc a b = true then lft b else node a b

/-! ### Unfolding lemmas -/

theorem sB_eq (a b o : T) :
    sB a b o = (decide (o = node a b) || (isExc a b && decide (o = lft b))) := by
  rw [sB]

theorem isExc_nn (y w x u : T) : isExc (node y w) (node x u) = (sB y x w && pB x u) := by
  rw [isExc]

theorem isExc_atom_l (n : Nat) (b : T) : isExc (atom n) b = false := by
  rw [isExc]

theorem isExc_atom_r (a : T) (n : Nat) : isExc a (atom n) = false := by
  cases a <;> rw [isExc]

theorem pB_node (y w u : T) : pB (node y w) u = (startsWith u (node y w) || sB y u w) := by
  rw [pB]

theorem pB_atom (n : Nat) (u : T) : pB (atom n) u = startsWith u (atom n) := by
  rw [pB]

theorem isExc_true {a b : T} (h : isExc a b = true) :
    ∃ y w x u, a = node y w ∧ b = node x u ∧ sB y x w = true ∧ pB x u = true := by
  cases a with
  | atom n => rw [isExc_atom_l] at h; cases h
  | node y w =>
    cases b with
    | atom n => rw [isExc_atom_r] at h; cases h
    | node x u =>
      rw [isExc_nn, Bool.and_eq_true] at h
      exact ⟨y, w, x, u, rfl, rfl, h.1, h.2⟩

theorem sB_true {a b o : T} (h : sB a b o = true) :
    o = node a b ∨ (isExc a b = true ∧ o = lft b) := by
  rw [sB_eq] at h
  simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

theorem op_free {a b : T} (h : isExc a b = false) : op a b = node a b := by
  simp [op, h]

theorem op_exc {a b : T} (h : isExc a b = true) : op a b = lft b := by
  simp [op, h]

/-! ## 3. Equivalence of the recursive characterisation with the least fixed point -/

/-- `S x z u` gives the "exists z" condition. -/
theorem pB_of_sB {x z u : T} (h : sB x z u = true) : pB x u = true := by
  rcases sB_true h with e | ⟨he, e⟩
  · subst e
    cases x with
    | atom n => rw [pB_atom]; simp [startsWith]
    | node y w => rw [pB_node]; simp [startsWith]
  · obtain ⟨y, w, x', u', rfl, rfl, h1, _⟩ := isExc_true he
    have e' : u = x' := by simpa only [lft] using e
    rw [pB_node, e', h1]
    simp

/-- Soundness: least-fixed-point derivations are accepted by the recursive check. -/
theorem S_C_sound :
    (∀ {a b o : T}, S a b o → sB a b o = true) ∧
    (∀ {a b o : T}, C a b o → isExc a b = true ∧ o = lft b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact @S.rec (fun a b o _ => sB a b o = true)
      (fun a b o _ => isExc a b = true ∧ o = lft b)
      (fun a b => by rw [sB_eq]; simp)
      (fun _ ih => by rw [sB_eq, ih.1, ih.2]; simp)
      (fun _ _ ih1 ih2 => ⟨by simp [isExc_nn, ih1, pB_of_sB ih2], rfl⟩)
      _ _ _ h
  · exact @C.rec (fun a b o _ => sB a b o = true)
      (fun a b o _ => isExc a b = true ∧ o = lft b)
      (fun a b => by rw [sB_eq]; simp)
      (fun _ ih => by rw [sB_eq, ih.1, ih.2]; simp)
      (fun _ _ ih1 ih2 => ⟨by simp [isExc_nn, ih1, pB_of_sB ih2], rfl⟩)
      _ _ _ h

/-- Completeness, by strong induction on size a + size b. -/
theorem complete_aux : ∀ n : Nat, ∀ a b o : T, size a + size b < n → sB a b o = true → S a b o := by
  intro n
  induction n with
  | zero => intro a b o hs _; exact absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    intro a b o hs h
    rcases sB_true h with e | ⟨he, e⟩
    · rw [e]; exact S.free a b
    · obtain ⟨y, w, x, u, rfl, rfl, h1, h2⟩ := isExc_true he
      have e' : o = x := by simpa only [lft] using e
      rw [e']
      simp only [size] at hs
      have hS1 : S y x w := ih y x w (by omega) h1
      have hP : ∃ z, S x z u := by
        cases x with
        | atom m =>
          rw [pB_atom] at h2
          cases u with
          | atom k => simp [startsWith] at h2
          | node l r =>
            simp only [startsWith, decide_eq_true_eq] at h2
            subst h2
            exact ⟨r, S.free _ r⟩
        | node y' w' =>
          rw [pB_node, Bool.or_eq_true] at h2
          rcases h2 with h2 | h2
          · cases u with
            | atom k => simp [startsWith] at h2
            | node l r =>
              simp only [startsWith, decide_eq_true_eq] at h2
              subst h2
              exact ⟨r, S.free _ r⟩
          · simp only [size] at hs
            have hS : S y' u w' := ih y' u w' (by omega) h2
            -- witness z = <u,<u,atom 0>> :  C (<y',w'>) (<u,<u,0>>) u
            exact ⟨node u (node u (atom 0)), S.ofC (C.mk hS (S.free u (atom 0)))⟩
      obtain ⟨z, hz⟩ := hP
      exact S.ofC (C.mk hS1 hz)

theorem S_iff (a b o : T) : S a b o ↔ sB a b o = true :=
  ⟨S_C_sound.1, complete_aux _ a b o (Nat.lt_succ_self _)⟩

theorem P_iff (x u : T) : (∃ z, S x z u) ↔ pB x u = true := by
  constructor
  · rintro ⟨z, hz⟩
    exact pB_of_sB ((S_iff _ _ _).1 hz)
  · intro h2
    cases x with
    | atom m =>
      rw [pB_atom] at h2
      cases u with
      | atom k => simp [startsWith] at h2
      | node l r =>
        simp only [startsWith, decide_eq_true_eq] at h2
        subst h2
        exact ⟨r, S.free _ r⟩
    | node y' w' =>
      rw [pB_node, Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · cases u with
        | atom k => simp [startsWith] at h2
        | node l r =>
          simp only [startsWith, decide_eq_true_eq] at h2
          subst h2
          exact ⟨r, S.free _ r⟩
      · exact ⟨node u (node u (atom 0)),
          S.ofC (C.mk ((S_iff _ _ _).2 h2) (S.free u (atom 0)))⟩

theorem C_iff (a b o : T) : C a b o ↔ (isExc a b = true ∧ o = lft b) := by
  constructor
  · exact S_C_sound.2
  · rintro ⟨h, rfl⟩
    obtain ⟨y, w, x, u, rfl, rfl, h1, h2⟩ := isExc_true h
    obtain ⟨z, hz⟩ := (P_iff x u).2 h2
    exact C.mk ((S_iff _ _ _).2 h1) hz

instance decS (a b o : T) : Decidable (S a b o) := decidable_of_iff _ (S_iff a b o).symm
instance decC (a b o : T) : Decidable (C a b o) := decidable_of_iff _ (C_iff a b o).symm

/-- (1) C is functional. -/
theorem C_functional {a b o o' : T} (h : C a b o) (h' : C a b o') : o = o' :=
  ((C_iff a b o).1 h).2.trans ((C_iff a b o').1 h').2.symm

/-- `op` meets the specification:  a.b = o if C a b o, otherwise <a,b>. -/
theorem op_spec (a b : T) :
    (∀ o, C a b o → op a b = o) ∧ ((¬ ∃ o, C a b o) → op a b = node a b) := by
  constructor
  · intro o h
    obtain ⟨he, rfl⟩ := (C_iff a b o).1 h
    exact op_exc he
  · intro hn
    cases he : isExc a b
    · exact op_free he
    · exact absurd ⟨lft b, (C_iff a b (lft b)).2 ⟨he, rfl⟩⟩ hn

/-- Any operation meeting the specification coincides with `op` (constructively). -/
theorem spec_unique (f : T → T → T)
    (hf : ∀ a b, (∀ o, C a b o → f a b = o) ∧ ((¬ ∃ o, C a b o) → f a b = node a b)) :
    ∀ a b, f a b = op a b := by
  intro a b
  cases he : isExc a b
  · have hn : ¬ ∃ o, C a b o := fun ⟨o, ho⟩ => by
      have h1 := ((C_iff a b o).1 ho).1
      rw [he] at h1
      cases h1
    rw [(hf a b).2 hn, op_free he]
  · have ho : C a b (lft b) := (C_iff a b (lft b)).2 ⟨he, rfl⟩
    rw [(hf a b).1 _ ho, op_exc he]

/-! ## 4. The law -/

theorem sB_op (y x : T) : sB y x (op y x) = true := by
  cases h : isExc y x
  · rw [op_free h, sB_eq]; simp
  · rw [op_exc h, sB_eq, h]; simp

/-- Q: (a, <a,b>) never satisfies S a <a,b> b. -/
theorem Q_false : ∀ a b : T, sB a (node a b) b = false := by
  intro a
  induction a with
  | atom n =>
    intro b
    have hne : b ≠ node (atom n) (node (atom n) b) := by
      intro e; have := congrArg size e; simp only [size] at this; omega
    rw [sB_eq, isExc_atom_l]
    simp [hne]
  | node y w ihy _ =>
    intro b
    have hne : b ≠ node (node y w) (node (node y w) b) := by
      intro e; have := congrArg size e; simp only [size] at this; omega
    rw [sB_eq, isExc_nn, ihy]
    simp [hne]

/-- R: S c <d,e> f and S c d f cannot both hold. -/
theorem R_false {c d e f : T} (h1 : sB c (node d e) f = true) (h2 : sB c d f = true) : False := by
  rcases sB_true h1 with e1 | ⟨_, e1⟩
  · rcases sB_true h2 with e2 | ⟨hx, e2⟩
    · rw [e1] at e2
      have := congrArg size e2; simp only [size] at this; omega
    · obtain ⟨_, _, d1, d2, _, rfl, _, _⟩ := isExc_true hx
      simp only [lft] at e2
      rw [e1] at e2
      have := congrArg size e2; simp only [size] at this; omega
  · simp only [lft] at e1
    rcases sB_true h2 with e2 | ⟨hx, e2⟩
    · rw [e1] at e2
      have := congrArg size e2; simp only [size] at this; omega
    · obtain ⟨_, _, d1, d2, _, rfl, _, _⟩ := isExc_true hx
      simp only [lft] at e2
      rw [e1] at e2
      have := congrArg size e2; simp only [size] at this; omega

/-- Key lemma: a.(a.b) is never exceptional (covers both y.(y.x) and x.(x.z)). -/
theorem inner_free (a b : T) : isExc a (op a b) = false := by
  cases h : isExc a b
  · rw [op_free h]
    cases a with
    | atom n => exact isExc_atom_l n _
    | node y w => simp [isExc_nn, Q_false]
  · rw [op_exc h]
    obtain ⟨y, w, x, u, rfl, rfl, h1, _⟩ := isExc_true h
    simp only [lft]
    cases x with
    | atom n => exact isExc_atom_r _ n
    | node x2 u2 =>
      rw [isExc_nn]
      cases h2 : sB y x2 w
      · simp
      · exact (R_false h1 h2).elim

theorem op_inner (a b : T) : op a (op a b) = node a (op a b) := op_free (inner_free a b)

theorem outer_exc (x y z : T) : isExc (node y (op y x)) (node x (op x z)) = true := by
  simp [isExc_nn, sB_op y x, pB_of_sB (sB_op x z)]

/-- E21714 for the computable operation `op`, all trees x y z. -/
theorem E21714 (x y z : T) : x = op (op y (op y x)) (op x (op x z)) := by
  rw [op_inner y x, op_inner x z, op_exc (outer_exc x y z)]
  all_goals rfl

/-- E21714 for EVERY operation meeting the literal specification. -/
theorem E21714_spec (f : T → T → T)
    (hf : ∀ a b, (∀ o, C a b o → f a b = o) ∧ ((¬ ∃ o, C a b o) → f a b = node a b))
    (x y z : T) : x = f (f y (f y x)) (f x (f x z)) := by
  have hfo := spec_unique f hf
  simp only [hfo]
  exact E21714 x y z

/-- Relational form: the outer product is exceptional (literal C) with value x. -/
theorem E21714_rel (x y z : T) : C (op y (op y x)) (op x (op x z)) x := by
  rw [op_inner y x, op_inner x z]
  exact (C_iff _ _ _).2 ⟨outer_exc x y z, rfl⟩

/-- Inner products y.(y.x), x.(x.z) are never exceptional in the literal sense. -/
theorem inner_never_exc (a b : T) : ¬ ∃ o, C a (op a b) o := fun ⟨o, h⟩ => by
  have h1 := ((C_iff _ _ _).1 h).1
  rw [inner_free] at h1
  cases h1

-- sanity: <p,<p,q>> . <q,<q,p>> = q  (exceptional);  p . q = <p,q>  (free)
#eval op (node (atom 0) (node (atom 0) (atom 1))) (node (atom 1) (node (atom 1) (atom 0)))
#eval op (atom 0) (atom 1)

#print axioms C_functional
#print axioms S_iff
#print axioms C_iff
#print axioms op_spec
#print axioms spec_unique
#print axioms inner_never_exc
#print axioms E21714
#print axioms E21714_spec
#print axioms E21714_rel
