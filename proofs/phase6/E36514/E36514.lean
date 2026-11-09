/-!
# E36514 : x = (((y*x)*y)*(x*z))*y  holds in the "trace-tree magma"

Core Lean 4 only (no Mathlib).  Carrier: finite binary trees over Nat-labelled atoms.
`S` / `C` are the LEAST fixed point (mutual inductive predicates) of
  S(a,b,o)  iff  o = <a,b>  or  C(a,b,o)
  C(a,b,o)  iff  a = <<w,y>,u>, b = y, o = x, S(y,x,w), S(x,z,u)   (some x y z w u)
`prod` is a terminating recursive decision procedure (well-founded on the size of the
left argument) with `prod a b = some o ↔ C a b o`;  `a * b := o` if `prod a b = some o`,
otherwise the free pair `<a,b>`.
-/

inductive Tree where
  | atom : Nat → Tree
  | node : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree
def size : Tree → Nat
  | atom _ => 1
  | node l r => l.size + r.size + 1
end Tree

open Tree

@[simp] theorem size_atom (n : Nat) : (atom n).size = 1 := rfl
@[simp] theorem size_node (l r : Tree) : (node l r).size = l.size + r.size + 1 := rfl

mutual
  /-- `S a b o` : "a*b = o" is a (free or exceptional) fact. -/
  inductive S : Tree → Tree → Tree → Prop where
    | free (a b : Tree) : S a b (node a b)
    | exc {a b o : Tree} : C a b o → S a b o
  /-- `C a b o` : exceptional fact. -/
  inductive C : Tree → Tree → Tree → Prop where
    | mk {x y z w u : Tree} : S y x w → S x z u → C (node (node w y) u) y x
end

/-! ## Basic inversion and size lemmas -/

theorem S_inv {a b o : Tree} (h : S a b o) : o = node a b ∨ C a b o := by
  cases h with
  | free => exact Or.inl rfl
  | exc hc => exact Or.inr hc

theorem C_inv {a b o : Tree} (h : C a b o) :
    ∃ w u z, a = node (node w b) u ∧ S b o w ∧ S o z u := by
  cases h with
  | mk h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩

/-- In an exceptional fact the output and the right argument are smaller than the left one. -/
theorem C_lt {a b o : Tree} (h : C a b o) : o.size < a.size ∧ b.size < a.size := by
  obtain ⟨w, u, z, rfl, h1, -⟩ := C_inv h
  rcases S_inv h1 with rfl | h3
  · simp only [size_node]; omega
  · obtain ⟨w', u', z', rfl, -, -⟩ := C_inv h3
    simp only [size_node]; omega

theorem S_out_lt {y x w : Tree} (h : S y x w) : x.size < w.size ∨ x.size < y.size := by
  rcases S_inv h with e | c
  · left; rw [e]; simp only [size_node]; omega
  · right; exact (C_lt c).2

/-! ## (1) Functionality -/

/-- Given `y` and `w`, there is at most one `x` with `S y x w`. -/
theorem S_right_unique {b o1 o2 w : Tree} (h1 : S b o1 w) (h2 : S b o2 w) : o1 = o2 := by
  rcases S_inv h1 with rfl | c1
  · rcases S_inv h2 with e | c2
    · exact (Tree.node.inj e).2
    · have := (C_lt c2).1
      simp only [size_node] at this
      omega
  · rcases S_inv h2 with rfl | c2
    · have := (C_lt c1).1
      simp only [size_node] at this
      omega
    · obtain ⟨W1, U1, Z1, e1, -, -⟩ := C_inv c1
      obtain ⟨W2, U2, Z2, e2, -, -⟩ := C_inv c2
      exact (Tree.node.inj (Tree.node.inj (e1.symm.trans e2)).1).2

theorem C_functional {a b o1 o2 : Tree} (h1 : C a b o1) (h2 : C a b o2) : o1 = o2 := by
  obtain ⟨w1, u1, z1, e1, s1, -⟩ := C_inv h1
  obtain ⟨w2, u2, z2, e2, s2, -⟩ := C_inv h2
  have hw : w1 = w2 := (Tree.node.inj (Tree.node.inj (e1.symm.trans e2)).1).1
  subst hw
  exact S_right_unique s1 s2

/-! ## (2) Decision procedure, by well-founded recursion on the size of the left argument -/

/-- free candidate: `w = <y,q>` gives `q` -/
def candFree (y : Tree) : Tree → Option Tree
  | atom _ => none
  | node p q => if p = y then some q else none

/-- exceptional candidate: `C y x w` forces `y = <<W,x>,U>`; check with the oracle `f`. -/
def candExc (f : Tree → Tree → Option Tree) (w : Tree) : Tree → Option Tree
  | atom _ => none
  | node (atom _) _ => none
  | node (node W x) U => if f (node (node W x) U) x = some w then some x else none

def orElse' : Option Tree → Option Tree → Option Tree
  | some q, _ => some q
  | none, r => r

/-- the unique `x` (if any) with `S y x w` -/
def cand (f : Tree → Tree → Option Tree) (w y : Tree) : Option Tree :=
  orElse' (candFree y w) (candExc f w y)

/-- `u = <x,_>` -/
def exFree (x : Tree) : Tree → Bool
  | atom _ => false
  | node p _ => decide (p = x)

/-- `C x z u` forces `x = <<W,z>,U>`; check with the oracle. -/
def exExc (f : Tree → Tree → Option Tree) (u : Tree) : Tree → Bool
  | atom _ => false
  | node (atom _) _ => false
  | node (node W z) U => decide (f (node (node W z) U) z = some u)

/-- decides `∃ z, S x z u` -/
def exS (f : Tree → Tree → Option Tree) (x u : Tree) : Bool := exFree x u || exExc f u x

def finish (f : Tree → Tree → Option Tree) (u : Tree) : Option Tree → Option Tree
  | none => none
  | some x => if exS f x u = true then some x else none

/-- one unfolding of the definition of `C`, using oracle `f` for smaller left arguments -/
def step (f : Tree → Tree → Option Tree) : Tree → Tree → Option Tree
  | atom _, _ => none
  | node (atom _) _, _ => none
  | node (node w y) u, b => if y = b then finish f u (cand f w y) else none

/-- the decision procedure: `prod a b = some o ↔ C a b o` -/
def prod (a b : Tree) : Option Tree :=
  step (fun a' b' => if h : a'.size < a.size then prod a' b' else none) a b
termination_by a.size

theorem candFree_some {y w q : Tree} : candFree y w = some q ↔ w = node y q := by
  cases w with
  | atom n => simp [candFree]
  | node p r =>
    simp only [candFree]
    by_cases h : p = y
    · subst h; simp
    · simp [h]

theorem candExc_some {f : Tree → Tree → Option Tree} {w y x : Tree}
    (hf : ∀ b o, f y b = some o ↔ C y b o) : candExc f w y = some x ↔ C y x w := by
  cases y with
  | atom n =>
    simp only [candExc]
    constructor
    · intro h; cases h
    · intro hc; obtain ⟨_, _, _, e, -, -⟩ := C_inv hc; cases e
  | node l U =>
    cases l with
    | atom n =>
      simp only [candExc]
      constructor
      · intro h; cases h
      · intro hc; obtain ⟨_, _, _, e, -, -⟩ := C_inv hc; cases e
    | node W x' =>
      simp only [candExc]
      constructor
      · intro h
        by_cases hx : f (node (node W x') U) x' = some w
        · rw [if_pos hx] at h
          have hxx : x' = x := Option.some.inj h
          subst hxx
          exact (hf _ w).1 hx
        · rw [if_neg hx] at h; cases h
      · intro hc
        obtain ⟨_, _, _, e, -, -⟩ := C_inv hc
        have hx : x' = x := (Tree.node.inj (Tree.node.inj e).1).2
        subst hx
        rw [if_pos ((hf x' w).2 hc)]

theorem cand_spec {f : Tree → Tree → Option Tree} {w y x : Tree}
    (hf : ∀ b o, f y b = some o ↔ C y b o) : cand f w y = some x ↔ S y x w := by
  unfold cand
  constructor
  · intro h
    cases hc : candFree y w with
    | some q =>
      rw [hc] at h
      simp only [orElse', Option.some.injEq] at h
      subst h
      rw [candFree_some] at hc
      rw [hc]
      exact S.free y q
    | none =>
      rw [hc] at h
      simp only [orElse'] at h
      exact S.exc ((candExc_some hf).1 h)
  · intro hS
    rcases S_inv hS with e | c
    · have hq : candFree y w = some x := candFree_some.2 e
      simp only [hq, orElse']
    · have hnone : candFree y w = none := by
        cases hq : candFree y w with
        | none => rfl
        | some q =>
          exfalso
          have e := candFree_some.1 hq
          have := (C_lt c).1
          rw [e] at this
          simp only [size_node] at this
          omega
      rw [hnone]
      simp only [orElse']
      exact (candExc_some hf).2 c

theorem exS_spec {f : Tree → Tree → Option Tree} {x u : Tree}
    (hf : ∀ b o, f x b = some o ↔ C x b o) : exS f x u = true ↔ ∃ z, S x z u := by
  unfold exS
  rw [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · cases u with
      | atom n => simp [exFree] at h
      | node p z =>
        simp only [exFree, decide_eq_true_eq] at h
        subst h
        exact ⟨z, S.free _ z⟩
    · cases x with
      | atom n => simp [exExc] at h
      | node l U =>
        cases l with
        | atom n => simp [exExc] at h
        | node W z =>
          simp only [exExc, decide_eq_true_eq] at h
          exact ⟨z, S.exc ((hf z u).1 h)⟩
  · rintro ⟨z, hS⟩
    rcases S_inv hS with e | c
    · left
      rw [e]
      simp [exFree]
    · right
      obtain ⟨W, U, Z, e, -, -⟩ := C_inv c
      have h := (hf z u).2 c
      rw [e] at h ⊢
      simp only [exExc, decide_eq_true_eq]
      exact h

theorem step_spec {f : Tree → Tree → Option Tree} {a b o : Tree}
    (hf : ∀ a' b' o', a'.size < a.size → (f a' b' = some o' ↔ C a' b' o')) :
    step f a b = some o ↔ C a b o := by
  cases a with
  | atom n =>
    simp only [step]
    constructor
    · intro h; cases h
    · intro hc; obtain ⟨_, _, _, e, -, -⟩ := C_inv hc; cases e
  | node l u =>
    cases l with
    | atom n =>
      simp only [step]
      constructor
      · intro h; cases h
      · intro hc
        obtain ⟨_, _, _, e, -, -⟩ := C_inv hc
        cases (Tree.node.inj e).1
    | node w y =>
      simp only [step]
      have hfy : ∀ b' o', f y b' = some o' ↔ C y b' o' :=
        fun b' o' => hf y b' o' (by simp only [size_node]; omega)
      by_cases hyb : y = b
      · subst hyb
        rw [if_pos rfl]
        constructor
        · intro h
          cases hc : cand f w y with
          | none =>
            rw [hc] at h
            simp only [finish] at h
            cases h
          | some x =>
            rw [hc] at h
            simp only [finish] at h
            by_cases hex : exS f x u = true
            · rw [if_pos hex] at h
              have hxo : x = o := Option.some.inj h
              rw [hxo] at hc hex
              have hS1 : S y o w := (cand_spec hfy).1 hc
              have hx : o.size < (node (node w y) u).size := by
                rcases S_out_lt hS1 with h' | h' <;> simp only [size_node] <;> omega
              have hfx : ∀ b' o', f o b' = some o' ↔ C o b' o' :=
                fun b' o' => hf o b' o' hx
              obtain ⟨z, hS2⟩ := (exS_spec hfx).1 hex
              exact C.mk hS1 hS2
            · rw [if_neg hex] at h
              cases h
        · intro hC
          have hlt := (C_lt hC).1
          obtain ⟨w', u', z, e, hS1, hS2⟩ := C_inv hC
          have hw : w = w' := (Tree.node.inj (Tree.node.inj e).1).1
          have hu : u = u' := (Tree.node.inj e).2
          subst hw; subst hu
          have hc : cand f w y = some o := (cand_spec hfy).2 hS1
          rw [hc]
          simp only [finish]
          have hfo : ∀ b' o', f o b' = some o' ↔ C o b' o' := fun b' o' => hf o b' o' hlt
          have hex : exS f o u = true := (exS_spec hfo).2 ⟨z, hS2⟩
          rw [if_pos hex]
      · rw [if_neg hyb]
        constructor
        · intro h; cases h
        · intro hC
          obtain ⟨_, _, _, e, -, -⟩ := C_inv hC
          exact absurd (Tree.node.inj (Tree.node.inj e).1).2 hyb

theorem prod_spec : ∀ (n : Nat) (a b o : Tree), a.size < n → (prod a b = some o ↔ C a b o)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, b, o, h => by
    rw [prod]
    apply step_spec
    intro a' b' o' ha'
    simp only [dif_pos ha']
    exact prod_spec n a' b' o' (by omega)

/-- decidable recursive characterization of the least fixed point -/
theorem prod_iff (a b o : Tree) : prod a b = some o ↔ C a b o :=
  prod_spec (a.size + 1) a b o (Nat.lt_succ_self _)

instance decC (a b o : Tree) : Decidable (C a b o) := decidable_of_iff _ (prod_iff a b o)

/-! ## The operation -/

def op (a b : Tree) : Tree :=
  match prod a b with
  | some o => o
  | none => node a b

instance : Mul Tree := ⟨op⟩

theorem op_of_C {a b o : Tree} (h : C a b o) : op a b = o := by
  unfold op
  rw [(prod_iff a b o).2 h]

theorem op_free {a b : Tree} (h : ∀ o, ¬ C a b o) : op a b = node a b := by
  unfold op
  cases hp : prod a b with
  | none => rfl
  | some o => exact absurd ((prod_iff a b o).1 hp) (h o)

/-- `op` is exactly the operation of the claim: the unique `C`-output if there is one,
otherwise the free pair. -/
theorem op_spec (a b : Tree) :
    (∃ o, C a b o ∧ op a b = o) ∨ ((∀ o, ¬ C a b o) ∧ op a b = node a b) := by
  by_cases h : ∃ o, C a b o
  · obtain ⟨o, ho⟩ := h
    exact Or.inl ⟨o, ho, op_of_C ho⟩
  · have h' : ∀ o, ¬ C a b o := fun o ho => h ⟨o, ho⟩
    exact Or.inr ⟨h', op_free h'⟩

theorem S_op (a b : Tree) : S a b (op a b) := by
  unfold op
  cases hp : prod a b with
  | none => exact S.free a b
  | some o => exact S.exc ((prod_iff a b o).1 hp)

/-! ## (3) The law -/

/-- `(y*x)*y` is never exceptional. -/
theorem no_C_wy {x y w o : Tree} (hS : S y x w) (hc : C w y o) : False := by
  obtain ⟨W, U, Z, hw, -, -⟩ := C_inv hc
  rcases S_inv hS with e | c
  · rw [hw] at e
    have := congrArg Tree.size (Tree.node.inj e).1
    simp only [size_node] at this
    omega
  · have h1 := (C_lt c).1
    rw [hw] at h1
    simp only [size_node] at h1
    omega

/-- `((y*x)*y)*(x*z)` is never exceptional. -/
theorem no_C_vu {x y z w u o : Tree} (hS1 : S y x w) (hS2 : S x z u)
    (hc : C (node w y) u o) : False := by
  obtain ⟨W, U, Z, he, s1, s2⟩ := C_inv hc
  have hw : w = node W u := (Tree.node.inj he).1
  have hy : y = U := (Tree.node.inj he).2
  rw [← hy] at s2
  have ho : o.size < w.size := by
    rw [hw]
    rcases S_inv s1 with e | c
    · rw [e]; simp only [size_node]; omega
    · have := (C_lt c).2; simp only [size_node]; omega
  rcases S_inv hS1 with e | c
  · have hux : u = x := by rw [hw] at e; exact (Tree.node.inj e).2
    rw [hux] at hS2
    rcases S_inv hS2 with e2 | c2
    · have := congrArg Tree.size e2; simp only [size_node] at this; omega
    · have := (C_lt c2).1; omega
  · have hlt := (C_lt c).1
    obtain ⟨W6, U6, Z6, hy6, s6, -⟩ := C_inv c
    rcases S_inv s2 with e3 | c3
    · have ho' : node W6 x = o := by rw [hy6] at e3; exact (Tree.node.inj e3).1
      have hsz := congrArg Tree.size ho'
      simp only [size_node] at hsz
      rcases S_inv s6 with e4 | c4
      · rw [e4] at hsz; simp only [size_node] at hsz; omega
      · have := (C_lt c4).2
        omega
    · have := (C_lt c3).1
      omega

theorem law (x y z : Tree) : op (op (op (op y x) y) (op x z)) y = x := by
  have h1 : S y x (op y x) := S_op y x
  have h2 : S x z (op x z) := S_op x z
  have hv : op (op y x) y = node (op y x) y := op_free (fun _ hc => no_C_wy h1 hc)
  rw [hv]
  have ht : op (node (op y x) y) (op x z) = node (node (op y x) y) (op x z) :=
    op_free (fun _ hc => no_C_vu h1 h2 hc)
  rw [ht]
  exact op_of_C (C.mk h1 h2)

/-- Equation E36514 in the stated form. -/
theorem E36514 : ∀ x y z : Tree, x = (((y * x) * y) * (x * z)) * y :=
  fun x y z => (law x y z).symm

/-! ## Sanity evaluation (compiled code; not used in any proof) -/
def tA := atom 0
def tB := atom 1
def tY := (node (node (node tA tB) tA) (node tB tA))   -- tY * tB = ... ; tY * tA exceptional
#eval op tY tA                      -- expect atom 1  (exceptional)
#eval op (op (op (op tY tA) tY) (op tA tB)) tY   -- expect atom 0

#print axioms C_functional
#print axioms prod_iff
#print axioms E36514
