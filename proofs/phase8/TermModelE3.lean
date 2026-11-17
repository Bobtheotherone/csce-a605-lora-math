/-!
# A term model for the artifact  x = (y*(x*x))*(((y*z)*(y*w))*y)   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for a ledger artifact (5 open entries, 4 of the hard tier).  Vampire's saturated set, read
as rules; every rule has the shape  (A*(X*X)) * (B*A) -> X:
    R1   B = (A*Z)*(A*W)
    R2   B = Z*Z            and  A = Y*(Z*Z)
    R3   B = Z*(A*W)        and  A = Y*(Z*Z)
    R4   B = (A*W)*Z        and  A = Y*(Z*Z)
(the fifth saturated equation is an instance of R2).  Model: all binary trees; the product applies a rule when one
fits, else builds the node.  In the law, x*x and y*(x*x) never trigger a rule; y*z and y*w each may or may not; in
each of the four cases the next two products are free and the outer product triggers R1, R3, R4 or R2.
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E3

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

def l : Tr → Tr
  | node a _ => a
  | t => t

def r : Tr → Tr
  | node _ b => b
  | t => t

def g1 (A B : Tr) : Prop := B = node (node A (r (l B))) (node A (r (r B)))
def g2 (A B : Tr) : Prop := B = node (l B) (l B) ∧ A = node (l A) (node (l B) (l B))
def g3 (A B : Tr) : Prop := B = node (l B) (node A (r (r B))) ∧ A = node (l A) (node (l B) (l B))
def g4 (A B : Tr) : Prop := B = node (node A (r (l B))) (r B) ∧ A = node (l A) (node (r B) (r B))
def good (A B : Tr) : Prop := g1 A B ∨ g2 A B ∨ g3 A B ∨ g4 A B

/-- some rule applies to (a, b): a = A*(X*X), b = B*A, and (A, B) fits R1, R2, R3 or R4 -/
def fire (a b : Tr) : Prop :=
  a = node (l a) (node (l (r a)) (l (r a))) ∧ b = node (l b) (l a) ∧ good (l a) (l b)

instance (A B : Tr) : Decidable (good A B) := by unfold good g1 g2 g3 g4; exact inferInstance
instance (a b : Tr) : Decidable (fire a b) := by unfold fire; exact inferInstance

def op (a b : Tr) : Tr := if fire a b then l (r a) else node a b

theorem g1_elim {A B : Tr} (h : g1 A B) : ∃ Z W, B = node (node A Z) (node A W) := ⟨_, _, h⟩
theorem g2_elim {A B : Tr} (h : g2 A B) : ∃ Y Z, B = node Z Z ∧ A = node Y (node Z Z) := ⟨_, _, h.1, h.2⟩
theorem g3_elim {A B : Tr} (h : g3 A B) : ∃ Y Z W, B = node Z (node A W) ∧ A = node Y (node Z Z) :=
  ⟨_, _, _, h.1, h.2⟩
theorem g4_elim {A B : Tr} (h : g4 A B) : ∃ Y Z W, B = node (node A W) Z ∧ A = node Y (node Z Z) :=
  ⟨_, _, _, h.1, h.2⟩

theorem fire_elim {a b : Tr} (h : fire a b) : ∃ A X B, a = node A (node X X) ∧ b = node B A ∧ good A B :=
  ⟨l a, l (r a), l b, h.1, h.2.1, h.2.2⟩

theorem fire_g1 (A X Z W : Tr) : fire (node A (node X X)) (node (node (node A Z) (node A W)) A) := by
  refine ⟨by simp [l, r], by simp [l, r], Or.inl ?_⟩
  simp [g1, l, r]

theorem fire_g2 (Y Z X : Tr) :
    fire (node (node Y (node Z Z)) (node X X)) (node (node Z Z) (node Y (node Z Z))) := by
  refine ⟨by simp [l, r], by simp [l, r], Or.inr (Or.inl ?_)⟩
  simp [g2, l, r]

theorem fire_g3 (Y Z X W : Tr) :
    fire (node (node Y (node Z Z)) (node X X))
         (node (node Z (node (node Y (node Z Z)) W)) (node Y (node Z Z))) := by
  refine ⟨by simp [l, r], by simp [l, r], Or.inr (Or.inr (Or.inl ?_))⟩
  simp [g3, l, r]

theorem fire_g4 (Y Z X W : Tr) :
    fire (node (node Y (node Z Z)) (node X X))
         (node (node (node (node Y (node Z Z)) W) Z) (node Y (node Z Z))) := by
  refine ⟨by simp [l, r], by simp [l, r], Or.inr (Or.inr (Or.inr ?_))⟩
  simp [g4, l, r]

theorem op_free {a b : Tr} (h : ¬ fire a b) : op a b = node a b := by
  simp [op, h]

theorem op_fire {a b : Tr} (h : fire a b) : op a b = l (r a) := by
  simp [op, h]

macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz] at hsz; omega))

/-! ### no rule fits a pair (A, A) -/

theorem good_irrefl (A : Tr) : ¬ good A A := by
  intro h
  rcases h with h | h | h | h
  · obtain ⟨Z, W, e⟩ := g1_elim h
    szc e
  · obtain ⟨Y, Z, e1, e2⟩ := g2_elim h
    have e := e1.symm.trans e2
    have ⟨_, e3⟩ := Tr.node.inj e
    szc e3
  · obtain ⟨Y, Z, W, e1, _⟩ := g3_elim h
    szc e1
  · obtain ⟨Y, Z, W, e1, _⟩ := g4_elim h
    szc e1

theorem fire_self (t : Tr) : ¬ fire t t := by
  intro h
  obtain ⟨A, X, B, ea, eb, hg⟩ := fire_elim h
  have e := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  rw [← e1] at hg
  exact good_irrefl A hg

theorem p2 (x y : Tr) : ¬ fire y (node x x) := by
  intro h
  obtain ⟨A, X, B, _, eb, hg⟩ := fire_elim h
  have ⟨e1, e2⟩ := Tr.node.inj eb
  rw [← e1, ← e2] at hg
  exact good_irrefl x hg

/-! ### neither y*z nor y*w triggers a rule -/

theorem nnp5 (y z w : Tr) : ¬ fire (node y z) (node y w) := by
  intro h
  obtain ⟨A, X, B, ea, eb, hg⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  have ⟨eb1, _⟩ := Tr.node.inj eb
  rw [← ea1, ← eb1] at hg
  exact good_irrefl y hg

theorem nnp6 (y z w : Tr) : ¬ fire (node (node y z) (node y w)) y := by
  intro h
  obtain ⟨A, X, B, ea, eb, _⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  rw [← ea1] at eb
  szc eb

/-! ### y*z triggers a rule (y = A'*(X'*X'), value X'), y*w does not -/

theorem fnp5 (y w A' X' : Tr) (ey : y = node A' (node X' X')) : ¬ fire X' (node y w) := by
  intro h
  obtain ⟨A, X, B, ea, eb, hg⟩ := fire_elim h
  have ⟨eb1, eb2⟩ := Tr.node.inj eb
  rw [← eb1, ← eb2] at hg
  rw [← eb2] at ea
  rcases hg with hg | hg | hg | hg
  · obtain ⟨Z, W, e1⟩ := g1_elim hg
    have e := ey.symm.trans e1
    have ⟨_, e2⟩ := Tr.node.inj e
    have ⟨e3, _⟩ := Tr.node.inj e2
    rw [e3] at ea
    szc ea
  · obtain ⟨Y, Z, e1, e2⟩ := g2_elim hg
    have h1 := congrArg sz ey
    have h2 := congrArg sz ea
    have h3 := congrArg sz e1
    have h4 := congrArg sz e2
    simp only [sz] at h1 h2 h3 h4
    omega
  · obtain ⟨Y, Z, W, e1, _⟩ := g3_elim hg
    have e := ey.symm.trans e1
    have ⟨_, e2⟩ := Tr.node.inj e
    have ⟨e3, _⟩ := Tr.node.inj e2
    rw [e3] at ea
    szc ea
  · obtain ⟨Y, Z, W, e1, e2⟩ := g4_elim hg
    have e := ey.symm.trans e1
    have ⟨_, e3⟩ := Tr.node.inj e
    have h2 := congrArg sz ea
    have h4 := congrArg sz e2
    have h5 := congrArg sz e3
    simp only [sz] at h2 h4 h5
    omega

theorem fnp6 (y w A' X' : Tr) (ey : y = node A' (node X' X')) : ¬ fire (node X' (node y w)) y := by
  intro h
  obtain ⟨A, X, B, ea, eb, _⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  rw [← ea1] at eb
  have e := ey.symm.trans eb
  have ⟨_, e2⟩ := Tr.node.inj e
  szc e2

theorem fnp7 (x y w A' X' : Tr) (ey : y = node A' (node X' X')) :
    fire (node y (node x x)) (node (node X' (node y w)) y) := by
  subst ey
  exact fire_g3 A' X' x w

/-! ### y*w triggers a rule, y*z does not -/

theorem nfp5 (y z A' X' : Tr) (ey : y = node A' (node X' X')) : ¬ fire (node y z) X' := by
  intro h
  obtain ⟨A, X, B, ea, eb, _⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  rw [← ea1] at eb
  have h1 := congrArg sz ey
  have h2 := congrArg sz eb
  simp only [sz] at h1 h2
  omega

theorem nfp6 (y z X' : Tr) : ¬ fire (node (node y z) X') y := by
  intro h
  obtain ⟨A, X, B, ea, eb, _⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  rw [← ea1] at eb
  szc eb

theorem nfp7 (x y z A' X' : Tr) (ey : y = node A' (node X' X')) :
    fire (node y (node x x)) (node (node (node y z) X') y) := by
  subst ey
  exact fire_g4 A' X' x z

/-! ### both trigger a rule -/

theorem ffp6 (y A' X' : Tr) (ey : y = node A' (node X' X')) : ¬ fire (node X' X') y := by
  intro h
  obtain ⟨A, X, B, ea, eb, _⟩ := fire_elim h
  have ⟨ea1, _⟩ := Tr.node.inj ea
  rw [← ea1] at eb
  have e := ey.symm.trans eb
  have ⟨_, e2⟩ := Tr.node.inj e
  szc e2

theorem ffp7 (x y A' X' : Tr) (ey : y = node A' (node X' X')) :
    fire (node y (node x x)) (node (node X' X') y) := by
  subst ey
  exact fire_g2 A' X' x

/-! ### the law -/

theorem law (x y z w : Tr) : x = op (op y (op x x)) (op (op (op y z) (op y w)) y) := by
  rw [op_free (fire_self x), op_free (p2 x y)]
  by_cases hz : fire y z
  · obtain ⟨A', X', B', ey, _, _⟩ := fire_elim hz
    have ez : op y z = X' := by rw [op_fire hz, ey]; rfl
    by_cases hw : fire y w
    · have ew : op y w = X' := by rw [op_fire hw, ey]; rfl
      rw [ez, ew, op_free (fire_self X'), op_free (ffp6 y A' X' ey), op_fire (ffp7 x y A' X' ey)]
      rfl
    · rw [ez, op_free hw, op_free (fnp5 y w A' X' ey), op_free (fnp6 y w A' X' ey),
        op_fire (fnp7 x y w A' X' ey)]
      rfl
  · by_cases hw : fire y w
    · obtain ⟨A', X', B', ey, _, _⟩ := fire_elim hw
      have ew : op y w = X' := by rw [op_fire hw, ey]; rfl
      rw [op_free hz, ew, op_free (nfp5 y z A' X' ey), op_free (nfp6 y z X'),
        op_fire (nfp7 x y z A' X' ey)]
      rfl
    · rw [op_free hz, op_free hw, op_free (nnp5 y z w), op_free (nnp6 y z w),
        op_fire (fire_g1 y x z w)]
      rfl

/-- the statement in the shape of ALPS's `AustinGoal` for the artifact  x = (y*(x*x))*(((y*z)*(y*w))*y) -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z w : M, x = f (f y (f x x)) (f (f (f y z) (f y w)) y) :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E3

#print axioms MDLab.TermModel.E3.law
#print axioms MDLab.TermModel.E3.austin
