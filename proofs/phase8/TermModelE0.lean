/-!
# A term model for the artifact  x = (y*(x*x))*((y*z)*y)   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for the ledger artifact that covers 22 open entries (8 of the hard tier).  Vampire's
saturation of this law ends with two unit equations; read as rules they are
    R1   (Y*(X*X)) * ((Y*Z)*Y)              ->  X
    R2   ((Y*(Z*Z))*(X*X)) * (Z*(Y*(Z*Z)))  ->  X
The model: all binary trees over generators; the product applies R1, else R2, else builds the node.
Proof of the law: in  (y*(x*x)) * ((y*z)*y)  the products x*x and y*(x*x) never trigger a rule; y*z triggers none,
R1 or R2; in each of the three cases the next product is free and the outer product triggers R1 (first case) or R2
(the other two) and returns x.  Every "cannot trigger" is a tree equal to one of its proper subtrees.
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E0

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

/-- left and right child (a leaf is its own child) -/
def l : Tr → Tr
  | node a _ => a
  | t => t

def r : Tr → Tr
  | node _ b => b
  | t => t

/-- R1 applies to (a, b): a = Y*(X*X), b = (Y*Z)*Y -/
def c1 (a b : Tr) : Prop :=
  a = node (l a) (node (l (r a)) (l (r a))) ∧ b = node (node (l a) (r (l b))) (l a)

/-- R2 applies to (a, b): a = (Y*(Z*Z))*(X*X), b = Z*(Y*(Z*Z)) -/
def c2 (a b : Tr) : Prop :=
  a = node (node (l (l a)) (node (l b) (l b))) (node (l (r a)) (l (r a))) ∧
  b = node (l b) (node (l (l a)) (node (l b) (l b)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance
instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

/-- the product -/
def op (a b : Tr) : Tr := if c1 a b then l (r a) else if c2 a b then l (r a) else node a b

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ Y X Z, a = node Y (node X X) ∧ b = node (node Y Z) Y :=
  ⟨l a, l (r a), r (l b), h.1, h.2⟩

theorem c2_elim {a b : Tr} (h : c2 a b) :
    ∃ Y Z X, a = node (node Y (node Z Z)) (node X X) ∧ b = node Z (node Y (node Z Z)) :=
  ⟨l (l a), l b, l (r a), h.1, h.2⟩

theorem c1_intro (Y X Z : Tr) : c1 (node Y (node X X)) (node (node Y Z) Y) := by
  simp [c1, l, r]

theorem c2_intro (Y Z X : Tr) : c2 (node (node Y (node Z Z)) (node X X)) (node Z (node Y (node Z Z))) := by
  simp [c2, l, r]

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h : c1 a b) : op a b = l (r a) := by
  simp [op, h]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = l (r a) := by
  simp [op, h1, h2]

/-- a tree is not equal to a tree of another size -/
macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz] at hsz; omega))

/-! ### x*x and y*(x*x) are free -/

theorem p1a (x : Tr) : ¬ c1 x x := by
  intro h
  obtain ⟨Y, X, Z, ea, eb⟩ := c1_elim h
  have e := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  szc e1

theorem p1b (x : Tr) : ¬ c2 x x := by
  intro h
  obtain ⟨Y, Z, X, ea, eb⟩ := c2_elim h
  have e := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  szc e1

theorem p2a (x y : Tr) : ¬ c1 y (node x x) := by
  intro h
  obtain ⟨Y, X, Z, _, eb⟩ := c1_elim h
  have ⟨e1, e2⟩ := Tr.node.inj eb
  have e := e1.symm.trans e2
  szc e

theorem p2b (x y : Tr) : ¬ c2 y (node x x) := by
  intro h
  obtain ⟨Y, Z, X, _, eb⟩ := c2_elim h
  have ⟨e1, e2⟩ := Tr.node.inj eb
  have e := e1.symm.trans e2
  szc e

/-! ### case A: y*z is free -/

theorem p4Aa (y z : Tr) : ¬ c1 (node y z) y := by
  intro h
  obtain ⟨Y, X, Z, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  rw [← e1] at eb
  szc eb

theorem p4Ab (y z : Tr) : ¬ c2 (node y z) y := by
  intro h
  obtain ⟨Y, Z, X, ea, eb⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  rw [← e1] at eb
  szc eb

/-! ### case B: y*z triggers R1, with y = Y*(X*X) and value X -/

theorem p4Ba (Y X : Tr) : ¬ c1 X (node Y (node X X)) := by
  intro h
  obtain ⟨Y', X', Z', ea, eb⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  rw [← e2] at ea
  szc ea

theorem p4Bb (Y X : Tr) : ¬ c2 X (node Y (node X X)) := by
  intro h
  obtain ⟨Y', Z', X', ea, eb⟩ := c2_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have ⟨e3, _⟩ := Tr.node.inj e2
  rw [← e3] at ea
  szc ea

theorem p5Ba (Y X x : Tr) :
    ¬ c1 (node (node Y (node X X)) (node x x)) (node X (node Y (node X X))) := by
  intro h
  obtain ⟨Y1, X1, Z1, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj eb
  rw [← e1] at e2
  szc e2

/-! ### case C: y*z triggers R2, with y = (Y*(Z*Z))*(X*X) and value X -/

theorem p4Ca (Y Z X : Tr) : ¬ c1 X (node (node Y (node Z Z)) (node X X)) := by
  intro h
  obtain ⟨Y', X', Z', ea, eb⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  rw [← e2] at ea
  szc ea

theorem p4Cb (Y Z X : Tr) : ¬ c2 X (node (node Y (node Z Z)) (node X X)) := by
  intro h
  obtain ⟨Y', Z', X', ea, eb⟩ := c2_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have ⟨e3, _⟩ := Tr.node.inj e2
  rw [← e3] at ea
  szc ea

theorem p5Ca (Y Z X x : Tr) :
    ¬ c1 (node (node (node Y (node Z Z)) (node X X)) (node x x))
         (node X (node (node Y (node Z Z)) (node X X))) := by
  intro h
  obtain ⟨Y1, X1, Z1, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have ⟨e2, _⟩ := Tr.node.inj eb
  rw [← e1] at e2
  szc e2

/-! ### the law -/

theorem law (x y z : Tr) : x = op (op y (op x x)) (op (op y z) y) := by
  rw [op_free (p1a x) (p1b x), op_free (p2a x y) (p2b x y)]
  by_cases h1 : c1 y z
  · obtain ⟨Y, X, Z, ey, ez⟩ := c1_elim h1
    subst ey ez
    have e3 : op (node Y (node X X)) (node (node Y Z) Y) = X := by rw [op_c1 h1]; rfl
    rw [e3, op_free (p4Ba Y X) (p4Bb Y X), op_c2 (p5Ba Y X x) (c2_intro Y X x)]
    rfl
  · by_cases h2 : c2 y z
    · obtain ⟨Y, Z, X, ey, ez⟩ := c2_elim h2
      subst ey ez
      have e3 : op (node (node Y (node Z Z)) (node X X)) (node Z (node Y (node Z Z))) = X := by
        rw [op_c2 h1 h2]; rfl
      rw [e3, op_free (p4Ca Y Z X) (p4Cb Y Z X),
        op_c2 (p5Ca Y Z X x) (c2_intro (node Y (node Z Z)) X x)]
      rfl
    · rw [op_free h1 h2, op_free (p4Aa y z) (p4Ab y z), op_c1 (c1_intro y x z)]
      rfl

/-- the statement in the shape of ALPS's `AustinGoal` for the artifact  x = (y*(x*x))*((y*z)*y) -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f y (f x x)) (f (f y z) y) :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E0

#print axioms MDLab.TermModel.E0.law
#print axioms MDLab.TermModel.E0.austin
