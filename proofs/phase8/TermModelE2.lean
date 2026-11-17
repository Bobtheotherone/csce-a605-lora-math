/-!
# A term model for  x = (y*z)*(x*(z*(z*z)))   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for the ledger artifact  x = ((y*z)*w)*(x*(w*(w*w)))  (5 open entries, 3 of the hard
tier): that artifact is the instance y := y*z, z := w of the law above, which Vampire's saturation derives from it.
Write cube(t) = t*(t*t).  The saturated set, read as rules:
    S1   (Y*Z) * (X*cube(Z))                 ->  X
    S3   Y * (X*cube(Y*cube(Z)))             ->  X
Model: all binary trees; product = S1, else S3, else the node.  In  (y*z)*(x*cube(z))  the products inside
x*cube(z) never trigger a rule; y*z triggers none, S1 or S3; the outer product then triggers S1 (first case) or S3.
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E2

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

def cube (t : Tr) : Tr := node t (node t t)

/-- S1 applies to (a, b): a = Y*Z, b = X*cube(Z) -/
def c1 (a b : Tr) : Prop := a = node (l a) (r a) ∧ b = node (l b) (cube (r a))

/-- S3 applies to (a, b): b = X*cube(a*cube(Z)) -/
def c2 (a b : Tr) : Prop := b = node (l b) (cube (node a (cube (l (r (l (r b)))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance
instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

def op (a b : Tr) : Tr := if c1 a b then l b else if c2 a b then l b else node a b

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ Y Z X, a = node Y Z ∧ b = node X (cube Z) :=
  ⟨l a, r a, l b, h.1, h.2⟩

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X Z, b = node X (cube (node a (cube Z))) :=
  ⟨l b, l (r (l (r b))), h⟩

theorem c1_intro (Y Z X : Tr) : c1 (node Y Z) (node X (cube Z)) := by
  simp [c1, l, r]

theorem c2_intro (a X Z : Tr) : c2 a (node X (cube (node a (cube Z)))) := by
  simp [c2, l, r, cube]

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h : c1 a b) : op a b = l b := by
  simp [op, h]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = l b := by
  simp [op, h1, h2]

macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz, cube] at hsz; omega))

/-! ### the products inside x*cube(z) are free -/

theorem t1a (z : Tr) : ¬ c1 z z := by
  intro h
  obtain ⟨Y, Z, X, ea, eb⟩ := c1_elim h
  have e := ea.symm.trans eb
  have ⟨_, e2⟩ := Tr.node.inj e
  szc e2

theorem t1b (z : Tr) : ¬ c2 z z := by
  intro h
  obtain ⟨X, Z, eb⟩ := c2_elim h
  szc eb

theorem t2a (z : Tr) : ¬ c1 z (node z z) := by
  intro h
  obtain ⟨Y, Z, X, ea, eb⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have e2' : z = node Z (node Z Z) := e2
  have e := ea.symm.trans e2'
  have ⟨_, e4⟩ := Tr.node.inj e
  szc e4

theorem t2b (z : Tr) : ¬ c2 z (node z z) := by
  intro h
  obtain ⟨X, Z, eb⟩ := c2_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  szc e2

theorem t3a (x z : Tr) : ¬ c1 x (node z (node z z)) := by
  intro h
  obtain ⟨Y, Z, X, _, eb⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have e2' : node z z = node Z (node Z Z) := e2
  have ⟨e3, e4⟩ := Tr.node.inj e2'
  rw [← e3] at e4
  szc e4

theorem t3b (x z : Tr) : ¬ c2 x (node z (node z z)) := by
  intro h
  obtain ⟨X, Z, eb⟩ := c2_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have e2' : node z z = node (node x (cube Z)) (node (node x (cube Z)) (node x (cube Z))) := e2
  have ⟨e3, e4⟩ := Tr.node.inj e2'
  rw [← e3] at e4
  szc e4

/-! ### after y*z has triggered a rule with value X (then z = X*W): the outer product cannot trigger S1 -/

theorem g5a (X x W : Tr) : ¬ c1 X (node x (cube (node X W))) := by
  intro h
  obtain ⟨Y1, Z1, X1, ea, eb⟩ := c1_elim h
  have ⟨_, e2⟩ := Tr.node.inj eb
  have e2' : node (node X W) (node (node X W) (node X W)) = node Z1 (node Z1 Z1) := e2
  have ⟨e3, _⟩ := Tr.node.inj e2'
  rw [← e3] at ea
  szc ea

/-! ### the law -/

theorem law (x y z : Tr) : x = op (op y z) (op x (op z (op z z))) := by
  rw [op_free (t1a z) (t1b z), op_free (t2a z) (t2b z), op_free (t3a x z) (t3b x z)]
  by_cases h1 : c1 y z
  · obtain ⟨Y, Z, X, ey, ez⟩ := c1_elim h1
    subst ey ez
    have e5 : op (node Y Z) (node X (cube Z)) = X := by rw [op_c1 h1]; rfl
    rw [e5]
    show x = op X (node x (cube (node X (cube Z))))
    rw [op_c2 (g5a X x (cube Z)) (c2_intro X x Z)]
    rfl
  · by_cases h2 : c2 y z
    · obtain ⟨X, Zc, ez⟩ := c2_elim h2
      subst ez
      have e5 : op y (node X (cube (node y (cube Zc)))) = X := by rw [op_c2 h1 h2]; rfl
      rw [e5]
      show x = op X (node x (cube (node X (cube (node y (cube Zc))))))
      rw [op_c2 (g5a X x (cube (node y (cube Zc)))) (c2_intro X x (node y (cube Zc)))]
      rfl
    · rw [op_free h1 h2]
      show x = op (node y z) (node x (cube z))
      rw [op_c1 (c1_intro y z x)]
      rfl

/-- the statement in the shape of ALPS's `AustinGoal` for  x = (y*z)*(x*(z*(z*z))) -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f y z) (f x (f z (f z z))) :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E2

#print axioms MDLab.TermModel.E2.law
#print axioms MDLab.TermModel.E2.austin
