/-!
# A term model for the artifact  x = ((((y*y)*y)*y)*x)*(y*z)   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for a ledger artifact (5 open entries, 3 of the hard tier).  Write q(t) = ((t*t)*t)*t.
Vampire's saturated set, read as rules:
    R1   (q(Y)*X) * (Y*Z)        ->  X
    R2   (q(q(Y)*Z)*X) * Z       ->  X
Model: all binary trees; product = R1, else R2, else the node.  In  (q(y)*x)*(y*z)  the products inside q(y) and
q(y)*x never trigger a rule; y*z triggers none, R1 or R2; the outer product then triggers R1 (first case) or R2.
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E1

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

def q (t : Tr) : Tr := node (node (node t t) t) t

/-- R1 applies to (a, b): a = q(Y)*X, b = Y*Z -/
def c1 (a b : Tr) : Prop := a = node (q (l b)) (r a) ∧ b = node (l b) (r b)

/-- R2 applies to (a, b): a = q(q(Y)*b)*X -/
def c2 (a b : Tr) : Prop := a = node (q (node (q (r (l (r (l a))))) b)) (r a)

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance
instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

def op (a b : Tr) : Tr := if c1 a b then r a else if c2 a b then r a else node a b

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ Y X Z, a = node (q Y) X ∧ b = node Y Z :=
  ⟨l b, r a, r b, h.1, h.2⟩

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ Y X, a = node (q (node (q Y) b)) X :=
  ⟨r (l (r (l a))), r a, h⟩

theorem c1_intro (Y X Z : Tr) : c1 (node (q Y) X) (node Y Z) := by
  simp [c1, l, r]

theorem c2_intro (Y X b : Tr) : c2 (node (q (node (q Y) b)) X) b := by
  simp [c2, l, r, q]

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h : c1 a b) : op a b = r a := by
  simp [op, h]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = r a := by
  simp [op, h1, h2]

macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz, q] at hsz; omega))

/-! ### the products inside q(y), and q(y)*x, are free -/

theorem a1a (y : Tr) : ¬ c1 y y := by
  intro h
  obtain ⟨Y, X, Z, ea, eb⟩ := c1_elim h
  have e := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  szc e1

theorem a1b (y : Tr) : ¬ c2 y y := by
  intro h
  obtain ⟨Y, X, ea⟩ := c2_elim h
  szc ea

theorem a2a (y : Tr) : ¬ c1 (node y y) y := by
  intro h
  obtain ⟨Y, X, Z, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e := e1.symm.trans eb
  have e' : node (node (node Y Y) Y) Y = node Y Z := e
  have ⟨e2, _⟩ := Tr.node.inj e'
  szc e2

theorem a2b (y : Tr) : ¬ c2 (node y y) y := by
  intro h
  obtain ⟨Y, X, ea⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  szc e1

theorem a3a (y : Tr) : ¬ c1 (node (node y y) y) y := by
  intro h
  obtain ⟨Y, X, Z, ea, _⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e1' : node y y = node (node (node Y Y) Y) Y := e1
  have ⟨e2, e3⟩ := Tr.node.inj e1'
  rw [← e3] at e2
  szc e2

theorem a3b (y : Tr) : ¬ c2 (node (node y y) y) y := by
  intro h
  obtain ⟨Y, X, ea⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e1' : node y y = node (node (node (node (q Y) y) (node (q Y) y)) (node (q Y) y)) (node (q Y) y) := e1
  have ⟨_, e3⟩ := Tr.node.inj e1'
  szc e3

theorem a4a (x y : Tr) : ¬ c1 (node (node (node y y) y) y) x := by
  intro h
  obtain ⟨Y, X, Z, ea, _⟩ := c1_elim h
  have ea' : node (node (node y y) y) y = node (node (node (node Y Y) Y) Y) X := ea
  have ⟨e1, _⟩ := Tr.node.inj ea'
  have ⟨e2, e3⟩ := Tr.node.inj e1
  have ⟨e4, _⟩ := Tr.node.inj e2
  rw [← e3] at e4
  szc e4

theorem a4b (x y : Tr) : ¬ c2 (node (node (node y y) y) y) x := by
  intro h
  obtain ⟨Y, X, ea⟩ := c2_elim h
  have ea' : node (node (node y y) y) y
      = node (node (node (node (node (q Y) x) (node (q Y) x)) (node (q Y) x)) (node (q Y) x)) X := ea
  have ⟨e1, _⟩ := Tr.node.inj ea'
  have ⟨e2, e3⟩ := Tr.node.inj e1
  have ⟨e4, _⟩ := Tr.node.inj e2
  rw [← e3] at e4
  szc e4

/-! ### y*z triggers R1 (y = q(Y)*X) or R2 (y = q(q(Y)*z)*X): the outer product then triggers R2 -/

theorem b5a (Y X x : Tr) : ¬ c1 (node (q (node (q Y) X)) x) X := by
  intro h
  obtain ⟨Y1, X1, Z1, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e1' : node (node (node (node (q Y) X) (node (q Y) X)) (node (q Y) X)) (node (q Y) X)
      = node (node (node Y1 Y1) Y1) Y1 := e1
  have ⟨_, e2⟩ := Tr.node.inj e1'
  rw [← e2] at eb
  szc eb

theorem c5a (Y X x z : Tr) : ¬ c1 (node (q (node (q (node (q Y) z)) X)) x) X := by
  intro h
  obtain ⟨Y1, X1, Z1, ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e1' : node (node (node (node (q (node (q Y) z)) X) (node (q (node (q Y) z)) X)) (node (q (node (q Y) z)) X))
      (node (q (node (q Y) z)) X) = node (node (node Y1 Y1) Y1) Y1 := e1
  have ⟨_, e2⟩ := Tr.node.inj e1'
  rw [← e2] at eb
  szc eb

/-! ### the law -/

theorem law (x y z : Tr) : x = op (op (op (op (op y y) y) y) x) (op y z) := by
  rw [op_free (a1a y) (a1b y), op_free (a2a y) (a2b y), op_free (a3a y) (a3b y),
    op_free (a4a x y) (a4b x y)]
  by_cases h1 : c1 y z
  · obtain ⟨Y, X, Z, ey, ez⟩ := c1_elim h1
    subst ey ez
    have e5 : op (node (q Y) X) (node Y Z) = X := by rw [op_c1 h1]; rfl
    rw [e5]
    show x = op (node (q (node (q Y) X)) x) X
    rw [op_c2 (b5a Y X x) (c2_intro Y x X)]
    rfl
  · by_cases h2 : c2 y z
    · obtain ⟨Y, X, ey⟩ := c2_elim h2
      subst ey
      have e5 : op (node (q (node (q Y) z)) X) z = X := by rw [op_c2 h1 h2]; rfl
      rw [e5]
      show x = op (node (q (node (q (node (q Y) z)) X)) x) X
      rw [op_c2 (c5a Y X x z) (c2_intro (node (q Y) z) x X)]
      rfl
    · rw [op_free h1 h2]
      show x = op (node (q y) x) (node y z)
      rw [op_c1 (c1_intro y x z)]
      rfl

/-- the statement in the shape of ALPS's `AustinGoal` for the artifact  x = ((((y*y)*y)*y)*x)*(y*z) -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f (f (f (f y y) y) y) x) (f y z) :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E1

#print axioms MDLab.TermModel.E1.law
#print axioms MDLab.TermModel.E1.austin
