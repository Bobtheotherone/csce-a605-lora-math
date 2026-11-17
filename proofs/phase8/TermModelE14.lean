/-!
# A term model for  x = (((y*y)*y)*x)*((y*y)*z)   (lab phase 8, 2026-11-17)

Kernel replay of part (B) for five open entries found by the automatic ledger of 2026-11-17 05:13 (H0736, H1165,
H1530, H1606, O0457): each is an instance, or the mirror image of an instance, of the law above.  The law is a rule
of the completed systems of  x = (((y*y)*y)*x)*((y*y)*((z*w)*u))  (written by the adapter, generator round 2) and of
x = (((y*y)*y)*x)*((z*z)*((w*u)*u))  (written by the random-edit control, round 0).
Write sq(t) = t*t and cb(t) = (t*t)*t.  The completed system (exact completion, p8/kb9.py), read as rules:
    A1   (cb(X)*Y) * (sq(X)*Z)        ->  Y
    A2   (cb(X)*Y) * (sq(cb(X))*Z)    ->  Y
Model: all binary trees; product = A1, else A2, else the node.  In  (cb(y)*x)*(sq(y)*z):  y*y never triggers a rule;
(y*y)*y triggers A1 exactly when y = cb(X), with value y.  If y is not of that form everything inside is free and the
outer product is A1.  If y = cb(X): y*x is free; (y*y)*z is free (then the outer product is A2) or has the value y
(then the outer product is (cb(X)*x)*cb(X), which is A1 because cb(X) = sq(X)*X).
Core Lean 4, no imports.
-/

namespace MDLab.TermModel.E14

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

def sq (t : Tr) : Tr := node t t

def cb (t : Tr) : Tr := node (node t t) t

/-- A1 applies to (a, b): a = cb(X)*Y, b = sq(X)*Z -/
def c1 (a b : Tr) : Prop := a = node (cb (l (l (l a)))) (r a) ∧ b = node (sq (l (l (l a)))) (r b)

/-- A2 applies to (a, b): a = cb(X)*Y, b = sq(cb(X))*Z -/
def c2 (a b : Tr) : Prop := a = node (cb (l (l (l a)))) (r a) ∧ b = node (sq (cb (l (l (l a))))) (r b)

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance
instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

def op (a b : Tr) : Tr := if c1 a b then r a else if c2 a b then r a else node a b

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X Y Z, a = node (cb X) Y ∧ b = node (sq X) Z :=
  ⟨l (l (l a)), r a, r b, h.1, h.2⟩

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X Y Z, a = node (cb X) Y ∧ b = node (sq (cb X)) Z :=
  ⟨l (l (l a)), r a, r b, h.1, h.2⟩

theorem c1_intro (X Y Z : Tr) : c1 (node (cb X) Y) (node (sq X) Z) := by
  simp [c1, l, r, cb]

theorem c2_intro (X Y Z : Tr) : c2 (node (cb X) Y) (node (sq (cb X)) Z) := by
  simp [c2, l, r, cb]

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h : c1 a b) : op a b = r a := by
  simp [op, h]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = r a := by
  simp [op, h1, h2]

macro "szc " e:term : tactic =>
  `(tactic| (have hsz := congrArg sz $e; simp only [sz, sq, cb] at hsz; omega))

/-! ### y*y is free -/

theorem f1a (y : Tr) : ¬ c1 y y := by
  intro h
  obtain ⟨X, Y, Z, ea, eb⟩ := c1_elim h
  have e : node (cb X) Y = node (sq X) Z := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  szc e1

theorem f1b (y : Tr) : ¬ c2 y y := by
  intro h
  obtain ⟨X, Y, Z, ea, eb⟩ := c2_elim h
  have e : node (cb X) Y = node (sq (cb X)) Z := ea.symm.trans eb
  have ⟨e1, _⟩ := Tr.node.inj e
  szc e1

/-! ### (y*y)*y never triggers A2 -/

theorem f2b (y : Tr) : ¬ c2 (node y y) y := by
  intro h
  obtain ⟨X, Y, Z, ea, eb⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have hs1 := congrArg sz e1
  have hs2 := congrArg sz eb
  simp only [sz, sq, cb] at hs1 hs2
  omega

/-! ### cb(X)*x is free -/

theorem g4a (X x : Tr) : ¬ c1 (cb X) x := by
  intro h
  obtain ⟨X', Y', Z', ea, _⟩ := c1_elim h
  have ea' : node (node X X) X = node (node (node X' X') X') Y' := ea
  have ⟨e1, _⟩ := Tr.node.inj ea'
  have ⟨e1a, e1b⟩ := Tr.node.inj e1
  rw [← e1b] at e1a
  szc e1a

theorem g4b (X x : Tr) : ¬ c2 (cb X) x := by
  intro h
  obtain ⟨X', Y', Z', ea, _⟩ := c2_elim h
  have ea' : node (node X X) X = node (node (node X' X') X') Y' := ea
  have ⟨e1, _⟩ := Tr.node.inj ea'
  have ⟨e1a, e1b⟩ := Tr.node.inj e1
  rw [← e1b] at e1a
  szc e1a

/-! ### the outer product when y = cb(X) and (y*y)*z is free: A1 does not apply -/

theorem g6 (X x z : Tr) : ¬ c1 (node (cb X) x) (node (node (cb X) (cb X)) z) := by
  intro h
  obtain ⟨X', Y', Z', ea, eb⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  have e1' : node (node X X) X = node (node X' X') X' := e1
  have ⟨_, e1b⟩ := Tr.node.inj e1'
  have ⟨e2, _⟩ := Tr.node.inj eb
  have e2' : node (cb X) (cb X) = node X' X' := e2
  have ⟨e2a, _⟩ := Tr.node.inj e2'
  have e3 : cb X = X := e2a.trans e1b.symm
  szc e3

/-! ### when (y*y)*y is free, y is not of the form cb(X), and (y*y)*z is free -/

theorem hB1 {y : Tr} (hA : ¬ c1 (node y y) y) (z : Tr) : ¬ c1 (node y y) z := by
  intro h
  obtain ⟨X', Y', Z', ea, _⟩ := c1_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  subst e1
  exact hA (c1_intro X' (cb X') X')

theorem hB2 {y : Tr} (hA : ¬ c1 (node y y) y) (z : Tr) : ¬ c2 (node y y) z := by
  intro h
  obtain ⟨X', Y', Z', ea, _⟩ := c2_elim h
  have ⟨e1, _⟩ := Tr.node.inj ea
  subst e1
  exact hA (c1_intro X' (cb X') X')

/-! ### the law -/

theorem law (x y z : Tr) : x = op (op (op (op y y) y) x) (op (op y y) z) := by
  rw [op_free (f1a y) (f1b y)]
  by_cases hA : c1 (node y y) y
  · obtain ⟨X, Y, Z, ea, _⟩ := c1_elim hA
    have ⟨e1, _⟩ := Tr.node.inj ea
    subst e1
    have e3 : op (node (cb X) (cb X)) (cb X) = cb X := by rw [op_c1 hA]; rfl
    rw [e3, op_free (g4a X x) (g4b X x)]
    have h5 : c1 (node (cb X) x) (cb X) := c1_intro X x X
    by_cases h1 : c1 (node (cb X) (cb X)) z
    · rw [op_c1 h1]
      show x = op (node (cb X) x) (cb X)
      rw [op_c1 h5]
      rfl
    · by_cases h2 : c2 (node (cb X) (cb X)) z
      · rw [op_c2 h1 h2]
        show x = op (node (cb X) x) (cb X)
        rw [op_c1 h5]
        rfl
      · rw [op_free h1 h2]
        have h6 : c2 (node (cb X) x) (node (node (cb X) (cb X)) z) := c2_intro X x z
        rw [op_c2 (g6 X x z) h6]
        rfl
  · rw [op_free hA (f2b y)]
    show x = op (op (cb y) x) (op (node y y) z)
    rw [op_free (g4a y x) (g4b y x), op_free (hB1 hA z) (hB2 hA z)]
    have h7 : c1 (node (cb y) x) (node (node y y) z) := c1_intro y x z
    rw [op_c1 h7]
    rfl

/-- the statement in the shape of ALPS's `AustinGoal` for  x = (((y*y)*y)*x)*((y*y)*z) -/
theorem austin :
    ∃ (M : Type) (f : M → M → M), (∃ a b : M, a ≠ b) ∧
      ∀ x y z : M, x = f (f (f (f y y) y) x) (f (f y y) z) :=
  ⟨Tr, op, ⟨leaf 0, leaf 1, by decide⟩, law⟩

end MDLab.TermModel.E14

#print axioms MDLab.TermModel.E14.law
#print axioms MDLab.TermModel.E14.austin
