/-!
# A term model for  x = y*((x*(z*(x*x)))*((y*y)*y))  (1 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A625513cbbd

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

/-- rule 1:  X0 * (node (node X1 (node X2 (node X1 X1))) (node (node X0 X0) X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node (node (l (l b)) (node (l (r (l b))) (node (l (l b)) (l (l b))))) (node (node a a) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 (node X2 (node X1 X1))) (node (node X0 X0) X0)) :=
  ⟨a, (l (l b)), (l (r (l b))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node (node X1 (node X2 (node X1 X1))) (node (node X0 X0) X0)) := by
  simp [c1, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) : op a b = node a b := by
  simp [op, h1]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l b)) := by
  simp [op, h1]

theorem law (v0 v1 v2 : Tr) : v0 = (op v1 (op (op v0 (op v2 (op v0 v0))) (op (op v1 v1) v1))) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1]
  show v0 = (op v1 (op (op v0 (op v2 (node v0 v0))) (op (op v1 v1) v1)))
  have hn2 : ¬ c1 v2 (node v0 v0) := by
    intro h
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn2]
  show v0 = (op v1 (op (op v0 (node v2 (node v0 v0))) (op (op v1 v1) v1)))
  have hn3 : ¬ c1 v0 (node v2 (node v0 v0)) := by
    intro h
    obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3]
  show v0 = (op v1 (op (node v0 (node v2 (node v0 v0))) (op (op v1 v1) v1)))
  have hn4 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4]
  show v0 = (op v1 (op (node v0 (node v2 (node v0 v0))) (op (node v1 v1) v1)))
  have hn5 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5]
  show v0 = (op v1 (op (node v0 (node v2 (node v0 v0))) (node (node v1 v1) v1)))
  have hn6 : ¬ c1 (node v0 (node v2 (node v0 v0))) (node (node v1 v1) v1) := by
    intro h
    obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn6]
  show v0 = (op v1 (node (node v0 (node v2 (node v0 v0))) (node (node v1 v1) v1)))
  have hy7 : c1 v1 (node (node v0 (node v2 (node v0 v0))) (node (node v1 v1) v1)) := c1_intro v1 v0 v2
  rw [op_c1 hy7]
  show v0 = v0
  rfl

end MDLab.TermModel.A625513cbbd

#print axioms MDLab.TermModel.A625513cbbd.law
