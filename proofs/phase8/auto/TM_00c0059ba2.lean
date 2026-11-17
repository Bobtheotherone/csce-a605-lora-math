/-!
# A term model for  x = (((((y*y)*z)*x)*y)*(y*y))*y  (1 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A00c0059ba2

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

/-- rule 1:  (node (node (node (node (node X0 X0) X1) X2) X0) (node X0 X0)) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) (r (l (l a)))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X1) X2) X0) (node X0 X0)) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (r (l (l (l a)))), (r (l (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node (node X0 X0) X1) X2) X0) (node X0 X0)) X0 := by
  simp [c1, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l (l a))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) : op a b = node a b := by
  simp [op, h1]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l (l a))) := by
  simp [op, h1]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op (op v1 v1) v2) v0) v1) (op v1 v1)) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1]
  show v0 = (op (op (op (op (op (node v1 v1) v2) v0) v1) (node v1 v1)) v1)
  have hn2 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn2]
  show v0 = (op (op (op (op (node (node v1 v1) v2) v0) v1) (node v1 v1)) v1)
  have hn3 : ¬ c1 (node (node v1 v1) v2) v0 := by
    intro h
    obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3]
  show v0 = (op (op (op (node (node (node v1 v1) v2) v0) v1) (node v1 v1)) v1)
  have hn4 : ¬ c1 (node (node (node v1 v1) v2) v0) v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4]
  show v0 = (op (op (node (node (node (node v1 v1) v2) v0) v1) (node v1 v1)) v1)
  have hn5 : ¬ c1 (node (node (node (node v1 v1) v2) v0) v1) (node v1 v1) := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5]
  show v0 = (op (node (node (node (node (node v1 v1) v2) v0) v1) (node v1 v1)) v1)
  have hy6 : c1 (node (node (node (node (node v1 v1) v2) v0) v1) (node v1 v1)) v1 := c1_intro v1 v2 v0
  rw [op_c1 hy6]
  show v0 = v0
  rfl

end MDLab.TermModel.A00c0059ba2

#print axioms MDLab.TermModel.A00c0059ba2.law
