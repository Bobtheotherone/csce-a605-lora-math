/-!
# A term model for  x = ((((y*y)*z)*((x*x)*x))*y)*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Af5f24ab2b7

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

/-- rule 1:  (node (node (node (node X0 X0) X1) (node (node X2 X2) X2)) X0) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (l (l (r (l a)))))) (l (l (l (l a))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) (node (node X2 X2) X2)) X0) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (l (l (r (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node X0 X0) X1) (node (node X2 X2) X2)) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X0) (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0))) * (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0))  ->  X0 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (node (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))))) ∧ b = (node (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0, a = (node (node (node X0 X0) X0) (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0))) ∧ b = (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) :=
  ⟨(l (l (l a))), h.1, h.2⟩

theorem c2_intro (X0 : Tr) : c2 (node (node (node X0 X0) X0) (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0))) (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (l a))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l a))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v2) (op (op v0 v0) v0)) v1) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (op (node v1 v1) v2) (op (op v0 v0) v0)) v1) v1)
  have hn3 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1007, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (node (node v1 v1) v2) (op (op v0 v0) v0)) v1) v1)
  have hn5 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1008, p1009, p1010, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1011, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (op (op (node (node v1 v1) v2) (op (node v0 v0) v0)) v1) v1)
  have hn7 : ¬ c1 (node v0 v0) v0 := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c2 (node v0 v0) v0 := by
    intro h
    obtain ⟨p1015, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn7 hn8]
  show v0 = (op (op (op (node (node v1 v1) v2) (node (node v0 v0) v0)) v1) v1)
  by_cases hm9 : c1 (node (node v1 v1) v2) (node (node v0 v0) v0)
  · obtain ⟨p1016, p1017, p1018, ea9, eb9⟩ := c1_elim hm9
    have e9_0 : (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) = v1 := by grind
    subst e9_0
    have e9_1 : (node (node v0 v0) v0) = v2 := by grind
    subst e9_1
    have e9_2 : (node (node v0 v0) v0) = p1016 := by grind
    subst e9_2
    have e9_3 : (node (node v0 v0) v0) = p1017 := by grind
    subst e9_3
    have e9_4 : (node (node v0 v0) v0) = p1018 := by grind
    subst e9_4
    rw [op_c1 hm9]
    show v0 = (op (op (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))
    have hn10 : ¬ c1 (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
      intro h
      obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn11 : ¬ c2 (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
      intro h
      obtain ⟨p1025, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn10 hn11]
    show v0 = (op (node (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))
    have hn12 : ¬ c1 (node (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
      intro h
      obtain ⟨p1026, p1027, p1028, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy13 : c2 (node (node (node v0 v0) v0) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := c2_intro v0
    rw [op_c2 hn12 hy13]
    show v0 = v0
    rfl
  · have hn14 : ¬ c2 (node (node v1 v1) v2) (node (node v0 v0) v0) := by
      intro h
      obtain ⟨p1030, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hm9 hn14]
    show v0 = (op (op (node (node (node v1 v1) v2) (node (node v0 v0) v0)) v1) v1)
    have hn15 : ¬ c1 (node (node (node v1 v1) v2) (node (node v0 v0) v0)) v1 := by
      intro h
      obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn16 : ¬ c2 (node (node (node v1 v1) v2) (node (node v0 v0) v0)) v1 := by
      intro h
      obtain ⟨p1034, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn15 hn16]
    show v0 = (op (node (node (node (node v1 v1) v2) (node (node v0 v0) v0)) v1) v1)
    have hy17 : c1 (node (node (node (node v1 v1) v2) (node (node v0 v0) v0)) v1) v1 := c1_intro v1 v2 v0
    rw [op_c1 hy17]
    show v0 = v0
    rfl

end MDLab.TermModel.Af5f24ab2b7

#print axioms MDLab.TermModel.Af5f24ab2b7.law
