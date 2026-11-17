/-!
# A term model for  x = (((y*((x*x)*z))*y)*x)*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ac50e029c97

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

/-- rule 1:  (node (node (node X0 (node (node X1 X1) X2)) X0) X1) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (r (r (l (l a)))))) (l (l (l a)))) (l (l (r (l (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node (node X1 X1) X2)) X0) X1) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (r (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 (node (node X1 X1) X2)) X0) X1) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0)) X1) * (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0)  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (r (l (l (l (r (l a))))))) (node (node (l (l a)) (l (l a))) (r (r (l (l (r (l a)))))))) (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (r (l (l (l (r (l a)))))))) (l (l a)))) (l (l (l (l (l (r (l a)))))))) ∧ b = (node (node (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (r (l (l (l (r (l a))))))) (node (node (l (l a)) (l (l a))) (r (r (l (l (r (l a)))))))) (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (r (l (l (l (r (l a)))))))) (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0)) X1) ∧ b = (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0) :=
  ⟨(l (l a)), (l (l (l (l (l (r (l a))))))), (r (l (l (l (r (l a)))))), (r (r (l (l (r (l a)))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0)) X1) (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) X0) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l (l a))))) else if c2 a b then (l (l (l (l (l (r (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r (l (l a))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (l (r (l a))))))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 (op (op v0 v0) v2)) v1) v0) v1) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (op v1 (op (node v0 v0) v2)) v1) v0) v1)
  have hn3 : ¬ c1 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c2 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (op v1 (node (node v0 v0) v2)) v1) v0) v1)
  by_cases hm5 : c1 v1 (node (node v0 v0) v2)
  · obtain ⟨p1014, p1015, p1016, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015) = v1 := by grind
    subst e5_0
    have e5_1 : (node (node v0 v0) v2) = p1014 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0) (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015))
    have hn6 : ¬ c1 p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015) := by
      intro h
      obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn7 : ¬ c2 p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn6 hn7]
    show v0 = (op (op (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0) (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015))
    have hn8 : ¬ c1 (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0 := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c2 (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0 := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn8 hn9]
    show v0 = (op (node (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0) (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015))
    have hn10 : ¬ c1 (node (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0) (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015) := by
      intro h
      obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy11 : c2 (node (node p1015 (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015)) v0) (node (node (node (node (node v0 v0) v2) (node (node p1015 p1015) p1016)) (node (node v0 v0) v2)) p1015) := c2_intro p1015 v0 v2 p1016
    rw [op_c2 hn10 hy11]
    show v0 = v0
    rfl
  · have hn12 : ¬ c2 v1 (node (node v0 v0) v2) := by
      intro h
      obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hm5 hn12]
    show v0 = (op (op (op (node v1 (node (node v0 v0) v2)) v1) v0) v1)
    have hn13 : ¬ c1 (node v1 (node (node v0 v0) v2)) v1 := by
      intro h
      obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn14 : ¬ c2 (node v1 (node (node v0 v0) v2)) v1 := by
      intro h
      obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn13 hn14]
    show v0 = (op (op (node (node v1 (node (node v0 v0) v2)) v1) v0) v1)
    have hn15 : ¬ c1 (node (node v1 (node (node v0 v0) v2)) v1) v0 := by
      intro h
      obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn16 : ¬ c2 (node (node v1 (node (node v0 v0) v2)) v1) v0 := by
      intro h
      obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn15 hn16]
    show v0 = (op (node (node (node v1 (node (node v0 v0) v2)) v1) v0) v1)
    have hy17 : c1 (node (node (node v1 (node (node v0 v0) v2)) v1) v0) v1 := c1_intro v1 v0 v2
    rw [op_c1 hy17]
    show v0 = v0
    rfl

end MDLab.TermModel.Ac50e029c97

#print axioms MDLab.TermModel.Ac50e029c97.law
