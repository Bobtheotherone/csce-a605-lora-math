/-!
# A term model for  x = (((y*y)*((x*x)*z))*y)*(x*w)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A8df30ae9a9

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

/-- rule 1:  (node (node (node X0 X0) (node (node X1 X1) X2)) X0) * (node X1 X3)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l (l a)))) ∧ b = (node (l (l (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node X1 X1) X2)) X0) ∧ b = (node X1 X3) :=
  ⟨(l (l (l a))), (l (l (r (l a)))), (r (r (l a))), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) (node (node X1 X1) X2)) X0) (node X1 X3) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node X2 X2) X3)) X1) (node (node (node X1 X1) (node (node X2 X2) X3)) X1)) X4)) X0) * X2  ->  (node (node (node X1 X1) (node (node X2 X2) X3)) X1) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (r (r (l (l (l (r (l a))))))))) (l (l (l (l (l (r (l a)))))))) (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (r (r (l (l (l (r (l a))))))))) (l (l (l (l (l (r (l a))))))))) (r (r (l a))))) (l (l (l a)))) ∧ b = (l (l (r (l (l (l (r (l a))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node X2 X2) X3)) X1) (node (node (node X1 X1) (node (node X2 X2) X3)) X1)) X4)) X0) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (l (l (l (r (l a))))))), (l (l (r (l (l (l (r (l a)))))))), (r (r (l (l (l (r (l a))))))), (r (r (l a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node X2 X2) X3)) X1) (node (node (node X1 X1) (node (node X2 X2) X3)) X1)) X4)) X0) X2 := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (r (r (l (l (l (r (l a))))))))) (l (l (l (l (l (r (l a)))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l (l (l (r (l a))))))) (l (l (l (l (l (r (l a)))))))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (r (r (l (l (l (r (l a))))))))) (l (l (l (l (l (r (l a)))))))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) (op (op v0 v0) v2)) v1) (op v0 v3)) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1004, p1005, p1006, p1007, p1008, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (node v1 v1) (op (op v0 v0) v2)) v1) (op v0 v3))
  have hn3 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1009, p1010, p1011, p1012, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, p1017, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (node v1 v1) (op (node v0 v0) v2)) v1) (op v0 v3))
  have hn5 : ¬ c1 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1018, p1019, p1020, p1021, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c2 (node v0 v0) v2 := by
    intro h
    obtain ⟨p1022, p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (op (op (node v1 v1) (node (node v0 v0) v2)) v1) (op v0 v3))
  have hn7 : ¬ c1 (node v1 v1) (node (node v0 v0) v2) := by
    intro h
    obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c2 (node v1 v1) (node (node v0 v0) v2) := by
    intro h
    obtain ⟨p1031, p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn7 hn8]
  show v0 = (op (op (node (node v1 v1) (node (node v0 v0) v2)) v1) (op v0 v3))
  have hn9 : ¬ c1 (node (node v1 v1) (node (node v0 v0) v2)) v1 := by
    intro h
    obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn10 : ¬ c2 (node (node v1 v1) (node (node v0 v0) v2)) v1 := by
    intro h
    obtain ⟨p1040, p1041, p1042, p1043, p1044, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn9 hn10]
  show v0 = (op (node (node (node v1 v1) (node (node v0 v0) v2)) v1) (op v0 v3))
  by_cases hm11 : c1 v0 v3
  · obtain ⟨p1045, p1046, p1047, p1048, ea11, eb11⟩ := c1_elim hm11
    have e11_0 : (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) = v0 := by grind
    subst e11_0
    have e11_1 : (node p1046 p1048) = v3 := by grind
    subst e11_1
    rw [op_c1 hm11]
    show (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) = (op (node (node (node v1 v1) (node (node (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045)) v2)) v1) p1046)
    have hn12 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045)) v2)) v1) p1046 := by
      intro h
      obtain ⟨p1053, p1054, p1055, p1056, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy13 : c2 (node (node (node v1 v1) (node (node (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045)) v2)) v1) p1046 := c2_intro v1 p1045 p1046 p1047 v2
    rw [op_c2 hn12 hy13]
    show (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045) = (node (node (node p1045 p1045) (node (node p1046 p1046) p1047)) p1045)
    rfl
  · by_cases hm14 : c2 v0 v3
    · obtain ⟨p1062, p1063, p1064, p1065, p1066, ea14, eb14⟩ := c2_elim hm14
      have e14_0 : (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) = v0 := by grind
      subst e14_0
      have e14_1 : v3 = p1064 := by grind
      subst e14_1
      rw [op_c2 hm11 hm14]
      show (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) = (op (node (node (node v1 v1) (node (node (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062)) v2)) v1) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063))
      have hn15 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062)) v2)) v1) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy16 : c2 (node (node (node v1 v1) (node (node (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062)) v2)) v1) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) := c2_intro v1 p1062 (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) p1066 v2
      rw [op_c2 hn15 hy16]
      show (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062) = (node (node (node p1062 p1062) (node (node (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063) (node (node (node p1063 p1063) (node (node v3 v3) p1065)) p1063)) p1066)) p1062)
      rfl
    · rw [op_free hm11 hm14]
      show v0 = (op (node (node (node v1 v1) (node (node v0 v0) v2)) v1) (node v0 v3))
      have hy17 : c1 (node (node (node v1 v1) (node (node v0 v0) v2)) v1) (node v0 v3) := c1_intro v1 v0 v2 v3
      rw [op_c1 hy17]
      show v0 = v0
      rfl

end MDLab.TermModel.A8df30ae9a9

#print axioms MDLab.TermModel.A8df30ae9a9.law
