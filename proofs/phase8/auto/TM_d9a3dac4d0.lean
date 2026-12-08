/-!
# A term model for  x = (y*y)*(x*(((z*x)*(y*y))*y))  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ad9a3dac4d0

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

/-- rule 1:  (node X0 X0) * (node X1 (node (node (node X2 X1) (node X0 X0)) X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (l a)) ∧ b = (node (l b) (node (node (node (l (l (l (r b)))) (l b)) (node (l a) (l a))) (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X0) ∧ b = (node X1 (node (node (node X2 X1) (node X0 X0)) X0)) :=
  ⟨(l a), (l b), (l (l (l (r b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X0) (node X1 (node (node (node X2 X1) (node X0 X0)) X0)) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 X0) * (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X1 (node X0 X0)) X0))  ->  (node X1 (node (node X2 (node X3 X3)) X3)) -/
def c2 (a b : Tr) : Prop := a = (node (l a) (l a)) ∧ b = (node (node (l (l b)) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (node (node (l (l b)) (node (l a) (l a))) (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 X0) ∧ b = (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X1 (node X0 X0)) X0)) :=
  ⟨(l a), (l (l b)), (l (l (r (l b)))), (l (r (l (r (l b))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 X0) (node (node X1 (node (node X2 (node X3 X3)) X3)) (node (node X1 (node X0 X0)) X0)) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (node (l (l b)) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l b)) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v1) (op v0 (op (op (op v2 v0) (op v1 v1)) v1))) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (node v1 v1) (op v0 (op (op (op v2 v0) (node v1 v1)) v1)))
  by_cases hm3 : c1 v2 v0
  · obtain ⟨p1007, p1008, p1009, ea3, eb3⟩ := c1_elim hm3
    have e3_0 : (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = v0 := by grind
    subst e3_0
    have e3_1 : (node p1007 p1007) = v2 := by grind
    subst e3_1
    rw [op_c1 hm3]
    show (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = (op (node v1 v1) (op (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (op (op p1008 (node v1 v1)) v1)))
    have hn4 : ¬ c1 p1008 (node v1 v1) := by
      intro h
      obtain ⟨p1013, p1014, p1015, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c2 p1008 (node v1 v1) := by
      intro h
      obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn4 hn5]
    show (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = (op (node v1 v1) (op (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (op (node p1008 (node v1 v1)) v1)))
    have hn6 : ¬ c1 (node p1008 (node v1 v1)) v1 := by
      intro h
      obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node p1008 (node v1 v1)) v1 := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7]
    show (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = (op (node v1 v1) (op (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1)))
    have hn8 : ¬ c1 (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1) := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9]
    show (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = (op (node v1 v1) (node (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1)))
    have hn10 : ¬ c1 (node v1 v1) (node (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1)) := by
      intro h
      obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy11 : c2 (node v1 v1) (node (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) (node (node p1008 (node v1 v1)) v1)) := c2_intro v1 p1008 (node p1009 p1008) p1007
    rw [op_c2 hn10 hy11]
    show (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007)) = (node p1008 (node (node (node p1009 p1008) (node p1007 p1007)) p1007))
    rfl
  · by_cases hm12 : c2 v2 v0
    · obtain ⟨p1041, p1042, p1043, p1044, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = v0 := by grind
      subst e12_0
      have e12_1 : (node p1041 p1041) = v2 := by grind
      subst e12_1
      rw [op_c2 hm3 hm12]
      show (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = (op (node v1 v1) (op (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (op (op (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)))
      have hn13 : ¬ c1 (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1) := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14]
      show (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = (op (node v1 v1) (op (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (op (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)))
      have hn15 : ¬ c1 (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16]
      show (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = (op (node v1 v1) (op (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)))
      have hn17 : ¬ c1 (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c2 (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn17 hn18]
      show (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = (op (node v1 v1) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)))
      have hn19 : ¬ c1 (node v1 v1) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)) := by
        intro h
        obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy20 : c2 (node v1 v1) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) (node (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node v1 v1)) v1)) := c2_intro v1 (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) p1042 p1041
      rw [op_c2 hn19 hy20]
      show (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041)) = (node (node p1042 (node (node p1043 (node p1044 p1044)) p1044)) (node (node p1042 (node p1041 p1041)) p1041))
      rfl
    · rw [op_free hm3 hm12]
      show v0 = (op (node v1 v1) (op v0 (op (op (node v2 v0) (node v1 v1)) v1)))
      have hn21 : ¬ c1 (node v2 v0) (node v1 v1) := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 (node v2 v0) (node v1 v1) := by
        intro h
        obtain ⟨p1083, p1084, p1085, p1086, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22]
      show v0 = (op (node v1 v1) (op v0 (op (node (node v2 v0) (node v1 v1)) v1)))
      have hn23 : ¬ c1 (node (node v2 v0) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node v2 v0) (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1090, p1091, p1092, p1093, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24]
      show v0 = (op (node v1 v1) (op v0 (node (node (node v2 v0) (node v1 v1)) v1)))
      have hn25 : ¬ c1 v0 (node (node (node v2 v0) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 v0 (node (node (node v2 v0) (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn25 hn26]
      show v0 = (op (node v1 v1) (node v0 (node (node (node v2 v0) (node v1 v1)) v1)))
      have hy27 : c1 (node v1 v1) (node v0 (node (node (node v2 v0) (node v1 v1)) v1)) := c1_intro v1 v0 v2
      rw [op_c1 hy27]
      show v0 = v0
      rfl

end MDLab.TermModel.Ad9a3dac4d0

#print axioms MDLab.TermModel.Ad9a3dac4d0.law
