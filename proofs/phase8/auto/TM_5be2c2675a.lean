/-!
# A term model for  x = (((y*((z*z)*y))*((x*y)*x))*y)*y  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A5be2c2675a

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

/-- rule 1:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) * X0  ->  (node (node (node X0 (node (node X4 X4) X0)) X5) X0) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (r (l (l (r (l a))))), (l (l (r (l (l (r (r (l a)))))))), (r (l (r (r (l a))))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 X4 X5 : Tr) : c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) * X0  ->  (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (l (r (l a))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (r (l a))), (l (l (r (l (l (r (r (l a)))))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) * X0  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (l (l (r (l a)))) (l (l (l a)))) (l (l (r (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))) else if c2 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))) else if c3 a b then (l (l (r (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 (op (op v2 v2) v1)) (op (op v0 v1) v0)) v1) v1) := by
  have hn1 : ¬ c1 v2 v2 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v2 v2 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v2 v2 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (op v1 (op (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  have hn4 : ¬ c1 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, p1017, p1018, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c2 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c3 (node v2 v2) v1 := by
    intro h
    obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (op (op v1 (node (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  have hn7 : ¬ c1 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1026, p1027, p1028, p1029, p1030, p1031, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c2 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c3 v1 (node (node v2 v2) v1) := by
    intro h
    obtain ⟨p1036, p1037, p1038, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn7 hn8 hn9]
  show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (op (op v0 v1) v0)) v1) v1)
  by_cases hm10 : c1 v0 v1
  · obtain ⟨p1039, p1040, p1041, p1042, p1043, p1044, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = v0 := by grind
    subst e10_0
    have e10_1 : v1 = p1039 := by grind
    subst e10_1
    rw [op_c1 hm10]
    show (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1) v1)
    have hn11 : ¬ c1 (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) := by
      intro h
      obtain ⟨p1051, p1052, p1053, p1054, p1055, p1056, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c2 (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) := by
      intro h
      obtain ⟨p1057, p1058, p1059, p1060, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c3 (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) := by
      intro h
      obtain ⟨p1061, p1062, p1063, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn11 hn12 hn13]
    show (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1) v1)
    have hn14 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1)) := by
      intro h
      obtain ⟨p1064, p1065, p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1)) := by
      intro h
      obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1)) := by
      intro h
      obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16]
    show (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1) v1)
    have hn17 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1077, p1078, p1079, p1080, p1081, p1082, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn18 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1083, p1084, p1085, p1086, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1 := by
      intro h
      obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn17 hn18 hn19]
    show (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1) v1)
    have hy20 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1) (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1))) v1) v1 := c1_intro v1 v2 p1043 p1044 p1040 (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))
    rw [op_c1 hy20]
    show (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1) = (node (node (node v1 (node (node p1040 p1040) v1)) (node (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) (node (node (node v1 (node (node p1043 p1043) v1)) p1044) v1))) v1)
    rfl
  · by_cases hm21 : c2 v0 v1
    · obtain ⟨p1096, p1097, p1098, p1099, ea21, eb21⟩ := c2_elim hm21
      have e21_0 : (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = v0 := by grind
      subst e21_0
      have e21_1 : v1 = p1096 := by grind
      subst e21_1
      rw [op_c2 hm10 hm21]
      show (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1) v1)
      have hn22 : ¬ c1 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) := by
        intro h
        obtain ⟨p1110, p1111, p1112, p1113, p1114, p1115, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c2 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) := by
        intro h
        obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c3 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) := by
        intro h
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn22 hn23 hn24]
      show (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1) v1)
      have hn25 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1)) := by
        intro h
        obtain ⟨p1123, p1124, p1125, p1126, p1127, p1128, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1)) := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1)) := by
        intro h
        obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn25 hn26 hn27]
      show (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1) v1)
      have hn28 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1136, p1137, p1138, p1139, p1140, p1141, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn29 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1 := by
        intro h
        obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn28 hn29 hn30]
      show (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1) v1)
      have hy31 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1) (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1))) v1) v1 := c1_intro v1 v2 p1099 (node (node p1098 v1) p1098) p1097 (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))
      rw [op_c1 hy31]
      show (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1) = (node (node (node v1 (node (node p1097 p1097) v1)) (node p1098 (node (node (node v1 (node (node p1099 p1099) v1)) (node (node p1098 v1) p1098)) v1))) v1)
      rfl
    · by_cases hm32 : c3 v0 v1
      · obtain ⟨p1155, p1156, p1157, ea32, eb32⟩ := c3_elim hm32
        have e32_0 : (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = v0 := by grind
        subst e32_0
        have e32_1 : v1 = p1155 := by grind
        subst e32_1
        rw [op_c3 hm10 hm21 hm32]
        show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (op p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1)
        have hn33 : ¬ c1 p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) := by
          intro h
          obtain ⟨p1171, p1172, p1173, p1174, p1175, p1176, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c2 p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) := by
          intro h
          obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c3 p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) := by
          intro h
          obtain ⟨p1181, p1182, p1183, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn33 hn34 hn35]
        show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = (op (op (op (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1)
        have hn36 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1)) := by
          intro h
          obtain ⟨p1184, p1185, p1186, p1187, p1188, p1189, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1)) := by
          intro h
          obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1)) := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn36 hn37 hn38]
        show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = (op (op (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1)
        have hn39 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1 := by
          intro h
          obtain ⟨p1197, p1198, p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1 := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1 := by
          intro h
          obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn39 hn40 hn41]
        show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = (op (node (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1)
        by_cases hm42 : c1 (node (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1
        · obtain ⟨p1210, p1211, p1212, p1213, p1214, p1215, ea42, eb42⟩ := c1_elim hm42
          have e42_0 : (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1) = p1157 := by grind
          subst e42_0
          have e42_1 : v1 = p1210 := by grind
          subst e42_1
          have e42_2 : v2 = p1211 := by grind
          subst e42_2
          have e42_3 : p1156 = p1214 := by grind
          subst e42_3
          have e42_4 : (node (node (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1) v1) (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1)) = p1215 := by grind
          subst e42_4
          rw [op_c1 hm42]
          show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1) v1) (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1))) v1) = (node (node (node v1 (node (node p1156 p1156) v1)) (node (node (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1) v1) (node (node (node v1 (node (node p1212 p1212) v1)) p1213) v1))) v1)
          rfl
        · have hy43 : c2 (node (node (node v1 (node (node v2 v2) v1)) (node p1157 (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1))) v1) v1 := c2_intro v1 v2 p1157 p1156
          rw [op_c2 hm42 hy43]
          show (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1) = (node (node (node v1 (node (node p1156 p1156) v1)) (node (node p1157 v1) p1157)) v1)
          rfl
      · rw [op_free hm10 hm21 hm32]
        show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (op (node v0 v1) v0)) v1) v1)
        have hn44 : ¬ c1 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1236, p1237, p1238, p1239, p1240, p1241, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c2 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1242, p1243, p1244, p1245, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c3 (node v0 v1) v0 := by
          intro h
          obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn44 hn45 hn46]
        show v0 = (op (op (op (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn47 : ¬ c1 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1249, p1250, p1251, p1252, p1253, p1254, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1255, p1256, p1257, p1258, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0) := by
          intro h
          obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49]
        show v0 = (op (op (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn50 : ¬ c1 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1262, p1263, p1264, p1265, p1266, p1267, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c2 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c3 (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1 := by
          intro h
          obtain ⟨p1272, p1273, p1274, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn50 hn51 hn52]
        show v0 = (op (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1)
        have hn53 : ¬ c1 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1275, p1276, p1277, p1278, p1279, p1280, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c2 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := by
          intro h
          obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy55 : c3 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) v1 := c3_intro v1 v2 v0
        rw [op_c3 hn53 hn54 hy55]
        show v0 = v0
        rfl

end MDLab.TermModel.A5be2c2675a

#print axioms MDLab.TermModel.A5be2c2675a.law
