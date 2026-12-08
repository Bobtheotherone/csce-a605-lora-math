/-!
# A term model for  x = (((((y*y)*z)*(z*x))*y)*y)*y  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Af4d3c91df7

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

/-- rule 1:  (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (r (l (l (l (r (l (l (l (r (l (l (l a))))))))))))) (r (l (l (r (l (l (l (r (l (l (l a)))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l (r (l (l (l (r (l (l (l a)))))))))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (l (l (l (l (l (r (l (l (l a))))))))), (l (l (l (l (l (r (l (l (l (r (l (l (l a))))))))))))), (r (l (l (l (r (l (l (l (r (l (l (l a)))))))))))), (r (l (l (r (l (l (l (r (l (l (l a))))))))))), (r (l (l (r (l (l (l a))))))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 X4 X5 : Tr) : c1 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) (node (node (node (node (node X2 X2) X3) X4) X2) X2)) X5) X1) X1)) X2) X0) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (node (r (l (l (l (r (l (l (l a)))))))) (r (r (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (l (l (l (l (l (r (l (l (l a))))))))))) (r (r (l (l (r (l (l (l a))))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (l (l (l (l (l (r (l (l (l a))))))))), (r (l (l (l (r (l (l (l a)))))))), (r (r (l (l (r (l (l (l a)))))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) (node X2 X3)) X1) X1)) X3) X0) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) * X0  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) (node (r (l (l (l a)))) (r (r (l (l a)))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (r (l (l (l a)))), (r (r (l (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X0) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (l (l (l (r (l (l (l a))))))))) else if c2 a b then (l (l (l (l (l (r (l (l (l a))))))))) else if c3 a b then (r (r (l (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (l (l (l (r (l (l (l a))))))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (l (r (l (l (l a))))))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r (r (l (l a)))) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op (op v1 v1) v2) (op v2 v0)) v1) v1) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (op (op (node v1 v1) v2) (op v2 v0)) v1) v1) v1)
  have hn4 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, p1017, p1018, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c3 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (op (op (node (node v1 v1) v2) (op v2 v0)) v1) v1) v1)
  by_cases hm7 : c1 v2 v0
  · obtain ⟨p1026, p1027, p1028, p1029, p1030, p1031, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0) = v2 := by grind
    subst e7_0
    have e7_1 : v0 = p1026 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show v0 = (op (op (op (op (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1) v1)
    have hn8 : ¬ c1 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027 := by
      intro h
      obtain ⟨p1038, p1039, p1040, p1041, p1042, p1043, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027 := by
      intro h
      obtain ⟨p1044, p1045, p1046, p1047, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c3 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027 := by
      intro h
      obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9 hn10]
    show v0 = (op (op (op (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1) v1)
    have hn11 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1 := by
      intro h
      obtain ⟨p1051, p1052, p1053, p1054, p1055, p1056, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1 := by
      intro h
      obtain ⟨p1057, p1058, p1059, p1060, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1 := by
      intro h
      obtain ⟨p1061, p1062, p1063, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn11 hn12 hn13]
    show v0 = (op (op (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1) v1)
    have hn14 : ¬ c1 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1 := by
      intro h
      obtain ⟨p1064, p1065, p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1 := by
      intro h
      obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1 := by
      intro h
      obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16]
    show v0 = (op (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1) v1)
    have hy17 : c1 (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1027 p1027) (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028)) p1031) p1027) p1027)) p1028) v0) v0)) p1027) v1) v1) v1 := c1_intro v1 v0 p1027 (node (node (node (node (node p1028 p1028) p1029) p1030) p1028) p1028) p1031 p1028
    rw [op_c1 hy17]
    show v0 = v0
    rfl
  · by_cases hm18 : c2 v2 v0
    · obtain ⟨p1083, p1084, p1085, p1086, ea18, eb18⟩ := c2_elim hm18
      have e18_0 : (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0) = v2 := by grind
      subst e18_0
      have e18_1 : v0 = p1083 := by grind
      subst e18_1
      rw [op_c2 hm7 hm18]
      show v0 = (op (op (op (op (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1) v1)
      have hn19 : ¬ c1 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084 := by
        intro h
        obtain ⟨p1097, p1098, p1099, p1100, p1101, p1102, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084 := by
        intro h
        obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c3 (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084 := by
        intro h
        obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20 hn21]
      show v0 = (op (op (op (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1) v1)
      have hn22 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1 := by
        intro h
        obtain ⟨p1110, p1111, p1112, p1113, p1114, p1115, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1 := by
        intro h
        obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1 := by
        intro h
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn22 hn23 hn24]
      show v0 = (op (op (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1) v1)
      have hn25 : ¬ c1 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1 := by
        intro h
        obtain ⟨p1123, p1124, p1125, p1126, p1127, p1128, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1 := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c3 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1 := by
        intro h
        obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn25 hn26 hn27]
      show v0 = (op (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1) v1)
      have hy28 : c1 (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) (node (node (node (node (node p1084 p1084) p1085) (node p1085 p1086)) p1084) p1084)) p1086) v0) v0)) p1084) v1) v1) v1 := c1_intro v1 v0 p1084 p1085 (node p1085 p1086) p1086
      rw [op_c1 hy28]
      show v0 = v0
      rfl
    · by_cases hm29 : c3 v2 v0
      · obtain ⟨p1142, p1143, p1144, ea29, eb29⟩ := c3_elim hm29
        have e29_0 : (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0) = v2 := by grind
        subst e29_0
        have e29_1 : v0 = p1142 := by grind
        subst e29_1
        rw [op_c3 hm7 hm18 hm29]
        show v0 = (op (op (op (op (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1)
        have hn30 : ¬ c1 (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144 := by
          intro h
          obtain ⟨p1158, p1159, p1160, p1161, p1162, p1163, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c2 (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144 := by
          intro h
          obtain ⟨p1164, p1165, p1166, p1167, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn32 : ¬ c3 (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144 := by
          intro h
          obtain ⟨p1168, p1169, p1170, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn30 hn31 hn32]
        show v0 = (op (op (op (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1)
        have hn33 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1 := by
          intro h
          obtain ⟨p1171, p1172, p1173, p1174, p1175, p1176, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1 := by
          intro h
          obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1 := by
          intro h
          obtain ⟨p1181, p1182, p1183, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn33 hn34 hn35]
        show v0 = (op (op (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1)
        have hn36 : ¬ c1 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1 := by
          intro h
          obtain ⟨p1184, p1185, p1186, p1187, p1188, p1189, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1 := by
          intro h
          obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c3 (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1 := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn36 hn37 hn38]
        show v0 = (op (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1)
        by_cases hm39 : c1 (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1
        · obtain ⟨p1197, p1198, p1199, p1200, p1201, p1202, ea39, eb39⟩ := c1_elim hm39
          have e39_0 : (node (node (node (node (node p1144 p1144) p1200) p1201) p1144) p1144) = p1143 := by grind
          subst e39_0
          have e39_1 : v1 = p1197 := by grind
          subst e39_1
          have e39_2 : v0 = p1198 := by grind
          subst e39_2
          have e39_3 : p1144 = p1199 := by grind
          subst e39_3
          have e39_4 : (node (node (node (node (node (node p1144 p1144) p1200) p1201) p1144) p1144) p1144) = p1202 := by grind
          subst e39_4
          rw [op_c1 hm39]
          show v0 = v0
          rfl
        · have hy40 : c2 (node (node (node (node (node v1 v1) (node (node (node (node (node v0 v0) p1143) (node p1143 p1144)) v0) v0)) p1144) v1) v1) v1 := c2_intro v1 v0 p1143 p1144
          rw [op_c2 hm39 hy40]
          show v0 = v0
          rfl
      · rw [op_free hm7 hm18 hm29]
        show v0 = (op (op (op (op (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1)
        have hn41 : ¬ c1 (node (node v1 v1) v2) (node v2 v0) := by
          intro h
          obtain ⟨p1223, p1224, p1225, p1226, p1227, p1228, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn42 : ¬ c2 (node (node v1 v1) v2) (node v2 v0) := by
          intro h
          obtain ⟨p1229, p1230, p1231, p1232, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c3 (node (node v1 v1) v2) (node v2 v0) := by
          intro h
          obtain ⟨p1233, p1234, p1235, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn41 hn42 hn43]
        show v0 = (op (op (op (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1)
        have hn44 : ¬ c1 (node (node (node v1 v1) v2) (node v2 v0)) v1 := by
          intro h
          obtain ⟨p1236, p1237, p1238, p1239, p1240, p1241, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c2 (node (node (node v1 v1) v2) (node v2 v0)) v1 := by
          intro h
          obtain ⟨p1242, p1243, p1244, p1245, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c3 (node (node (node v1 v1) v2) (node v2 v0)) v1 := by
          intro h
          obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn44 hn45 hn46]
        show v0 = (op (op (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1)
        have hn47 : ¬ c1 (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1 := by
          intro h
          obtain ⟨p1249, p1250, p1251, p1252, p1253, p1254, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1 := by
          intro h
          obtain ⟨p1255, p1256, p1257, p1258, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1 := by
          intro h
          obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49]
        show v0 = (op (node (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1)
        have hn50 : ¬ c1 (node (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1 := by
          intro h
          obtain ⟨p1262, p1263, p1264, p1265, p1266, p1267, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c2 (node (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1 := by
          intro h
          obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy52 : c3 (node (node (node (node (node v1 v1) v2) (node v2 v0)) v1) v1) v1 := c3_intro v1 v2 v0
        rw [op_c3 hn50 hn51 hy52]
        show v0 = v0
        rfl

end MDLab.TermModel.Af4d3c91df7

#print axioms MDLab.TermModel.Af4d3c91df7.law
