/-!
# A term model for  x = (y*(z*y))*(x*(((x*x)*z)*z))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A7bbd6d69e4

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

/-- rule 1:  (node X0 (node X1 X0)) * (node X2 (node (node (node X2 X2) X1) X1))  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l a))) ∧ b = (node (l b) (node (node (node (l b) (l b)) (l (r a))) (l (r a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node X1 X0)) ∧ b = (node X2 (node (node (node X2 X2) X1) X1)) :=
  ⟨(l a), (l (r a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node X1 X0)) (node X2 (node (node (node X2 X2) X1) X1)) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node (node (node X0 X0) X1) X1)) X0) * (node X2 (node (node (node X2 X2) (node X3 X4)) (node X3 X4)))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (node (l (l a)) (l (l a))) (r (l (r (l a))))) (r (l (r (l a)))))) (l (l a))) ∧ b = (node (l b) (node (node (node (l b) (l b)) (node (l (r (l (r b)))) (r (r (l (r b)))))) (node (l (r (l (r b)))) (r (r (l (r b)))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node X0 (node (node (node X0 X0) X1) X1)) X0) ∧ b = (node X2 (node (node (node X2 X2) (node X3 X4)) (node X3 X4))) :=
  ⟨(l (l a)), (r (l (r (l a)))), (l b), (l (r (l (r b)))), (r (r (l (r b)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node X0 (node (node (node X0 X0) X1) X1)) X0) (node X2 (node (node (node X2 X2) (node X3 X4)) (node X3 X4))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 (node (node (node X0 X0) X1) X1)) X0) * (node X2 (node (node (node X2 X2) X3) X3))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (node (l (l a)) (l (l a))) (r (l (r (l a))))) (r (l (r (l a)))))) (l (l a))) ∧ b = (node (l b) (node (node (node (l b) (l b)) (r (l (r b)))) (r (l (r b)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node (node (node X0 X0) X1) X1)) X0) ∧ b = (node X2 (node (node (node X2 X2) X3) X3)) :=
  ⟨(l (l a)), (r (l (r (l a)))), (l b), (r (l (r b))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node X0 (node (node (node X0 X0) X1) X1)) X0) (node X2 (node (node (node X2 X2) X3) X3)) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else if c3 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 (op v2 v1)) (op v0 (op (op (op v0 v0) v2) v2))) := by
  by_cases hm1 : c1 v2 v1
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1002 (node (node (node p1002 p1002) p1001) p1001)) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1000 (node p1001 p1000)) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (op v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn2 : ¬ c1 (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002 := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002 := by
      intro h
      obtain ⟨p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002 := by
      intro h
      obtain ⟨p1014, p1015, p1016, p1017, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (op v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn5 : ¬ c1 v0 v0 := by
      intro h
      obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c2 v0 v0 := by
      intro h
      obtain ⟨p1021, p1022, p1023, p1024, p1025, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c3 v0 v0 := by
      intro h
      obtain ⟨p1026, p1027, p1028, p1029, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn5 hn6 hn7]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (op (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn8 : ¬ c1 (node v0 v0) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node v0 v0) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1033, p1034, p1035, p1036, p1037, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c3 (node v0 v0) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9 hn10]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (op (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn11 : ¬ c1 (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c2 (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1045, p1046, p1047, p1048, p1049, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c3 (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)) := by
      intro h
      obtain ⟨p1050, p1051, p1052, p1053, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn11 hn12 hn13]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (op v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn14 : ¬ c1 v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000))) := by
      intro h
      obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000))) := by
      intro h
      obtain ⟨p1057, p1058, p1059, p1060, p1061, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000))) := by
      intro h
      obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16]
    show v0 = (op (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))))
    have hn17 : ¬ c1 (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))) := by
      intro h
      obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy18 : c2 (node (node p1002 (node (node (node p1002 p1002) p1001) p1001)) p1002) (node v0 (node (node (node v0 v0) (node p1000 (node p1001 p1000))) (node p1000 (node p1001 p1000)))) := c2_intro p1002 p1001 v0 p1000 (node p1001 p1000)
    rw [op_c2 hn17 hy18]
    show v0 = v0
    rfl
  · by_cases hm19 : c2 v2 v1
    · obtain ⟨p1074, p1075, p1076, p1077, p1078, ea19, eb19⟩ := c2_elim hm19
      have e19_0 : (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) = v1 := by grind
      subst e19_0
      have e19_1 : (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) = v2 := by grind
      subst e19_1
      rw [op_c2 hm1 hm19]
      show v0 = (op (op (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (op v0 (op (op (op v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn20 : ¬ c1 (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076 := by
        intro h
        obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c2 (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076 := by
        intro h
        obtain ⟨p1090, p1091, p1092, p1093, p1094, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c3 (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076 := by
        intro h
        obtain ⟨p1095, p1096, p1097, p1098, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn20 hn21 hn22]
      show v0 = (op (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (op v0 (op (op (op v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn23 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1099, p1100, p1101, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1102, p1103, p1104, p1105, p1106, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c3 v0 v0 := by
        intro h
        obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24 hn25]
      show v0 = (op (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (op v0 (op (op (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn26 : ¬ c1 (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn27 : ¬ c2 (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1114, p1115, p1116, p1117, p1118, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c3 (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1119, p1120, p1121, p1122, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn26 hn27 hn28]
      show v0 = (op (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (op v0 (op (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn29 : ¬ c1 (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c2 (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1126, p1127, p1128, p1129, p1130, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c3 (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074) := by
        intro h
        obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn29 hn30 hn31]
      show v0 = (op (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (op v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn32 : ¬ c1 v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) := by
        intro h
        obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c2 v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) := by
        intro h
        obtain ⟨p1138, p1139, p1140, p1141, p1142, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) := by
        intro h
        obtain ⟨p1143, p1144, p1145, p1146, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn32 hn33 hn34]
      show v0 = (op (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (node v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))))
      have hn35 : ¬ c1 (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (node v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))) := by
        intro h
        obtain ⟨p1147, p1148, p1149, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy36 : c2 (node (node p1076 (node (node (node p1076 p1076) (node p1077 p1078)) (node p1077 p1078))) p1076) (node v0 (node (node (node v0 v0) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074)) (node (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074))) := c2_intro p1076 (node p1077 p1078) v0 (node p1074 (node (node (node p1074 p1074) p1075) p1075)) p1074
      rw [op_c2 hn35 hy36]
      show v0 = v0
      rfl
    · by_cases hm37 : c3 v2 v1
      · obtain ⟨p1155, p1156, p1157, p1158, ea37, eb37⟩ := c3_elim hm37
        have e37_0 : (node p1157 (node (node (node p1157 p1157) p1158) p1158)) = v1 := by grind
        subst e37_0
        have e37_1 : (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) = v2 := by grind
        subst e37_1
        rw [op_c3 hm1 hm19 hm37]
        show v0 = (op (op (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (op v0 (op (op (op v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn38 : ¬ c1 (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157 := by
          intro h
          obtain ⟨p1171, p1172, p1173, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c2 (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157 := by
          intro h
          obtain ⟨p1174, p1175, p1176, p1177, p1178, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c3 (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157 := by
          intro h
          obtain ⟨p1179, p1180, p1181, p1182, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn38 hn39 hn40]
        show v0 = (op (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (op v0 (op (op (op v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn41 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1183, p1184, p1185, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn42 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1186, p1187, p1188, p1189, p1190, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn43 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn41 hn42 hn43]
        show v0 = (op (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (op v0 (op (op (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn44 : ¬ c1 (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1195, p1196, p1197, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn45 : ¬ c2 (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1198, p1199, p1200, p1201, p1202, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn46 : ¬ c3 (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn44 hn45 hn46]
        show v0 = (op (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (op v0 (op (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn47 : ¬ c1 (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1210, p1211, p1212, p1213, p1214, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155) := by
          intro h
          obtain ⟨p1215, p1216, p1217, p1218, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49]
        show v0 = (op (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (op v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn50 : ¬ c1 v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) := by
          intro h
          obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c2 v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) := by
          intro h
          obtain ⟨p1222, p1223, p1224, p1225, p1226, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c3 v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) := by
          intro h
          obtain ⟨p1227, p1228, p1229, p1230, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn50 hn51 hn52]
        show v0 = (op (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (node v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))))
        have hn53 : ¬ c1 (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (node v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))) := by
          intro h
          obtain ⟨p1231, p1232, p1233, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy54 : c2 (node (node p1157 (node (node (node p1157 p1157) p1158) p1158)) p1157) (node v0 (node (node (node v0 v0) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155)) (node (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155))) := c2_intro p1157 p1158 v0 (node p1155 (node (node (node p1155 p1155) p1156) p1156)) p1155
        rw [op_c2 hn53 hy54]
        show v0 = v0
        rfl
      · rw [op_free hm1 hm19 hm37]
        show v0 = (op (op v1 (node v2 v1)) (op v0 (op (op (op v0 v0) v2) v2)))
        have hn55 : ¬ c1 v1 (node v2 v1) := by
          intro h
          obtain ⟨p1239, p1240, p1241, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c2 v1 (node v2 v1) := by
          intro h
          obtain ⟨p1242, p1243, p1244, p1245, p1246, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c3 v1 (node v2 v1) := by
          intro h
          obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn55 hn56 hn57]
        show v0 = (op (node v1 (node v2 v1)) (op v0 (op (op (op v0 v0) v2) v2)))
        have hn58 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1251, p1252, p1253, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1254, p1255, p1256, p1257, p1258, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1259, p1260, p1261, p1262, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn58 hn59 hn60]
        show v0 = (op (node v1 (node v2 v1)) (op v0 (op (op (node v0 v0) v2) v2)))
        have hn61 : ¬ c1 (node v0 v0) v2 := by
          intro h
          obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c2 (node v0 v0) v2 := by
          intro h
          obtain ⟨p1266, p1267, p1268, p1269, p1270, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn63 : ¬ c3 (node v0 v0) v2 := by
          intro h
          obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn61 hn62 hn63]
        show v0 = (op (node v1 (node v2 v1)) (op v0 (op (node (node v0 v0) v2) v2)))
        have hn64 : ¬ c1 (node (node v0 v0) v2) v2 := by
          intro h
          obtain ⟨p1275, p1276, p1277, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c2 (node (node v0 v0) v2) v2 := by
          intro h
          obtain ⟨p1278, p1279, p1280, p1281, p1282, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c3 (node (node v0 v0) v2) v2 := by
          intro h
          obtain ⟨p1283, p1284, p1285, p1286, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn64 hn65 hn66]
        show v0 = (op (node v1 (node v2 v1)) (op v0 (node (node (node v0 v0) v2) v2)))
        have hn67 : ¬ c1 v0 (node (node (node v0 v0) v2) v2) := by
          intro h
          obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c2 v0 (node (node (node v0 v0) v2) v2) := by
          intro h
          obtain ⟨p1290, p1291, p1292, p1293, p1294, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c3 v0 (node (node (node v0 v0) v2) v2) := by
          intro h
          obtain ⟨p1295, p1296, p1297, p1298, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn67 hn68 hn69]
        show v0 = (op (node v1 (node v2 v1)) (node v0 (node (node (node v0 v0) v2) v2)))
        have hy70 : c1 (node v1 (node v2 v1)) (node v0 (node (node (node v0 v0) v2) v2)) := c1_intro v1 v2 v0
        rw [op_c1 hy70]
        show v0 = v0
        rfl

end MDLab.TermModel.A7bbd6d69e4

#print axioms MDLab.TermModel.A7bbd6d69e4.law
