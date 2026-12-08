/-!
# A term model for  x = y*((((z*w)*w)*x)*(y*(x*(y*y))))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Af0f0d8b7bc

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

/-- rule 1:  X0 * (node (node X1 X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c1 (a b : Tr) : Prop := b = (node (node (l (l b)) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (l (l b)), (r (l b)), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0))))  ->  X5 -/
def c2 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (node (node (l (l (l (l (r (l (l b))))))) (r (l (l (l (r (l (l b)))))))) (r (l (l (l (r (l (l b)))))))) (l (l (l b)))) (node (l (r (r (l (l b))))) (node (l (l (l b))) (node (l (r (r (l (l b))))) (l (r (r (l (l b)))))))))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4 X5, a = X0 ∧ b = (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0)))) :=
  ⟨a, (l (l (l b))), (l (l (l (l (r (l (l b))))))), (r (l (l (l (r (l (l b))))))), (l (r (r (l (l b))))), (r (l b)), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 X4 X5 : Tr) : c2 X0 (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))  ->  (node X2 (node X3 (node X1 (node X3 X3)))) -/
def c3 (a b : Tr) : Prop := b = (node (l b) (node a (node (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) :=
  ⟨a, (l b), (l (l (r (r b)))), (l (r (l (r (r b))))), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0))))  ->  X3 -/
def c4 (a b : Tr) : Prop := b = (node (node (node (node (l (l (l (l b)))) (r (l (l (l b))))) (r (l (l (l b))))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0)))) :=
  ⟨a, (l (l (l (l b)))), (r (l (l (l b)))), (r (l b)), rfl, h⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 X0 (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0)))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l b)) else if c2 a b then (r (l b)) else if c3 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else if c4 a b then (r (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l b)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op (op (op (op v2 v3) v3) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm1 : c1 v2 v3
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))) = v3 := by grind
    subst e1_0
    have e1_1 : v2 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op v1 (op (op (op p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
    by_cases hm2 : c1 p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))
    · obtain ⟨p1006, p1007, p1008, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : p1002 = v2 := by grind
      subst e2_0
      have e2_1 : p1002 = p1006 := by grind
      subst e2_1
      have e2_2 : p1001 = p1007 := by grind
      subst e2_2
      have e2_3 : p1002 = p1008 := by grind
      subst e2_3
      rw [op_c1 hm2]
      show v0 = (op v1 (op (op p1002 v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm3 : c1 p1002 v0
      · obtain ⟨p1012, p1013, p1014, ea3, eb3⟩ := c1_elim hm3
        have e3_0 : (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = v0 := by grind
        subst e3_0
        have e3_1 : p1002 = p1012 := by grind
        subst e3_1
        rw [op_c1 hm3]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (op v1 (op p1014 (op v1 (op (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (op v1 v1)))))
        have hn4 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn5 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1021, p1022, p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn6 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn7 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1031, p1032, p1033, p1034, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn4 hn5 hn6 hn7]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (op v1 (op p1014 (op v1 (op (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))))
        have hn8 : ¬ c1 (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1) := by
          intro h
          obtain ⟨p1035, p1036, p1037, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn9 : ¬ c2 (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1) := by
          intro h
          obtain ⟨p1038, p1039, p1040, p1041, p1042, p1043, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn10 : ¬ c3 (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1) := by
          intro h
          obtain ⟨p1044, p1045, p1046, p1047, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn11 : ¬ c4 (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1) := by
          intro h
          obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn8 hn9 hn10 hn11]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (op v1 (op p1014 (op v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))))
        have hn12 : ¬ c1 v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn13 : ¬ c2 v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1055, p1056, p1057, p1058, p1059, p1060, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn14 : ¬ c3 v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn15 : ¬ c4 v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1065, p1066, p1067, p1068, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn12 hn13 hn14 hn15]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (op v1 (op p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))))
        have hn16 : ¬ c1 p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1072, p1073, p1074, p1075, p1076, p1077, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c3 p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c4 p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17 hn18 hn19]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (op v1 (node p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))))
        have hn20 : ¬ c1 v1 (node p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))) := by
          intro h
          obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c2 v1 (node p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))) := by
          intro h
          obtain ⟨p1089, p1090, p1091, p1092, p1093, p1094, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy22 : c3 v1 (node p1014 (node v1 (node (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) (node v1 v1)))) := c3_intro v1 p1014 (node p1013 p1014) p1002
        rw [op_c3 hn20 hn21 hy22]
        show (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002)))) = (node (node p1013 p1014) (node p1002 (node p1014 (node p1002 p1002))))
        rfl
      · have hn23 : ¬ c2 p1002 v0 := by
          intro h
          obtain ⟨p1099, p1100, p1101, p1102, p1103, p1104, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro p1002 (node p1100 (node (node (node (node p1101 p1102) p1102) p1100) (node p1103 (node p1100 (node p1103 p1103))))) p1104
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm24 : c3 p1002 v0
        · obtain ⟨p1108, p1109, p1110, p1111, ea24, eb24⟩ := c3_elim hm24
          have e24_0 : (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = v0 := by grind
          subst e24_0
          have e24_1 : p1002 = p1108 := by grind
          subst e24_1
          rw [op_c3 hm3 hn23 hm24]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (op v1 (op (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (op v1 (op (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (op v1 v1)))))
          have hn25 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1119, p1120, p1121, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn26 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1122, p1123, p1124, p1125, p1126, p1127, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1128, p1129, p1130, p1131, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1132, p1133, p1134, p1135, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn25 hn26 hn27 hn28]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (op v1 (op (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (op v1 (op (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))))
          have hn29 : ¬ c1 (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1) := by
            intro h
            obtain ⟨p1136, p1137, p1138, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1) := by
            intro h
            obtain ⟨p1139, p1140, p1141, p1142, p1143, p1144, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c3 (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1) := by
            intro h
            obtain ⟨p1145, p1146, p1147, p1148, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn32 : ¬ c4 (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1) := by
            intro h
            obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn29 hn30 hn31 hn32]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (op v1 (op (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (op v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))))
          have hn33 : ¬ c1 v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1153, p1154, p1155, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn34 : ¬ c2 v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1156, p1157, p1158, p1159, p1160, p1161, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c3 v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1162, p1163, p1164, p1165, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c4 v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn33 hn34 hn35 hn36]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (op v1 (op (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))))
          have hn37 : ¬ c1 (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn38 : ¬ c2 (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1173, p1174, p1175, p1176, p1177, p1178, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c3 (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1179, p1180, p1181, p1182, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn40 : ¬ c4 (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1183, p1184, p1185, p1186, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn37 hn38 hn39 hn40]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (op v1 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))))
          have hn41 : ¬ c1 v1 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1187, p1188, p1189, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 v1 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1190, p1191, p1192, p1193, p1194, p1195, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy43 : c3 v1 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node v1 (node (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) (node v1 v1)))) := c3_intro v1 (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) p1109 p1002
          rw [op_c3 hn41 hn42 hy43]
          show (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002)))) = (node p1109 (node p1002 (node (node p1110 (node p1111 (node p1109 (node p1111 p1111)))) (node p1002 p1002))))
          rfl
        · have hn44 : ¬ c4 p1002 v0 := by
            intro h
            obtain ⟨p1200, p1201, p1202, p1203, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro p1002 (node (node p1201 p1202) p1202) p1203
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm3 hn23 hm24 hn44]
          show v0 = (op v1 (op (node p1002 v0) (op v1 (op v0 (op v1 v1)))))
          have hn45 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1210, p1211, p1212, p1213, p1214, p1215, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1216, p1217, p1218, p1219, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1220, p1221, p1222, p1223, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48]
          show v0 = (op v1 (op (node p1002 v0) (op v1 (op v0 (node v1 v1)))))
          have hn49 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1224, p1225, p1226, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1227, p1228, p1229, p1230, p1231, p1232, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1233, p1234, p1235, p1236, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c4 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1237, p1238, p1239, p1240, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50 hn51 hn52]
          show v0 = (op v1 (op (node p1002 v0) (op v1 (node v0 (node v1 v1)))))
          have hn53 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1241, p1242, p1243, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1244, p1245, p1246, p1247, p1248, p1249, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1250, p1251, p1252, p1253, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn56 : ¬ c4 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1254, p1255, p1256, p1257, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn53 hn54 hn55 hn56]
          show v0 = (op v1 (op (node p1002 v0) (node v1 (node v0 (node v1 v1)))))
          have hn57 : ¬ c1 (node p1002 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1258, p1259, p1260, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn58 : ¬ c2 (node p1002 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1261, p1262, p1263, p1264, p1265, p1266, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn59 : ¬ c3 (node p1002 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1267, p1268, p1269, p1270, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn60 : ¬ c4 (node p1002 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn57 hn58 hn59 hn60]
          show v0 = (op v1 (node (node p1002 v0) (node v1 (node v0 (node v1 v1)))))
          have hy61 : c1 v1 (node (node p1002 v0) (node v1 (node v0 (node v1 v1)))) := c1_intro v1 p1002 v0
          rw [op_c1 hy61]
          show v0 = v0
          rfl
    · have hn62 : ¬ c2 p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))) := by
        intro h
        obtain ⟨p1278, p1279, p1280, p1281, p1282, p1283, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro p1002 (node p1279 (node (node (node (node p1280 p1281) p1281) p1279) (node p1282 (node p1279 (node p1282 p1282))))) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c3 p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))) := by
        intro h
        obtain ⟨p1287, p1288, p1289, p1290, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c4 p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))) := by
        intro h
        obtain ⟨p1291, p1292, p1293, p1294, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro p1002 (node (node p1292 p1293) p1293) p1002
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm2 hn62 hn63 hn64]
      show v0 = (op v1 (op (op (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm65 : c1 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0
      · obtain ⟨p1298, p1299, p1300, ea65, eb65⟩ := c1_elim hm65
        have e65_0 : (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = v0 := by grind
        subst e65_0
        have e65_1 : (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) = p1298 := by grind
        subst e65_1
        rw [op_c1 hm65]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op p1300 (op v1 (op (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (op v1 v1)))))
        have hn66 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1310, p1311, p1312, p1313, p1314, p1315, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1320, p1321, p1322, p1323, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn66 hn67 hn68 hn69]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op p1300 (op v1 (op (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
        have hn70 : ¬ c1 (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1324, p1325, p1326, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c2 (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1327, p1328, p1329, p1330, p1331, p1332, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c3 (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1333, p1334, p1335, p1336, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c4 (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1337, p1338, p1339, p1340, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn70 hn71 hn72 hn73]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op p1300 (op v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
        have hn74 : ¬ c1 v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1341, p1342, p1343, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c2 v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1344, p1345, p1346, p1347, p1348, p1349, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c3 v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1350, p1351, p1352, p1353, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c4 v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1354, p1355, p1356, p1357, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn74 hn75 hn76 hn77]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
        have hn78 : ¬ c1 p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1358, p1359, p1360, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c2 p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1361, p1362, p1363, p1364, p1365, p1366, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c3 p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1367, p1368, p1369, p1370, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c4 p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn78 hn79 hn80 hn81]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (node p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
        have hn82 : ¬ c1 v1 (node p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := by
          intro h
          obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c2 v1 (node p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := by
          intro h
          obtain ⟨p1378, p1379, p1380, p1381, p1382, p1383, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy84 : c3 v1 (node p1300 (node v1 (node (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := c3_intro v1 p1300 (node p1299 p1300) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))))
        rw [op_c3 hn82 hn83 hy84]
        show (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (node (node p1299 p1300) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1300 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))))))))
        rfl
      · have hn85 : ¬ c2 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0 := by
          intro h
          obtain ⟨p1388, p1389, p1390, p1391, p1392, p1393, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1389 (node (node (node (node p1390 p1391) p1391) p1389) (node p1392 (node p1389 (node p1392 p1392))))) p1393
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm86 : c3 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0
        · obtain ⟨p1400, p1401, p1402, p1403, ea86, eb86⟩ := c3_elim hm86
          have e86_0 : (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = v0 := by grind
          subst e86_0
          have e86_1 : (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) = p1400 := by grind
          subst e86_1
          rw [op_c3 hm65 hn85 hm86]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (op v1 (op (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (op v1 v1)))))
          have hn87 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1414, p1415, p1416, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1417, p1418, p1419, p1420, p1421, p1422, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1423, p1424, p1425, p1426, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn90 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn87 hn88 hn89 hn90]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (op v1 (op (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
          have hn91 : ¬ c1 (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1431, p1432, p1433, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c2 (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1434, p1435, p1436, p1437, p1438, p1439, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c3 (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c4 (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1444, p1445, p1446, p1447, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn91 hn92 hn93 hn94]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (op v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
          have hn95 : ¬ c1 v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1448, p1449, p1450, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c2 v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1451, p1452, p1453, p1454, p1455, p1456, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c3 v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c4 v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1461, p1462, p1463, p1464, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn95 hn96 hn97 hn98]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (op (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
          have hn99 : ¬ c1 (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1468, p1469, p1470, p1471, p1472, p1473, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c3 (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1474, p1475, p1476, p1477, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c4 (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1478, p1479, p1480, p1481, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn99 hn100 hn101 hn102]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (op v1 (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))))
          have hn103 : ¬ c1 v1 (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1482, p1483, p1484, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c2 v1 (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1485, p1486, p1487, p1488, p1489, p1490, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy105 : c3 v1 (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node v1 (node (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) (node v1 v1)))) := c3_intro v1 (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) p1401 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))))
          rw [op_c3 hn103 hn104 hy105]
          show (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))))))) = (node p1401 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1402 (node p1403 (node p1401 (node p1403 p1403)))) (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2)))))))))
          rfl
        · have hn106 : ¬ c4 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0 := by
            intro h
            obtain ⟨p1495, p1496, p1497, p1498, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) (node (node p1496 p1497) p1497) p1498
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm65 hn85 hm86 hn106]
          show v0 = (op v1 (op (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
          have hn107 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1505, p1506, p1507, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1508, p1509, p1510, p1511, p1512, p1513, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1514, p1515, p1516, p1517, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1518, p1519, p1520, p1521, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn107 hn108 hn109 hn110]
          show v0 = (op v1 (op (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (op v1 (op v0 (node v1 v1)))))
          have hn111 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1522, p1523, p1524, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1525, p1526, p1527, p1528, p1529, p1530, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1531, p1532, p1533, p1534, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c4 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113 hn114]
          show v0 = (op v1 (op (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (op v1 (node v0 (node v1 v1)))))
          have hn115 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1539, p1540, p1541, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1542, p1543, p1544, p1545, p1546, p1547, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1548, p1549, p1550, p1551, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c4 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1552, p1553, p1554, p1555, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn115 hn116 hn117 hn118]
          show v0 = (op v1 (op (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))))
          have hn119 : ¬ c1 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1556, p1557, p1558, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1559, p1560, p1561, p1562, p1563, p1564, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1565, p1566, p1567, p1568, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1569, p1570, p1571, p1572, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122]
          show v0 = (op v1 (node (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))))
          have hy123 : c1 v1 (node (node (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))) := c1_intro v1 (node p1002 (node (node p1001 p1002) (node v2 (node p1002 (node v2 v2))))) v0
          rw [op_c1 hy123]
          show v0 = v0
          rfl
  · have hn124 : ¬ c2 v2 v3 := by
      intro h
      obtain ⟨p1576, p1577, p1578, p1579, p1580, p1581, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro v2 (node p1577 (node (node (node (node p1578 p1579) p1579) p1577) (node p1580 (node p1577 (node p1580 p1580))))) p1581
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm125 : c3 v2 v3
    · obtain ⟨p1585, p1586, p1587, p1588, ea125, eb125⟩ := c3_elim hm125
      have e125_0 : (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))) = v3 := by grind
      subst e125_0
      have e125_1 : v2 = p1585 := by grind
      subst e125_1
      rw [op_c3 hm1 hn124 hm125]
      show v0 = (op v1 (op (op (op (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
      have hn126 : ¬ c1 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))) := by
        intro h
        obtain ⟨p1596, p1597, p1598, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn127 : ¬ c2 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))) := by
        intro h
        obtain ⟨p1599, p1600, p1601, p1602, p1603, p1604, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm128 : c3 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))
      · obtain ⟨p1605, p1606, p1607, p1608, ea128, eb128⟩ := c3_elim hm128
        have e128_0 : (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) = v2 := by grind
        subst e128_0
        have e128_1 : (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) = p1605 := by grind
        subst e128_1
        have e128_2 : p1586 = p1606 := by grind
        subst e128_2
        have e128_3 : p1587 = p1607 := by grind
        subst e128_3
        have e128_4 : p1588 = p1608 := by grind
        subst e128_4
        rw [op_c3 hn126 hn127 hm128]
        show v0 = (op v1 (op (op (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (op v1 (op v0 (op v1 v1)))))
        by_cases hm129 : c1 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0
        · obtain ⟨p1616, p1617, p1618, ea129, eb129⟩ := c1_elim hm129
          have e129_0 : (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = v0 := by grind
          subst e129_0
          have e129_1 : (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) = p1616 := by grind
          subst e129_1
          rw [op_c1 hm129]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op p1618 (op v1 (op (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (op v1 v1)))))
          have hn130 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1625, p1626, p1627, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1628, p1629, p1630, p1631, p1632, p1633, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1634, p1635, p1636, p1637, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1638, p1639, p1640, p1641, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn130 hn131 hn132 hn133]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op p1618 (op v1 (op (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
          have hn134 : ¬ c1 (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1642, p1643, p1644, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c2 (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1645, p1646, p1647, p1648, p1649, p1650, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c3 (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1651, p1652, p1653, p1654, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn137 : ¬ c4 (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1655, p1656, p1657, p1658, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn134 hn135 hn136 hn137]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op p1618 (op v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
          have hn138 : ¬ c1 v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1659, p1660, p1661, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn139 : ¬ c2 v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1662, p1663, p1664, p1665, p1666, p1667, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn140 : ¬ c3 v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1668, p1669, p1670, p1671, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn141 : ¬ c4 v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1672, p1673, p1674, p1675, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn138 hn139 hn140 hn141]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
          have hn142 : ¬ c1 p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1676, p1677, p1678, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn143 : ¬ c2 p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1679, p1680, p1681, p1682, p1683, p1684, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c3 p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1685, p1686, p1687, p1688, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn145 : ¬ c4 p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1689, p1690, p1691, p1692, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn142 hn143 hn144 hn145]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (node p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
          have hn146 : ¬ c1 v1 (node p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1693, p1694, p1695, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c2 v1 (node p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1696, p1697, p1698, p1699, p1700, p1701, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy148 : c3 v1 (node p1618 (node v1 (node (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := c3_intro v1 p1618 (node p1617 p1618) (node p1587 (node p1588 (node p1586 (node p1588 p1588))))
          rw [op_c3 hn146 hn147 hy148]
          show (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (node (node p1617 p1618) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1618 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588))))))))
          rfl
        · have hn149 : ¬ c2 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0 := by
            intro h
            obtain ⟨p1706, p1707, p1708, p1709, p1710, p1711, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1707 (node (node (node (node p1708 p1709) p1709) p1707) (node p1710 (node p1707 (node p1710 p1710))))) p1711
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm150 : c3 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0
          · obtain ⟨p1718, p1719, p1720, p1721, ea150, eb150⟩ := c3_elim hm150
            have e150_0 : (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = v0 := by grind
            subst e150_0
            have e150_1 : (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) = p1718 := by grind
            subst e150_1
            rw [op_c3 hm129 hn149 hm150]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (op v1 (op (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (op v1 v1)))))
            have hn151 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1732, p1733, p1734, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1735, p1736, p1737, p1738, p1739, p1740, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1741, p1742, p1743, p1744, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1745, p1746, p1747, p1748, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn151 hn152 hn153 hn154]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (op v1 (op (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
            have hn155 : ¬ c1 (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1749, p1750, p1751, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn156 : ¬ c2 (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1752, p1753, p1754, p1755, p1756, p1757, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c3 (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1758, p1759, p1760, p1761, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c4 (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1762, p1763, p1764, p1765, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn155 hn156 hn157 hn158]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (op v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
            have hn159 : ¬ c1 v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1766, p1767, p1768, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c2 v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1769, p1770, p1771, p1772, p1773, p1774, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c3 v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1775, p1776, p1777, p1778, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c4 v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1779, p1780, p1781, p1782, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn159 hn160 hn161 hn162]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (op (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
            have hn163 : ¬ c1 (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1783, p1784, p1785, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c2 (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1786, p1787, p1788, p1789, p1790, p1791, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c3 (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1792, p1793, p1794, p1795, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c4 (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1796, p1797, p1798, p1799, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn163 hn164 hn165 hn166]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (op v1 (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))))
            have hn167 : ¬ c1 v1 (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := by
              intro h
              obtain ⟨p1800, p1801, p1802, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c2 v1 (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := by
              intro h
              obtain ⟨p1803, p1804, p1805, p1806, p1807, p1808, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy169 : c3 v1 (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node v1 (node (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) (node v1 v1)))) := c3_intro v1 (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) p1719 (node p1587 (node p1588 (node p1586 (node p1588 p1588))))
            rw [op_c3 hn167 hn168 hy169]
            show (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588)))))))) = (node p1719 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1720 (node p1721 (node p1719 (node p1721 p1721)))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1587 (node p1588 (node p1586 (node p1588 p1588))))))))
            rfl
          · have hn170 : ¬ c4 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0 := by
              intro h
              obtain ⟨p1813, p1814, p1815, p1816, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node (node p1814 p1815) p1815) p1816
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm129 hn149 hm150 hn170]
            show v0 = (op v1 (op (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (op v1 (op v0 (op v1 v1)))))
            have hn171 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1823, p1824, p1825, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn172 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1826, p1827, p1828, p1829, p1830, p1831, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1832, p1833, p1834, p1835, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1836, p1837, p1838, p1839, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn171 hn172 hn173 hn174]
            show v0 = (op v1 (op (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (op v1 (op v0 (node v1 v1)))))
            have hn175 : ¬ c1 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1840, p1841, p1842, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn176 : ¬ c2 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1843, p1844, p1845, p1846, p1847, p1848, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c3 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1849, p1850, p1851, p1852, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c4 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1853, p1854, p1855, p1856, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn175 hn176 hn177 hn178]
            show v0 = (op v1 (op (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (op v1 (node v0 (node v1 v1)))))
            have hn179 : ¬ c1 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1857, p1858, p1859, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c2 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1860, p1861, p1862, p1863, p1864, p1865, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn181 : ¬ c3 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1866, p1867, p1868, p1869, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c4 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1870, p1871, p1872, p1873, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn179 hn180 hn181 hn182]
            show v0 = (op v1 (op (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn183 : ¬ c1 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1874, p1875, p1876, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn184 : ¬ c2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1877, p1878, p1879, p1880, p1881, p1882, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn185 : ¬ c3 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn186 : ¬ c4 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1887, p1888, p1889, p1890, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn183 hn184 hn185 hn186]
            show v0 = (op v1 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1)))))
            have hy187 : c1 v1 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0) (node v1 (node v0 (node v1 v1)))) := c1_intro v1 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) v0
            rw [op_c1 hy187]
            show v0 = v0
            rfl
      · have hn188 : ¬ c4 (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))) := by
          intro h
          obtain ⟨p1894, p1895, p1896, p1897, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn126 hn127 hm128 hn188]
        show v0 = (op v1 (op (op (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
        by_cases hm189 : c1 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0
        · obtain ⟨p1898, p1899, p1900, ea189, eb189⟩ := c1_elim hm189
          have e189_0 : (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = v0 := by grind
          subst e189_0
          have e189_1 : (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) = p1898 := by grind
          subst e189_1
          rw [op_c1 hm189]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op p1900 (op v1 (op (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (op v1 v1)))))
          have hn190 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1911, p1912, p1913, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1914, p1915, p1916, p1917, p1918, p1919, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn192 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1920, p1921, p1922, p1923, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn193 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1924, p1925, p1926, p1927, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn190 hn191 hn192 hn193]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op p1900 (op v1 (op (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
          have hn194 : ¬ c1 (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1928, p1929, p1930, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn195 : ¬ c2 (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1931, p1932, p1933, p1934, p1935, p1936, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn196 : ¬ c3 (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1937, p1938, p1939, p1940, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn197 : ¬ c4 (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1941, p1942, p1943, p1944, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn194 hn195 hn196 hn197]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op p1900 (op v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
          have hn198 : ¬ c1 v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1945, p1946, p1947, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn199 : ¬ c2 v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1948, p1949, p1950, p1951, p1952, p1953, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn200 : ¬ c3 v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1954, p1955, p1956, p1957, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn201 : ¬ c4 v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1958, p1959, p1960, p1961, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn198 hn199 hn200 hn201]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
          have hn202 : ¬ c1 p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1962, p1963, p1964, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn203 : ¬ c2 p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1965, p1966, p1967, p1968, p1969, p1970, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn204 : ¬ c3 p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1971, p1972, p1973, p1974, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn205 : ¬ c4 p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1975, p1976, p1977, p1978, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn202 hn203 hn204 hn205]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (node p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
          have hn206 : ¬ c1 v1 (node p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1979, p1980, p1981, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn207 : ¬ c2 v1 (node p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p1982, p1983, p1984, p1985, p1986, p1987, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy208 : c3 v1 (node p1900 (node v1 (node (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := c3_intro v1 p1900 (node p1899 p1900) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))))
          rw [op_c3 hn206 hn207 hy208]
          show (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (node (node p1899 p1900) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1900 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))))))))
          rfl
        · have hn209 : ¬ c2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0 := by
            intro h
            obtain ⟨p1992, p1993, p1994, p1995, p1996, p1997, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node p1993 (node (node (node (node p1994 p1995) p1995) p1993) (node p1996 (node p1993 (node p1996 p1996))))) p1997
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm210 : c3 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0
          · obtain ⟨p2008, p2009, p2010, p2011, ea210, eb210⟩ := c3_elim hm210
            have e210_0 : (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = v0 := by grind
            subst e210_0
            have e210_1 : (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) = p2008 := by grind
            subst e210_1
            rw [op_c3 hm189 hn209 hm210]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (op v1 (op (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (op v1 v1)))))
            have hn211 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2026, p2027, p2028, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn212 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2029, p2030, p2031, p2032, p2033, p2034, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn213 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2035, p2036, p2037, p2038, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn214 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2039, p2040, p2041, p2042, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn211 hn212 hn213 hn214]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (op v1 (op (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
            have hn215 : ¬ c1 (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p2043, p2044, p2045, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn216 : ¬ c2 (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p2046, p2047, p2048, p2049, p2050, p2051, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn217 : ¬ c3 (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p2052, p2053, p2054, p2055, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn218 : ¬ c4 (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p2056, p2057, p2058, p2059, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn215 hn216 hn217 hn218]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (op v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
            have hn219 : ¬ c1 v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2060, p2061, p2062, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c2 v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2063, p2064, p2065, p2066, p2067, p2068, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn221 : ¬ c3 v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2069, p2070, p2071, p2072, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn222 : ¬ c4 v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2073, p2074, p2075, p2076, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn219 hn220 hn221 hn222]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (op (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
            have hn223 : ¬ c1 (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2077, p2078, p2079, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c2 (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2080, p2081, p2082, p2083, p2084, p2085, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c3 (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2086, p2087, p2088, p2089, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c4 (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2090, p2091, p2092, p2093, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn223 hn224 hn225 hn226]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (op v1 (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))))
            have hn227 : ¬ c1 v1 (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := by
              intro h
              obtain ⟨p2094, p2095, p2096, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn228 : ¬ c2 v1 (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := by
              intro h
              obtain ⟨p2097, p2098, p2099, p2100, p2101, p2102, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy229 : c3 v1 (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node v1 (node (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) (node v1 v1)))) := c3_intro v1 (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) p2009 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))))
            rw [op_c3 hn227 hn228 hy229]
            show (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))))))) = (node p2009 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2010 (node p2011 (node p2009 (node p2011 p2011)))) (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2)))))))))
            rfl
          · have hn230 : ¬ c4 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0 := by
              intro h
              obtain ⟨p2107, p2108, p2109, p2110, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) (node (node p2108 p2109) p2109) p2110
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm189 hn209 hm210 hn230]
            show v0 = (op v1 (op (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (op v1 (op v0 (op v1 v1)))))
            have hn231 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2121, p2122, p2123, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn232 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2124, p2125, p2126, p2127, p2128, p2129, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn233 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2130, p2131, p2132, p2133, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn234 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2134, p2135, p2136, p2137, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn231 hn232 hn233 hn234]
            show v0 = (op v1 (op (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (op v1 (op v0 (node v1 v1)))))
            have hn235 : ¬ c1 v0 (node v1 v1) := by
              intro h
              obtain ⟨p2138, p2139, p2140, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn236 : ¬ c2 v0 (node v1 v1) := by
              intro h
              obtain ⟨p2141, p2142, p2143, p2144, p2145, p2146, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn237 : ¬ c3 v0 (node v1 v1) := by
              intro h
              obtain ⟨p2147, p2148, p2149, p2150, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn238 : ¬ c4 v0 (node v1 v1) := by
              intro h
              obtain ⟨p2151, p2152, p2153, p2154, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn235 hn236 hn237 hn238]
            show v0 = (op v1 (op (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (op v1 (node v0 (node v1 v1)))))
            have hn239 : ¬ c1 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p2155, p2156, p2157, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn240 : ¬ c2 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p2158, p2159, p2160, p2161, p2162, p2163, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn241 : ¬ c3 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p2164, p2165, p2166, p2167, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn242 : ¬ c4 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p2168, p2169, p2170, p2171, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn239 hn240 hn241 hn242]
            show v0 = (op v1 (op (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn243 : ¬ c1 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p2172, p2173, p2174, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn244 : ¬ c2 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p2175, p2176, p2177, p2178, p2179, p2180, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn245 : ¬ c3 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p2181, p2182, p2183, p2184, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn246 : ¬ c4 (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p2185, p2186, p2187, p2188, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn243 hn244 hn245 hn246]
            show v0 = (op v1 (node (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))))
            have hy247 : c1 v1 (node (node (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0) (node v1 (node v0 (node v1 v1)))) := c1_intro v1 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node p1586 (node v2 (node (node p1587 (node p1588 (node p1586 (node p1588 p1588)))) (node v2 v2))))) v0
            rw [op_c1 hy247]
            show v0 = v0
            rfl
    · have hn248 : ¬ c4 v2 v3 := by
        intro h
        obtain ⟨p2192, p2193, p2194, p2195, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro v2 (node (node p2193 p2194) p2194) p2195
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm1 hn124 hm125 hn248]
      show v0 = (op v1 (op (op (op (node v2 v3) v3) v0) (op v1 (op v0 (op v1 v1)))))
      have hn249 : ¬ c1 (node v2 v3) v3 := by
        intro h
        obtain ⟨p2199, p2200, p2201, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn250 : ¬ c2 (node v2 v3) v3 := by
        intro h
        obtain ⟨p2202, p2203, p2204, p2205, p2206, p2207, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn251 : ¬ c3 (node v2 v3) v3 := by
        intro h
        obtain ⟨p2208, p2209, p2210, p2211, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn252 : ¬ c4 (node v2 v3) v3 := by
        intro h
        obtain ⟨p2212, p2213, p2214, p2215, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn249 hn250 hn251 hn252]
      show v0 = (op v1 (op (op (node (node v2 v3) v3) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm253 : c1 (node (node v2 v3) v3) v0
      · obtain ⟨p2216, p2217, p2218, ea253, eb253⟩ := c1_elim hm253
        have e253_0 : (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = v0 := by grind
        subst e253_0
        have e253_1 : (node (node v2 v3) v3) = p2216 := by grind
        subst e253_1
        rw [op_c1 hm253]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op p2218 (op v1 (op (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (op v1 v1)))))
        have hn254 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p2229, p2230, p2231, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn255 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p2232, p2233, p2234, p2235, p2236, p2237, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn256 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p2238, p2239, p2240, p2241, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn257 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p2242, p2243, p2244, p2245, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn254 hn255 hn256 hn257]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op p2218 (op v1 (op (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
        have hn258 : ¬ c1 (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p2246, p2247, p2248, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn259 : ¬ c2 (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p2249, p2250, p2251, p2252, p2253, p2254, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn260 : ¬ c3 (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p2255, p2256, p2257, p2258, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn261 : ¬ c4 (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p2259, p2260, p2261, p2262, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn258 hn259 hn260 hn261]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op p2218 (op v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
        have hn262 : ¬ c1 v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p2263, p2264, p2265, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn263 : ¬ c2 v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p2266, p2267, p2268, p2269, p2270, p2271, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn264 : ¬ c3 v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p2272, p2273, p2274, p2275, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn265 : ¬ c4 v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p2276, p2277, p2278, p2279, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn262 hn263 hn264 hn265]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
        have hn266 : ¬ c1 p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p2280, p2281, p2282, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn267 : ¬ c2 p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p2283, p2284, p2285, p2286, p2287, p2288, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn268 : ¬ c3 p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p2289, p2290, p2291, p2292, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn269 : ¬ c4 p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p2293, p2294, p2295, p2296, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn266 hn267 hn268 hn269]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (node p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
        have hn270 : ¬ c1 v1 (node p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := by
          intro h
          obtain ⟨p2297, p2298, p2299, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn271 : ¬ c2 v1 (node p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := by
          intro h
          obtain ⟨p2300, p2301, p2302, p2303, p2304, p2305, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy272 : c3 v1 (node p2218 (node v1 (node (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := c3_intro v1 p2218 (node p2217 p2218) (node (node v2 v3) v3)
        rw [op_c3 hn270 hn271 hy272]
        show (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (node (node p2217 p2218) (node (node (node v2 v3) v3) (node p2218 (node (node (node v2 v3) v3) (node (node v2 v3) v3)))))
        rfl
      · have hn273 : ¬ c2 (node (node v2 v3) v3) v0 := by
          intro h
          obtain ⟨p2310, p2311, p2312, p2313, p2314, p2315, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node (node v2 v3) v3) (node p2311 (node (node (node (node p2312 p2313) p2313) p2311) (node p2314 (node p2311 (node p2314 p2314))))) p2315
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm274 : c3 (node (node v2 v3) v3) v0
        · obtain ⟨p2326, p2327, p2328, p2329, ea274, eb274⟩ := c3_elim hm274
          have e274_0 : (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = v0 := by grind
          subst e274_0
          have e274_1 : (node (node v2 v3) v3) = p2326 := by grind
          subst e274_1
          rw [op_c3 hm253 hn273 hm274]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (op v1 (op (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (op v1 v1)))))
          have hn275 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2344, p2345, p2346, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn276 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2347, p2348, p2349, p2350, p2351, p2352, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn277 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2353, p2354, p2355, p2356, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn278 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2357, p2358, p2359, p2360, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn275 hn276 hn277 hn278]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (op v1 (op (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
          have hn279 : ¬ c1 (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p2361, p2362, p2363, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn280 : ¬ c2 (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p2364, p2365, p2366, p2367, p2368, p2369, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn281 : ¬ c3 (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p2370, p2371, p2372, p2373, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn282 : ¬ c4 (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p2374, p2375, p2376, p2377, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn279 hn280 hn281 hn282]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (op v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
          have hn283 : ¬ c1 v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p2378, p2379, p2380, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn284 : ¬ c2 v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p2381, p2382, p2383, p2384, p2385, p2386, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn285 : ¬ c3 v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p2387, p2388, p2389, p2390, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn286 : ¬ c4 v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p2391, p2392, p2393, p2394, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn283 hn284 hn285 hn286]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (op (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
          have hn287 : ¬ c1 (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p2395, p2396, p2397, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn288 : ¬ c2 (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p2398, p2399, p2400, p2401, p2402, p2403, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn289 : ¬ c3 (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p2404, p2405, p2406, p2407, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn290 : ¬ c4 (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p2408, p2409, p2410, p2411, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn287 hn288 hn289 hn290]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (op v1 (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))))
          have hn291 : ¬ c1 v1 (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p2412, p2413, p2414, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn292 : ¬ c2 v1 (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := by
            intro h
            obtain ⟨p2415, p2416, p2417, p2418, p2419, p2420, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy293 : c3 v1 (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node v1 (node (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v1 v1)))) := c3_intro v1 (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) p2327 (node (node v2 v3) v3)
          rw [op_c3 hn291 hn292 hy293]
          show (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) = (node p2327 (node (node (node v2 v3) v3) (node (node p2328 (node p2329 (node p2327 (node p2329 p2329)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3)))))
          rfl
        · have hn294 : ¬ c4 (node (node v2 v3) v3) v0 := by
            intro h
            obtain ⟨p2425, p2426, p2427, p2428, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node (node v2 v3) v3) (node (node p2426 p2427) p2427) p2428
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm253 hn273 hm274 hn294]
          show v0 = (op v1 (op (node (node (node v2 v3) v3) v0) (op v1 (op v0 (op v1 v1)))))
          have hn295 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2439, p2440, p2441, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn296 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2442, p2443, p2444, p2445, p2446, p2447, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn297 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2448, p2449, p2450, p2451, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn298 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2452, p2453, p2454, p2455, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn295 hn296 hn297 hn298]
          show v0 = (op v1 (op (node (node (node v2 v3) v3) v0) (op v1 (op v0 (node v1 v1)))))
          have hn299 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2456, p2457, p2458, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn300 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2459, p2460, p2461, p2462, p2463, p2464, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn301 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2465, p2466, p2467, p2468, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn302 : ¬ c4 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2469, p2470, p2471, p2472, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn299 hn300 hn301 hn302]
          show v0 = (op v1 (op (node (node (node v2 v3) v3) v0) (op v1 (node v0 (node v1 v1)))))
          have hn303 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2473, p2474, p2475, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn304 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2476, p2477, p2478, p2479, p2480, p2481, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn305 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2482, p2483, p2484, p2485, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn306 : ¬ c4 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2486, p2487, p2488, p2489, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn303 hn304 hn305 hn306]
          show v0 = (op v1 (op (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1)))))
          have hn307 : ¬ c1 (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2490, p2491, p2492, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn308 : ¬ c2 (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2493, p2494, p2495, p2496, p2497, p2498, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn309 : ¬ c3 (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2499, p2500, p2501, p2502, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn310 : ¬ c4 (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2503, p2504, p2505, p2506, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn307 hn308 hn309 hn310]
          show v0 = (op v1 (node (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1)))))
          have hy311 : c1 v1 (node (node (node (node v2 v3) v3) v0) (node v1 (node v0 (node v1 v1)))) := c1_intro v1 (node (node v2 v3) v3) v0
          rw [op_c1 hy311]
          show v0 = v0
          rfl

end MDLab.TermModel.Af0f0d8b7bc

#print axioms MDLab.TermModel.Af0f0d8b7bc.law
