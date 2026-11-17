/-!
# A term model for  x = ((y*z)*(x*x))*(((y*y)*w)*y)  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A16e9f4922e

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

/-- rule 1:  (node (node X0 X1) (node X2 X2)) * (node (node (node X0 X0) X3) X0)  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (r (l a))) (node (l (r a)) (l (r a)))) ∧ b = (node (node (node (l (l a)) (l (l a))) (r (l b))) (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 X1) (node X2 X2)) ∧ b = (node (node (node X0 X0) X3) X0) :=
  ⟨(l (l a)), (r (l a)), (l (r a)), (r (l b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node X0 X1) (node X2 X2)) (node (node (node X0 X0) X3) X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X1) (node X2 X2)) * (node X0 (node X0 X0))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (l (r a)) (l (r a)))) ∧ b = (node (l (l (l a))) (node (l (l (l a))) (l (l (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node X2 X2)) ∧ b = (node X0 (node X0 X0)) :=
  ⟨(l (l (l a))), (r (l a)), (l (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) X1) (node X2 X2)) (node X0 (node X0 X0)) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node X1 X1)) * (node (node X0 X0) (node (node X0 X0) (node X0 X0)))  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l (r a)))) ∧ b = (node (node (l a) (l a)) (node (node (l a) (l a)) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1, a = (node X0 (node X1 X1)) ∧ b = (node (node X0 X0) (node (node X0 X0) (node X0 X0))) :=
  ⟨(l a), (l (r a)), h.1, h.2⟩

theorem c3_intro (X0 X1 : Tr) : c3 (node X0 (node X1 X1)) (node (node X0 X0) (node (node X0 X0) (node X0 X0))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node X1 X1)) * (node (node (node (node X2 (node X0 X0)) (node X2 (node X0 X0))) X3) (node X2 (node X0 X0)))  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l (r a)))) ∧ b = (node (node (node (node (l (l (l (l b)))) (node (l a) (l a))) (node (l (l (l (l b)))) (node (l a) (l a)))) (r (l b))) (node (l (l (l (l b)))) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 X1)) ∧ b = (node (node (node (node X2 (node X0 X0)) (node X2 (node X0 X0))) X3) (node X2 (node X0 X0))) :=
  ⟨(l a), (l (r a)), (l (l (l (l b)))), (r (l b)), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node X0 (node X1 X1)) (node (node (node (node X2 (node X0 X0)) (node X2 (node X0 X0))) X3) (node X2 (node X0 X0))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r a)) else if c2 a b then (l (r a)) else if c3 a b then (l (r a)) else if c4 a b then (l (r a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 v2) (op v0 v0)) (op (op (op v1 v1) v3) v1)) := by
  by_cases hm1 : c1 v1 v2
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node p1000 p1001) (node p1002 p1002)) = v1 := by grind
    subst e1_0
    have e1_1 : (node (node (node p1000 p1000) p1003) p1000) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op p1002 (op v0 v0)) (op (op (op (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
    have hn2 : ¬ c1 v0 v0 := by
      intro h
      obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn3 : ¬ c2 v0 v0 := by
      intro h
      obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn4 : ¬ c3 v0 v0 := by
      intro h
      obtain ⟨p1015, p1016, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn5 : ¬ c4 v0 v0 := by
      intro h
      obtain ⟨p1017, p1018, p1019, p1020, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn2 hn3 hn4 hn5]
    show v0 = (op (op p1002 (node v0 v0)) (op (op (op (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
    have hn6 : ¬ c1 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1021, p1022, p1023, p1024, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn7 : ¬ c2 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn8 : ¬ c3 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1028, p1029, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c4 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (node p1002 (node v0 v0)) (op (op (op (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
    have hn10 : ¬ c1 (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002)) := by
      intro h
      obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn11 : ¬ c2 (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002)) := by
      intro h
      obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn12 : ¬ c3 (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002)) := by
      intro h
      obtain ⟨p1041, p1042, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn13 : ¬ c4 (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002)) := by
      intro h
      obtain ⟨p1043, p1044, p1045, p1046, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn10 hn11 hn12 hn13]
    show v0 = (op (node p1002 (node v0 v0)) (op (op (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
    by_cases hm14 : c1 (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3
    · obtain ⟨p1047, p1048, p1049, p1050, ea14, eb14⟩ := c1_elim hm14
      have e14_0 : (node (node (node (node p1000 p1000) (node p1000 p1000)) p1050) (node p1000 p1000)) = v3 := by grind
      subst e14_0
      have e14_1 : p1000 = p1001 := by grind
      subst e14_1
      have e14_2 : p1000 = p1002 := by grind
      subst e14_2
      have e14_3 : (node p1000 p1000) = p1047 := by grind
      subst e14_3
      have e14_4 : (node p1000 p1000) = p1048 := by grind
      subst e14_4
      have e14_5 : (node p1000 p1000) = p1049 := by grind
      subst e14_5
      rw [op_c1 hm14]
      show v0 = (op (node p1000 (node v0 v0)) (op (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
      have hn15 : ¬ c1 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
        intro h
        obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c3 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
        intro h
        obtain ⟨p1062, p1063, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c4 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
        intro h
        obtain ⟨p1064, p1065, p1066, p1067, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show v0 = (op (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
      have hn19 : ¬ c1 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
        intro h
        obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn20 : ¬ c2 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
        intro h
        obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy21 : c3 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := c3_intro p1000 v0
      rw [op_c3 hn19 hn20 hy21]
      show v0 = v0
      rfl
    · by_cases hm22 : c2 (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3
      · obtain ⟨p1077, p1078, p1079, ea22, eb22⟩ := c2_elim hm22
        have e22_0 : (node p1000 (node p1000 p1000)) = v3 := by grind
        subst e22_0
        have e22_1 : p1000 = p1001 := by grind
        subst e22_1
        have e22_2 : p1000 = p1002 := by grind
        subst e22_2
        have e22_3 : p1000 = p1077 := by grind
        subst e22_3
        have e22_4 : (node p1000 p1000) = p1078 := by grind
        subst e22_4
        have e22_5 : (node p1000 p1000) = p1079 := by grind
        subst e22_5
        rw [op_c2 hm14 hm22]
        show v0 = (op (node p1000 (node v0 v0)) (op (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
        have hn23 : ¬ c1 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
          intro h
          obtain ⟨p1087, p1088, p1089, p1090, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn24 : ¬ c2 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
          intro h
          obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn25 : ¬ c3 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
          intro h
          obtain ⟨p1094, p1095, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn26 : ¬ c4 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
          intro h
          obtain ⟨p1096, p1097, p1098, p1099, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn23 hn24 hn25 hn26]
        show v0 = (op (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
        have hn27 : ¬ c1 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
          intro h
          obtain ⟨p1100, p1101, p1102, p1103, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn28 : ¬ c2 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
          intro h
          obtain ⟨p1104, p1105, p1106, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy29 : c3 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := c3_intro p1000 v0
        rw [op_c3 hn27 hn28 hy29]
        show v0 = v0
        rfl
      · by_cases hm30 : c3 (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3
        · obtain ⟨p1109, p1110, ea30, eb30⟩ := c3_elim hm30
          have e30_0 : (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))) (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))))) = v3 := by grind
          subst e30_0
          have e30_1 : p1000 = p1001 := by grind
          subst e30_1
          have e30_2 : p1000 = p1002 := by grind
          subst e30_2
          have e30_3 : (node (node p1000 p1000) (node p1000 p1000)) = p1109 := by grind
          subst e30_3
          have e30_4 : (node p1000 p1000) = p1110 := by grind
          subst e30_4
          rw [op_c3 hm14 hm22 hm30]
          show v0 = (op (node p1000 (node v0 v0)) (op (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
          have hn31 : ¬ c1 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
            intro h
            obtain ⟨p1120, p1121, p1122, p1123, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn32 : ¬ c2 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
            intro h
            obtain ⟨p1124, p1125, p1126, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn33 : ¬ c3 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
            intro h
            obtain ⟨p1127, p1128, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn34 : ¬ c4 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
            intro h
            obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn31 hn32 hn33 hn34]
          show v0 = (op (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
          have hn35 : ¬ c1 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
            intro h
            obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn36 : ¬ c2 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
            intro h
            obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy37 : c3 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := c3_intro p1000 v0
          rw [op_c3 hn35 hn36 hy37]
          show v0 = v0
          rfl
        · by_cases hm38 : c4 (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3
          · obtain ⟨p1142, p1143, p1144, p1145, ea38, eb38⟩ := c4_elim hm38
            have e38_0 : (node (node (node (node p1144 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000)))) (node p1144 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))))) p1145) (node p1144 (node (node (node p1000 p1000) (node p1000 p1000)) (node (node p1000 p1000) (node p1000 p1000))))) = v3 := by grind
            subst e38_0
            have e38_1 : p1000 = p1001 := by grind
            subst e38_1
            have e38_2 : p1000 = p1002 := by grind
            subst e38_2
            have e38_3 : (node (node p1000 p1000) (node p1000 p1000)) = p1142 := by grind
            subst e38_3
            have e38_4 : (node p1000 p1000) = p1143 := by grind
            subst e38_4
            rw [op_c4 hm14 hm22 hm30 hm38]
            show v0 = (op (node p1000 (node v0 v0)) (op (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
            have hn39 : ¬ c1 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
              intro h
              obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn40 : ¬ c2 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
              intro h
              obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn41 : ¬ c3 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
              intro h
              obtain ⟨p1166, p1167, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn42 : ¬ c4 (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000)) := by
              intro h
              obtain ⟨p1168, p1169, p1170, p1171, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn39 hn40 hn41 hn42]
            show v0 = (op (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))))
            have hn43 : ¬ c1 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
              intro h
              obtain ⟨p1172, p1173, p1174, p1175, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn44 : ¬ c2 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := by
              intro h
              obtain ⟨p1176, p1177, p1178, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy45 : c3 (node p1000 (node v0 v0)) (node (node p1000 p1000) (node (node p1000 p1000) (node p1000 p1000))) := c3_intro p1000 v0
            rw [op_c3 hn43 hn44 hy45]
            show v0 = v0
            rfl
          · rw [op_free hm14 hm22 hm30 hm38]
            show v0 = (op (node p1002 (node v0 v0)) (op (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
            have hn46 : ¬ c1 (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002)) := by
              intro h
              obtain ⟨p1181, p1182, p1183, p1184, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn47 : ¬ c2 (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002)) := by
              intro h
              obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn48 : ¬ c3 (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002)) := by
              intro h
              obtain ⟨p1188, p1189, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn49 : ¬ c4 (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002)) := by
              intro h
              obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn46 hn47 hn48 hn49]
            show v0 = (op (node p1002 (node v0 v0)) (node (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))))
            have hn50 : ¬ c1 (node p1002 (node v0 v0)) (node (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))) := by
              intro h
              obtain ⟨p1194, p1195, p1196, p1197, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn51 : ¬ c2 (node p1002 (node v0 v0)) (node (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))) := by
              intro h
              obtain ⟨p1198, p1199, p1200, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn52 : ¬ c3 (node p1002 (node v0 v0)) (node (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))) := by
              intro h
              obtain ⟨p1201, p1202, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy53 : c4 (node p1002 (node v0 v0)) (node (node (node (node (node p1000 p1001) (node p1002 p1002)) (node (node p1000 p1001) (node p1002 p1002))) v3) (node (node p1000 p1001) (node p1002 p1002))) := c4_intro p1002 v0 (node p1000 p1001) v3
            rw [op_c4 hn50 hn51 hn52 hy53]
            show v0 = v0
            rfl
  · by_cases hm54 : c2 v1 v2
    · obtain ⟨p1207, p1208, p1209, ea54, eb54⟩ := c2_elim hm54
      have e54_0 : (node (node (node p1207 p1207) p1208) (node p1209 p1209)) = v1 := by grind
      subst e54_0
      have e54_1 : (node p1207 (node p1207 p1207)) = v2 := by grind
      subst e54_1
      rw [op_c2 hm1 hm54]
      show v0 = (op (op p1209 (op v0 v0)) (op (op (op (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
      have hn55 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn56 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1221, p1222, p1223, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn57 : ¬ c3 v0 v0 := by
        intro h
        obtain ⟨p1224, p1225, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn58 : ¬ c4 v0 v0 := by
        intro h
        obtain ⟨p1226, p1227, p1228, p1229, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn55 hn56 hn57 hn58]
      show v0 = (op (op p1209 (node v0 v0)) (op (op (op (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
      have hn59 : ¬ c1 p1209 (node v0 v0) := by
        intro h
        obtain ⟨p1230, p1231, p1232, p1233, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn60 : ¬ c2 p1209 (node v0 v0) := by
        intro h
        obtain ⟨p1234, p1235, p1236, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn61 : ¬ c3 p1209 (node v0 v0) := by
        intro h
        obtain ⟨p1237, p1238, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn62 : ¬ c4 p1209 (node v0 v0) := by
        intro h
        obtain ⟨p1239, p1240, p1241, p1242, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn59 hn60 hn61 hn62]
      show v0 = (op (node p1209 (node v0 v0)) (op (op (op (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
      have hn63 : ¬ c1 (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
        intro h
        obtain ⟨p1243, p1244, p1245, p1246, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn64 : ¬ c2 (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
        intro h
        obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn65 : ¬ c3 (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
        intro h
        obtain ⟨p1250, p1251, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn66 : ¬ c4 (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
        intro h
        obtain ⟨p1252, p1253, p1254, p1255, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn63 hn64 hn65 hn66]
      show v0 = (op (node p1209 (node v0 v0)) (op (op (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
      by_cases hm67 : c1 (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3
      · obtain ⟨p1256, p1257, p1258, p1259, ea67, eb67⟩ := c1_elim hm67
        have e67_0 : (node (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) p1259) (node (node p1207 p1207) (node p1207 p1207))) = v3 := by grind
        subst e67_0
        have e67_1 : (node p1207 p1207) = p1208 := by grind
        subst e67_1
        have e67_2 : (node p1207 p1207) = p1209 := by grind
        subst e67_2
        have e67_3 : (node (node p1207 p1207) (node p1207 p1207)) = p1256 := by grind
        subst e67_3
        have e67_4 : (node (node p1207 p1207) (node p1207 p1207)) = p1257 := by grind
        subst e67_4
        have e67_5 : (node (node p1207 p1207) (node p1207 p1207)) = p1258 := by grind
        subst e67_5
        rw [op_c1 hm67]
        show v0 = (op (node (node p1207 p1207) (node v0 v0)) (op (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
        have hn68 : ¬ c1 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
          intro h
          obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn69 : ¬ c2 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
          intro h
          obtain ⟨p1272, p1273, p1274, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn70 : ¬ c3 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
          intro h
          obtain ⟨p1275, p1276, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn71 : ¬ c4 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
          intro h
          obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn68 hn69 hn70 hn71]
        show v0 = (op (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
        have hn72 : ¬ c1 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
          intro h
          obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn73 : ¬ c2 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
          intro h
          obtain ⟨p1285, p1286, p1287, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy74 : c3 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := c3_intro (node p1207 p1207) v0
        rw [op_c3 hn72 hn73 hy74]
        show v0 = v0
        rfl
      · by_cases hm75 : c2 (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3
        · obtain ⟨p1290, p1291, p1292, ea75, eb75⟩ := c2_elim hm75
          have e75_0 : (node (node p1207 p1207) (node (node p1207 p1207) (node p1207 p1207))) = v3 := by grind
          subst e75_0
          have e75_1 : (node p1207 p1207) = p1208 := by grind
          subst e75_1
          have e75_2 : (node p1207 p1207) = p1209 := by grind
          subst e75_2
          have e75_3 : (node p1207 p1207) = p1290 := by grind
          subst e75_3
          have e75_4 : (node (node p1207 p1207) (node p1207 p1207)) = p1291 := by grind
          subst e75_4
          have e75_5 : (node (node p1207 p1207) (node p1207 p1207)) = p1292 := by grind
          subst e75_5
          rw [op_c2 hm67 hm75]
          show v0 = (op (node (node p1207 p1207) (node v0 v0)) (op (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
          have hn76 : ¬ c1 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
            intro h
            obtain ⟨p1304, p1305, p1306, p1307, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn77 : ¬ c2 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
            intro h
            obtain ⟨p1308, p1309, p1310, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn78 : ¬ c3 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
            intro h
            obtain ⟨p1311, p1312, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn79 : ¬ c4 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
            intro h
            obtain ⟨p1313, p1314, p1315, p1316, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn76 hn77 hn78 hn79]
          show v0 = (op (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
          have hn80 : ¬ c1 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
            intro h
            obtain ⟨p1317, p1318, p1319, p1320, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn81 : ¬ c2 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
            intro h
            obtain ⟨p1321, p1322, p1323, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy82 : c3 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := c3_intro (node p1207 p1207) v0
          rw [op_c3 hn80 hn81 hy82]
          show v0 = v0
          rfl
        · by_cases hm83 : c3 (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3
          · obtain ⟨p1326, p1327, ea83, eb83⟩ := c3_elim hm83
            have e83_0 : (node (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))) = v3 := by grind
            subst e83_0
            have e83_1 : (node p1207 p1207) = p1208 := by grind
            subst e83_1
            have e83_2 : (node p1207 p1207) = p1209 := by grind
            subst e83_2
            have e83_3 : (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) = p1326 := by grind
            subst e83_3
            have e83_4 : (node (node p1207 p1207) (node p1207 p1207)) = p1327 := by grind
            subst e83_4
            rw [op_c3 hm67 hm75 hm83]
            show v0 = (op (node (node p1207 p1207) (node v0 v0)) (op (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
            have hn84 : ¬ c1 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
              intro h
              obtain ⟨p1341, p1342, p1343, p1344, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn85 : ¬ c2 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
              intro h
              obtain ⟨p1345, p1346, p1347, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn86 : ¬ c3 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
              intro h
              obtain ⟨p1348, p1349, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn87 : ¬ c4 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
              intro h
              obtain ⟨p1350, p1351, p1352, p1353, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn84 hn85 hn86 hn87]
            show v0 = (op (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
            have hn88 : ¬ c1 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
              intro h
              obtain ⟨p1354, p1355, p1356, p1357, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn89 : ¬ c2 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
              intro h
              obtain ⟨p1358, p1359, p1360, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy90 : c3 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := c3_intro (node p1207 p1207) v0
            rw [op_c3 hn88 hn89 hy90]
            show v0 = v0
            rfl
          · by_cases hm91 : c4 (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3
            · obtain ⟨p1363, p1364, p1365, p1366, ea91, eb91⟩ := c4_elim hm91
              have e91_0 : (node (node (node (node p1365 (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))))) (node p1365 (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))) p1366) (node p1365 (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))) = v3 := by grind
              subst e91_0
              have e91_1 : (node p1207 p1207) = p1208 := by grind
              subst e91_1
              have e91_2 : (node p1207 p1207) = p1209 := by grind
              subst e91_2
              have e91_3 : (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) = p1363 := by grind
              subst e91_3
              have e91_4 : (node (node p1207 p1207) (node p1207 p1207)) = p1364 := by grind
              subst e91_4
              rw [op_c4 hm67 hm75 hm83 hm91]
              show v0 = (op (node (node p1207 p1207) (node v0 v0)) (op (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
              have hn92 : ¬ c1 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
                intro h
                obtain ⟨p1384, p1385, p1386, p1387, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn93 : ¬ c2 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
                intro h
                obtain ⟨p1388, p1389, p1390, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn94 : ¬ c3 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
                intro h
                obtain ⟨p1391, p1392, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn95 : ¬ c4 (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) := by
                intro h
                obtain ⟨p1393, p1394, p1395, p1396, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn92 hn93 hn94 hn95]
              show v0 = (op (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))))
              have hn96 : ¬ c1 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
                intro h
                obtain ⟨p1397, p1398, p1399, p1400, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn97 : ¬ c2 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := by
                intro h
                obtain ⟨p1401, p1402, p1403, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy98 : c3 (node (node p1207 p1207) (node v0 v0)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207)))) := c3_intro (node p1207 p1207) v0
              rw [op_c3 hn96 hn97 hy98]
              show v0 = v0
              rfl
            · rw [op_free hm67 hm75 hm83 hm91]
              show v0 = (op (node p1209 (node v0 v0)) (op (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
              have hn99 : ¬ c1 (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
                intro h
                obtain ⟨p1406, p1407, p1408, p1409, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn100 : ¬ c2 (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
                intro h
                obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn101 : ¬ c3 (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
                intro h
                obtain ⟨p1413, p1414, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn102 : ¬ c4 (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209)) := by
                intro h
                obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn99 hn100 hn101 hn102]
              show v0 = (op (node p1209 (node v0 v0)) (node (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))))
              have hn103 : ¬ c1 (node p1209 (node v0 v0)) (node (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) := by
                intro h
                obtain ⟨p1419, p1420, p1421, p1422, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn104 : ¬ c2 (node p1209 (node v0 v0)) (node (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) := by
                intro h
                obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn105 : ¬ c3 (node p1209 (node v0 v0)) (node (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) := by
                intro h
                obtain ⟨p1426, p1427, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy106 : c4 (node p1209 (node v0 v0)) (node (node (node (node (node (node p1207 p1207) p1208) (node p1209 p1209)) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) v3) (node (node (node p1207 p1207) p1208) (node p1209 p1209))) := c4_intro p1209 v0 (node (node p1207 p1207) p1208) v3
              rw [op_c4 hn103 hn104 hn105 hy106]
              show v0 = v0
              rfl
    · by_cases hm107 : c3 v1 v2
      · obtain ⟨p1432, p1433, ea107, eb107⟩ := c3_elim hm107
        have e107_0 : (node p1432 (node p1433 p1433)) = v1 := by grind
        subst e107_0
        have e107_1 : (node (node p1432 p1432) (node (node p1432 p1432) (node p1432 p1432))) = v2 := by grind
        subst e107_1
        rw [op_c3 hm1 hm54 hm107]
        show v0 = (op (op p1433 (op v0 v0)) (op (op (op (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
        have hn108 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn109 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn110 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1450, p1451, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn111 : ¬ c4 v0 v0 := by
          intro h
          obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn108 hn109 hn110 hn111]
        show v0 = (op (op p1433 (node v0 v0)) (op (op (op (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
        have hn112 : ¬ c1 p1433 (node v0 v0) := by
          intro h
          obtain ⟨p1456, p1457, p1458, p1459, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn113 : ¬ c2 p1433 (node v0 v0) := by
          intro h
          obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn114 : ¬ c3 p1433 (node v0 v0) := by
          intro h
          obtain ⟨p1463, p1464, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn115 : ¬ c4 p1433 (node v0 v0) := by
          intro h
          obtain ⟨p1465, p1466, p1467, p1468, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn112 hn113 hn114 hn115]
        show v0 = (op (node p1433 (node v0 v0)) (op (op (op (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
        have hn116 : ¬ c1 (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433)) := by
          intro h
          obtain ⟨p1469, p1470, p1471, p1472, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn117 : ¬ c2 (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433)) := by
          intro h
          obtain ⟨p1473, p1474, p1475, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn118 : ¬ c3 (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433)) := by
          intro h
          obtain ⟨p1476, p1477, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn119 : ¬ c4 (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433)) := by
          intro h
          obtain ⟨p1478, p1479, p1480, p1481, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn116 hn117 hn118 hn119]
        show v0 = (op (node p1433 (node v0 v0)) (op (op (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
        by_cases hm120 : c1 (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3
        · obtain ⟨p1482, p1483, p1484, p1485, ea120, eb120⟩ := c1_elim hm120
          have e120_0 : (node (node (node (node p1433 p1433) (node p1433 p1433)) p1485) (node p1433 p1433)) = v3 := by grind
          subst e120_0
          have e120_1 : (node p1433 p1433) = p1432 := by grind
          subst e120_1
          have e120_2 : (node p1433 p1433) = p1482 := by grind
          subst e120_2
          have e120_3 : (node p1433 p1433) = p1483 := by grind
          subst e120_3
          have e120_4 : (node p1433 p1433) = p1484 := by grind
          subst e120_4
          rw [op_c1 hm120]
          show v0 = (op (node p1433 (node v0 v0)) (op (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
          have hn121 : ¬ c1 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
            intro h
            obtain ⟨p1497, p1498, p1499, p1500, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn122 : ¬ c2 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
            intro h
            obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn123 : ¬ c3 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
            intro h
            obtain ⟨p1504, p1505, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn124 : ¬ c4 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
            intro h
            obtain ⟨p1506, p1507, p1508, p1509, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn121 hn122 hn123 hn124]
          show v0 = (op (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
          have hn125 : ¬ c1 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
            intro h
            obtain ⟨p1510, p1511, p1512, p1513, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn126 : ¬ c2 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
            intro h
            obtain ⟨p1514, p1515, p1516, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy127 : c3 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := c3_intro p1433 v0
          rw [op_c3 hn125 hn126 hy127]
          show v0 = v0
          rfl
        · by_cases hm128 : c2 (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3
          · obtain ⟨p1519, p1520, p1521, ea128, eb128⟩ := c2_elim hm128
            have e128_0 : (node p1433 (node p1433 p1433)) = v3 := by grind
            subst e128_0
            have e128_1 : (node p1433 p1433) = p1432 := by grind
            subst e128_1
            have e128_2 : p1433 = p1519 := by grind
            subst e128_2
            have e128_3 : (node p1433 p1433) = p1520 := by grind
            subst e128_3
            have e128_4 : (node p1433 p1433) = p1521 := by grind
            subst e128_4
            rw [op_c2 hm120 hm128]
            show v0 = (op (node p1433 (node v0 v0)) (op (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
            have hn129 : ¬ c1 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
              intro h
              obtain ⟨p1536, p1537, p1538, p1539, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn130 : ¬ c2 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
              intro h
              obtain ⟨p1540, p1541, p1542, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn131 : ¬ c3 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
              intro h
              obtain ⟨p1543, p1544, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn132 : ¬ c4 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
              intro h
              obtain ⟨p1545, p1546, p1547, p1548, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn129 hn130 hn131 hn132]
            show v0 = (op (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
            have hn133 : ¬ c1 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
              intro h
              obtain ⟨p1549, p1550, p1551, p1552, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn134 : ¬ c2 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
              intro h
              obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy135 : c3 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := c3_intro p1433 v0
            rw [op_c3 hn133 hn134 hy135]
            show v0 = v0
            rfl
          · by_cases hm136 : c3 (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3
            · obtain ⟨p1558, p1559, ea136, eb136⟩ := c3_elim hm136
              have e136_0 : (node (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433))) (node (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433))) (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433))))) = v3 := by grind
              subst e136_0
              have e136_1 : (node p1433 p1433) = p1432 := by grind
              subst e136_1
              have e136_2 : (node (node p1433 p1433) (node p1433 p1433)) = p1558 := by grind
              subst e136_2
              have e136_3 : (node p1433 p1433) = p1559 := by grind
              subst e136_3
              rw [op_c3 hm120 hm128 hm136]
              show v0 = (op (node p1433 (node v0 v0)) (op (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
              have hn137 : ¬ c1 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                intro h
                obtain ⟨p1576, p1577, p1578, p1579, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn138 : ¬ c2 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                intro h
                obtain ⟨p1580, p1581, p1582, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn139 : ¬ c3 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                intro h
                obtain ⟨p1583, p1584, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn140 : ¬ c4 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                intro h
                obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn137 hn138 hn139 hn140]
              show v0 = (op (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
              have hn141 : ¬ c1 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
                intro h
                obtain ⟨p1589, p1590, p1591, p1592, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn142 : ¬ c2 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
                intro h
                obtain ⟨p1593, p1594, p1595, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy143 : c3 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := c3_intro p1433 v0
              rw [op_c3 hn141 hn142 hy143]
              show v0 = v0
              rfl
            · by_cases hm144 : c4 (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3
              · obtain ⟨p1598, p1599, p1600, p1601, ea144, eb144⟩ := c4_elim hm144
                have e144_0 : (node (node (node (node p1600 (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433)))) (node p1600 (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433))))) p1601) (node p1600 (node (node (node p1433 p1433) (node p1433 p1433)) (node (node p1433 p1433) (node p1433 p1433))))) = v3 := by grind
                subst e144_0
                have e144_1 : (node p1433 p1433) = p1432 := by grind
                subst e144_1
                have e144_2 : (node (node p1433 p1433) (node p1433 p1433)) = p1598 := by grind
                subst e144_2
                have e144_3 : (node p1433 p1433) = p1599 := by grind
                subst e144_3
                rw [op_c4 hm120 hm128 hm136 hm144]
                show v0 = (op (node p1433 (node v0 v0)) (op (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
                have hn145 : ¬ c1 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1622, p1623, p1624, p1625, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn146 : ¬ c2 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1626, p1627, p1628, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn147 : ¬ c3 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1629, p1630, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn148 : ¬ c4 (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn145 hn146 hn147 hn148]
                show v0 = (op (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))))
                have hn149 : ¬ c1 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
                  intro h
                  obtain ⟨p1635, p1636, p1637, p1638, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn150 : ¬ c2 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := by
                  intro h
                  obtain ⟨p1639, p1640, p1641, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy151 : c3 (node p1433 (node v0 v0)) (node (node p1433 p1433) (node (node p1433 p1433) (node p1433 p1433))) := c3_intro p1433 v0
                rw [op_c3 hn149 hn150 hy151]
                show v0 = v0
                rfl
              · rw [op_free hm120 hm128 hm136 hm144]
                show v0 = (op (node p1433 (node v0 v0)) (op (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
                have hn152 : ¬ c1 (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1644, p1645, p1646, p1647, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn153 : ¬ c2 (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1648, p1649, p1650, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn154 : ¬ c3 (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1651, p1652, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn155 : ¬ c4 (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433)) := by
                  intro h
                  obtain ⟨p1653, p1654, p1655, p1656, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn152 hn153 hn154 hn155]
                show v0 = (op (node p1433 (node v0 v0)) (node (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))))
                have hn156 : ¬ c1 (node p1433 (node v0 v0)) (node (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))) := by
                  intro h
                  obtain ⟨p1657, p1658, p1659, p1660, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn157 : ¬ c2 (node p1433 (node v0 v0)) (node (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))) := by
                  intro h
                  obtain ⟨p1661, p1662, p1663, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn158 : ¬ c3 (node p1433 (node v0 v0)) (node (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))) := by
                  intro h
                  obtain ⟨p1664, p1665, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy159 : c4 (node p1433 (node v0 v0)) (node (node (node (node p1432 (node p1433 p1433)) (node p1432 (node p1433 p1433))) v3) (node p1432 (node p1433 p1433))) := c4_intro p1433 v0 p1432 v3
                rw [op_c4 hn156 hn157 hn158 hy159]
                show v0 = v0
                rfl
      · by_cases hm160 : c4 v1 v2
        · obtain ⟨p1670, p1671, p1672, p1673, ea160, eb160⟩ := c4_elim hm160
          have e160_0 : (node p1670 (node p1671 p1671)) = v1 := by grind
          subst e160_0
          have e160_1 : (node (node (node (node p1672 (node p1670 p1670)) (node p1672 (node p1670 p1670))) p1673) (node p1672 (node p1670 p1670))) = v2 := by grind
          subst e160_1
          rw [op_c4 hm1 hm54 hm107 hm160]
          show v0 = (op (op p1671 (op v0 v0)) (op (op (op (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
          have hn161 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1687, p1688, p1689, p1690, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn162 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1691, p1692, p1693, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn163 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1694, p1695, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn164 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1696, p1697, p1698, p1699, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn161 hn162 hn163 hn164]
          show v0 = (op (op p1671 (node v0 v0)) (op (op (op (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
          have hn165 : ¬ c1 p1671 (node v0 v0) := by
            intro h
            obtain ⟨p1700, p1701, p1702, p1703, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn166 : ¬ c2 p1671 (node v0 v0) := by
            intro h
            obtain ⟨p1704, p1705, p1706, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn167 : ¬ c3 p1671 (node v0 v0) := by
            intro h
            obtain ⟨p1707, p1708, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn168 : ¬ c4 p1671 (node v0 v0) := by
            intro h
            obtain ⟨p1709, p1710, p1711, p1712, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn165 hn166 hn167 hn168]
          show v0 = (op (node p1671 (node v0 v0)) (op (op (op (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
          have hn169 : ¬ c1 (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671)) := by
            intro h
            obtain ⟨p1713, p1714, p1715, p1716, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn170 : ¬ c2 (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671)) := by
            intro h
            obtain ⟨p1717, p1718, p1719, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn171 : ¬ c3 (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671)) := by
            intro h
            obtain ⟨p1720, p1721, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn172 : ¬ c4 (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671)) := by
            intro h
            obtain ⟨p1722, p1723, p1724, p1725, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn169 hn170 hn171 hn172]
          show v0 = (op (node p1671 (node v0 v0)) (op (op (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
          by_cases hm173 : c1 (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3
          · obtain ⟨p1726, p1727, p1728, p1729, ea173, eb173⟩ := c1_elim hm173
            have e173_0 : (node (node (node (node p1671 p1671) (node p1671 p1671)) p1729) (node p1671 p1671)) = v3 := by grind
            subst e173_0
            have e173_1 : (node p1671 p1671) = p1670 := by grind
            subst e173_1
            have e173_2 : (node p1671 p1671) = p1726 := by grind
            subst e173_2
            have e173_3 : (node p1671 p1671) = p1727 := by grind
            subst e173_3
            have e173_4 : (node p1671 p1671) = p1728 := by grind
            subst e173_4
            rw [op_c1 hm173]
            show v0 = (op (node p1671 (node v0 v0)) (op (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
            have hn174 : ¬ c1 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
              intro h
              obtain ⟨p1743, p1744, p1745, p1746, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn175 : ¬ c2 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
              intro h
              obtain ⟨p1747, p1748, p1749, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn176 : ¬ c3 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
              intro h
              obtain ⟨p1750, p1751, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn177 : ¬ c4 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
              intro h
              obtain ⟨p1752, p1753, p1754, p1755, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn174 hn175 hn176 hn177]
            show v0 = (op (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
            have hn178 : ¬ c1 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
              intro h
              obtain ⟨p1756, p1757, p1758, p1759, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn179 : ¬ c2 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
              intro h
              obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy180 : c3 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := c3_intro p1671 v0
            rw [op_c3 hn178 hn179 hy180]
            show v0 = v0
            rfl
          · by_cases hm181 : c2 (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3
            · obtain ⟨p1765, p1766, p1767, ea181, eb181⟩ := c2_elim hm181
              have e181_0 : (node p1671 (node p1671 p1671)) = v3 := by grind
              subst e181_0
              have e181_1 : (node p1671 p1671) = p1670 := by grind
              subst e181_1
              have e181_2 : p1671 = p1765 := by grind
              subst e181_2
              have e181_3 : (node p1671 p1671) = p1766 := by grind
              subst e181_3
              have e181_4 : (node p1671 p1671) = p1767 := by grind
              subst e181_4
              rw [op_c2 hm173 hm181]
              show v0 = (op (node p1671 (node v0 v0)) (op (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
              have hn182 : ¬ c1 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                intro h
                obtain ⟨p1784, p1785, p1786, p1787, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn183 : ¬ c2 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                intro h
                obtain ⟨p1788, p1789, p1790, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn184 : ¬ c3 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                intro h
                obtain ⟨p1791, p1792, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn185 : ¬ c4 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                intro h
                obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn182 hn183 hn184 hn185]
              show v0 = (op (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
              have hn186 : ¬ c1 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn187 : ¬ c2 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                intro h
                obtain ⟨p1801, p1802, p1803, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy188 : c3 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := c3_intro p1671 v0
              rw [op_c3 hn186 hn187 hy188]
              show v0 = v0
              rfl
            · by_cases hm189 : c3 (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3
              · obtain ⟨p1806, p1807, ea189, eb189⟩ := c3_elim hm189
                have e189_0 : (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671))) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671))))) = v3 := by grind
                subst e189_0
                have e189_1 : (node p1671 p1671) = p1670 := by grind
                subst e189_1
                have e189_2 : (node (node p1671 p1671) (node p1671 p1671)) = p1806 := by grind
                subst e189_2
                have e189_3 : (node p1671 p1671) = p1807 := by grind
                subst e189_3
                rw [op_c3 hm173 hm181 hm189]
                show v0 = (op (node p1671 (node v0 v0)) (op (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
                have hn190 : ¬ c1 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                  intro h
                  obtain ⟨p1826, p1827, p1828, p1829, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn191 : ¬ c2 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                  intro h
                  obtain ⟨p1830, p1831, p1832, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn192 : ¬ c3 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                  intro h
                  obtain ⟨p1833, p1834, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn193 : ¬ c4 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                  intro h
                  obtain ⟨p1835, p1836, p1837, p1838, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn190 hn191 hn192 hn193]
                show v0 = (op (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
                have hn194 : ¬ c1 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                  intro h
                  obtain ⟨p1839, p1840, p1841, p1842, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn195 : ¬ c2 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                  intro h
                  obtain ⟨p1843, p1844, p1845, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy196 : c3 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := c3_intro p1671 v0
                rw [op_c3 hn194 hn195 hy196]
                show v0 = v0
                rfl
              · by_cases hm197 : c4 (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3
                · obtain ⟨p1848, p1849, p1850, p1851, ea197, eb197⟩ := c4_elim hm197
                  have e197_0 : (node (node (node (node p1850 (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671)))) (node p1850 (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671))))) p1851) (node p1850 (node (node (node p1671 p1671) (node p1671 p1671)) (node (node p1671 p1671) (node p1671 p1671))))) = v3 := by grind
                  subst e197_0
                  have e197_1 : (node p1671 p1671) = p1670 := by grind
                  subst e197_1
                  have e197_2 : (node (node p1671 p1671) (node p1671 p1671)) = p1848 := by grind
                  subst e197_2
                  have e197_3 : (node p1671 p1671) = p1849 := by grind
                  subst e197_3
                  rw [op_c4 hm173 hm181 hm189 hm197]
                  show v0 = (op (node p1671 (node v0 v0)) (op (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
                  have hn198 : ¬ c1 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1874, p1875, p1876, p1877, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn199 : ¬ c2 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1878, p1879, p1880, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn200 : ¬ c3 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1881, p1882, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn201 : ¬ c4 (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn198 hn199 hn200 hn201]
                  show v0 = (op (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))))
                  have hn202 : ¬ c1 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                    intro h
                    obtain ⟨p1887, p1888, p1889, p1890, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn203 : ¬ c2 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := by
                    intro h
                    obtain ⟨p1891, p1892, p1893, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy204 : c3 (node p1671 (node v0 v0)) (node (node p1671 p1671) (node (node p1671 p1671) (node p1671 p1671))) := c3_intro p1671 v0
                  rw [op_c3 hn202 hn203 hy204]
                  show v0 = v0
                  rfl
                · rw [op_free hm173 hm181 hm189 hm197]
                  show v0 = (op (node p1671 (node v0 v0)) (op (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
                  have hn205 : ¬ c1 (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1896, p1897, p1898, p1899, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn206 : ¬ c2 (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1900, p1901, p1902, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn207 : ¬ c3 (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1903, p1904, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn208 : ¬ c4 (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671)) := by
                    intro h
                    obtain ⟨p1905, p1906, p1907, p1908, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn205 hn206 hn207 hn208]
                  show v0 = (op (node p1671 (node v0 v0)) (node (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))))
                  have hn209 : ¬ c1 (node p1671 (node v0 v0)) (node (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))) := by
                    intro h
                    obtain ⟨p1909, p1910, p1911, p1912, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn210 : ¬ c2 (node p1671 (node v0 v0)) (node (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))) := by
                    intro h
                    obtain ⟨p1913, p1914, p1915, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn211 : ¬ c3 (node p1671 (node v0 v0)) (node (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))) := by
                    intro h
                    obtain ⟨p1916, p1917, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy212 : c4 (node p1671 (node v0 v0)) (node (node (node (node p1670 (node p1671 p1671)) (node p1670 (node p1671 p1671))) v3) (node p1670 (node p1671 p1671))) := c4_intro p1671 v0 p1670 v3
                  rw [op_c4 hn209 hn210 hn211 hy212]
                  show v0 = v0
                  rfl
        · rw [op_free hm1 hm54 hm107 hm160]
          show v0 = (op (op (node v1 v2) (op v0 v0)) (op (op (op v1 v1) v3) v1))
          have hn213 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1922, p1923, p1924, p1925, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn214 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1926, p1927, p1928, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn215 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1929, p1930, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn216 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn213 hn214 hn215 hn216]
          show v0 = (op (op (node v1 v2) (node v0 v0)) (op (op (op v1 v1) v3) v1))
          have hn217 : ¬ c1 (node v1 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1935, p1936, p1937, p1938, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn218 : ¬ c2 (node v1 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1939, p1940, p1941, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn219 : ¬ c3 (node v1 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1942, p1943, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn220 : ¬ c4 (node v1 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1944, p1945, p1946, p1947, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn217 hn218 hn219 hn220]
          show v0 = (op (node (node v1 v2) (node v0 v0)) (op (op (op v1 v1) v3) v1))
          have hn221 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1948, p1949, p1950, p1951, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn222 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1952, p1953, p1954, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn223 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1955, p1956, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn224 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1957, p1958, p1959, p1960, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn221 hn222 hn223 hn224]
          show v0 = (op (node (node v1 v2) (node v0 v0)) (op (op (node v1 v1) v3) v1))
          by_cases hm225 : c1 (node v1 v1) v3
          · obtain ⟨p1961, p1962, p1963, p1964, ea225, eb225⟩ := c1_elim hm225
            have e225_0 : (node p1963 p1963) = v1 := by grind
            subst e225_0
            have e225_1 : (node (node (node p1963 p1963) p1964) p1963) = v3 := by grind
            subst e225_1
            have e225_2 : p1963 = p1961 := by grind
            subst e225_2
            have e225_3 : p1963 = p1962 := by grind
            subst e225_3
            rw [op_c1 hm225]
            show v0 = (op (node (node (node p1963 p1963) v2) (node v0 v0)) (op p1963 (node p1963 p1963)))
            have hn226 : ¬ c1 p1963 (node p1963 p1963) := by
              intro h
              obtain ⟨p1982, p1983, p1984, p1985, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn227 : ¬ c2 p1963 (node p1963 p1963) := by
              intro h
              obtain ⟨p1986, p1987, p1988, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn228 : ¬ c3 p1963 (node p1963 p1963) := by
              intro h
              obtain ⟨p1989, p1990, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn229 : ¬ c4 p1963 (node p1963 p1963) := by
              intro h
              obtain ⟨p1991, p1992, p1993, p1994, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn226 hn227 hn228 hn229]
            show v0 = (op (node (node (node p1963 p1963) v2) (node v0 v0)) (node p1963 (node p1963 p1963)))
            have hn230 : ¬ c1 (node (node (node p1963 p1963) v2) (node v0 v0)) (node p1963 (node p1963 p1963)) := by
              intro h
              obtain ⟨p1995, p1996, p1997, p1998, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy231 : c2 (node (node (node p1963 p1963) v2) (node v0 v0)) (node p1963 (node p1963 p1963)) := c2_intro p1963 v2 v0
            rw [op_c2 hn230 hy231]
            show v0 = v0
            rfl
          · by_cases hm232 : c2 (node v1 v1) v3
            · obtain ⟨p2002, p2003, p2004, ea232, eb232⟩ := c2_elim hm232
              have e232_0 : (node (node p2002 p2002) (node p2002 p2002)) = v1 := by grind
              subst e232_0
              have e232_1 : (node p2002 (node p2002 p2002)) = v3 := by grind
              subst e232_1
              have e232_2 : (node p2002 p2002) = p2003 := by grind
              subst e232_2
              have e232_3 : (node p2002 p2002) = p2004 := by grind
              subst e232_3
              rw [op_c2 hm225 hm232]
              show v0 = (op (node (node (node (node p2002 p2002) (node p2002 p2002)) v2) (node v0 v0)) (op (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002))))
              have hn233 : ¬ c1 (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002)) := by
                intro h
                obtain ⟨p2025, p2026, p2027, p2028, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn234 : ¬ c2 (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002)) := by
                intro h
                obtain ⟨p2029, p2030, p2031, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn235 : ¬ c3 (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002)) := by
                intro h
                obtain ⟨p2032, p2033, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn236 : ¬ c4 (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002)) := by
                intro h
                obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn233 hn234 hn235 hn236]
              show v0 = (op (node (node (node (node p2002 p2002) (node p2002 p2002)) v2) (node v0 v0)) (node (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002))))
              have hn237 : ¬ c1 (node (node (node (node p2002 p2002) (node p2002 p2002)) v2) (node v0 v0)) (node (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002))) := by
                intro h
                obtain ⟨p2038, p2039, p2040, p2041, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy238 : c2 (node (node (node (node p2002 p2002) (node p2002 p2002)) v2) (node v0 v0)) (node (node p2002 p2002) (node (node p2002 p2002) (node p2002 p2002))) := c2_intro (node p2002 p2002) v2 v0
              rw [op_c2 hn237 hy238]
              show v0 = v0
              rfl
            · by_cases hm239 : c3 (node v1 v1) v3
              · obtain ⟨p2045, p2046, ea239, eb239⟩ := c3_elim hm239
                have e239_0 : (node p2046 p2046) = v1 := by grind
                subst e239_0
                have e239_1 : (node (node (node p2046 p2046) (node p2046 p2046)) (node (node (node p2046 p2046) (node p2046 p2046)) (node (node p2046 p2046) (node p2046 p2046)))) = v3 := by grind
                subst e239_1
                have e239_2 : (node p2046 p2046) = p2045 := by grind
                subst e239_2
                rw [op_c3 hm225 hm232 hm239]
                show v0 = (op (node (node (node p2046 p2046) v2) (node v0 v0)) (op p2046 (node p2046 p2046)))
                have hn240 : ¬ c1 p2046 (node p2046 p2046) := by
                  intro h
                  obtain ⟨p2069, p2070, p2071, p2072, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn241 : ¬ c2 p2046 (node p2046 p2046) := by
                  intro h
                  obtain ⟨p2073, p2074, p2075, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn242 : ¬ c3 p2046 (node p2046 p2046) := by
                  intro h
                  obtain ⟨p2076, p2077, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn243 : ¬ c4 p2046 (node p2046 p2046) := by
                  intro h
                  obtain ⟨p2078, p2079, p2080, p2081, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn240 hn241 hn242 hn243]
                show v0 = (op (node (node (node p2046 p2046) v2) (node v0 v0)) (node p2046 (node p2046 p2046)))
                have hn244 : ¬ c1 (node (node (node p2046 p2046) v2) (node v0 v0)) (node p2046 (node p2046 p2046)) := by
                  intro h
                  obtain ⟨p2082, p2083, p2084, p2085, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy245 : c2 (node (node (node p2046 p2046) v2) (node v0 v0)) (node p2046 (node p2046 p2046)) := c2_intro p2046 v2 v0
                rw [op_c2 hn244 hy245]
                show v0 = v0
                rfl
              · by_cases hm246 : c4 (node v1 v1) v3
                · obtain ⟨p2089, p2090, p2091, p2092, ea246, eb246⟩ := c4_elim hm246
                  have e246_0 : (node p2090 p2090) = v1 := by grind
                  subst e246_0
                  have e246_1 : (node (node (node (node p2091 (node (node p2090 p2090) (node p2090 p2090))) (node p2091 (node (node p2090 p2090) (node p2090 p2090)))) p2092) (node p2091 (node (node p2090 p2090) (node p2090 p2090)))) = v3 := by grind
                  subst e246_1
                  have e246_2 : (node p2090 p2090) = p2089 := by grind
                  subst e246_2
                  rw [op_c4 hm225 hm232 hm239 hm246]
                  show v0 = (op (node (node (node p2090 p2090) v2) (node v0 v0)) (op p2090 (node p2090 p2090)))
                  have hn247 : ¬ c1 p2090 (node p2090 p2090) := by
                    intro h
                    obtain ⟨p2119, p2120, p2121, p2122, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn248 : ¬ c2 p2090 (node p2090 p2090) := by
                    intro h
                    obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn249 : ¬ c3 p2090 (node p2090 p2090) := by
                    intro h
                    obtain ⟨p2126, p2127, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn250 : ¬ c4 p2090 (node p2090 p2090) := by
                    intro h
                    obtain ⟨p2128, p2129, p2130, p2131, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn247 hn248 hn249 hn250]
                  show v0 = (op (node (node (node p2090 p2090) v2) (node v0 v0)) (node p2090 (node p2090 p2090)))
                  have hn251 : ¬ c1 (node (node (node p2090 p2090) v2) (node v0 v0)) (node p2090 (node p2090 p2090)) := by
                    intro h
                    obtain ⟨p2132, p2133, p2134, p2135, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy252 : c2 (node (node (node p2090 p2090) v2) (node v0 v0)) (node p2090 (node p2090 p2090)) := c2_intro p2090 v2 v0
                  rw [op_c2 hn251 hy252]
                  show v0 = v0
                  rfl
                · rw [op_free hm225 hm232 hm239 hm246]
                  show v0 = (op (node (node v1 v2) (node v0 v0)) (op (node (node v1 v1) v3) v1))
                  have hn253 : ¬ c1 (node (node v1 v1) v3) v1 := by
                    intro h
                    obtain ⟨p2139, p2140, p2141, p2142, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn254 : ¬ c2 (node (node v1 v1) v3) v1 := by
                    intro h
                    obtain ⟨p2143, p2144, p2145, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn255 : ¬ c3 (node (node v1 v1) v3) v1 := by
                    intro h
                    obtain ⟨p2146, p2147, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn256 : ¬ c4 (node (node v1 v1) v3) v1 := by
                    intro h
                    obtain ⟨p2148, p2149, p2150, p2151, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn253 hn254 hn255 hn256]
                  show v0 = (op (node (node v1 v2) (node v0 v0)) (node (node (node v1 v1) v3) v1))
                  have hy257 : c1 (node (node v1 v2) (node v0 v0)) (node (node (node v1 v1) v3) v1) := c1_intro v1 v2 v0 v3
                  rw [op_c1 hy257]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A16e9f4922e

#print axioms MDLab.TermModel.A16e9f4922e.law
