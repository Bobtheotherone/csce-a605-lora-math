/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*((w*w)*w)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A9e2f543263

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 (node (node X3 X3) X3)))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (node (node (l (l (r (r b)))) (l (l (r (r b))))) (l (l (r (r b)))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 (node (node X3 X3) X3))) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (l (l (r (r b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 (node (node X3 X3) X3))) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X0) X1) * (node X0 X2)  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (r b))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) X0) X1) (node X0 X2) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) * X1  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (r a))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) ∧ b = X1 :=
  ⟨(l (l (l (l (l (l a)))))), (r (l (l (l a)))), (r a), h, rfl⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) X1 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else if c3 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 (op (op v3 v3) v3)))) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 (op (op v3 v3) v3))))
  have hn4 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn5 : ¬ c2 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1014, p1015, p1016, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c3 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 (op (op v3 v3) v3))))
  have hn7 : ¬ c1 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1020, p1021, p1022, p1023, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c2 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn9 : ¬ c3 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn7 hn8 hn9]
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op (op v3 v3) v3))))
  have hn10 : ¬ c1 v3 v3 := by
    intro h
    obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn11 : ¬ c2 v3 v3 := by
    intro h
    obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn12 : ¬ c3 v3 v3 := by
    intro h
    obtain ⟨p1037, p1038, p1039, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn10 hn11 hn12]
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op (node v3 v3) v3))))
  have hn13 : ¬ c1 (node v3 v3) v3 := by
    intro h
    obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn14 : ¬ c2 (node v3 v3) v3 := by
    intro h
    obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn15 : ¬ c3 (node v3 v3) v3 := by
    intro h
    obtain ⟨p1047, p1048, p1049, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn13 hn14 hn15]
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (node (node v3 v3) v3))))
  by_cases hm16 : c1 v2 (node (node v3 v3) v3)
  · obtain ⟨p1050, p1051, p1052, p1053, ea16, eb16⟩ := c1_elim hm16
    have e16_0 : (node (node (node (node (node p1052 (node (node p1053 p1053) p1053)) (node p1052 (node (node p1053 p1053) p1053))) (node (node p1052 (node (node p1053 p1053) p1053)) (node p1052 (node (node p1053 p1053) p1053)))) (node (node p1052 (node (node p1053 p1053) p1053)) (node p1052 (node (node p1053 p1053) p1053)))) p1051) = v2 := by grind
    subst e16_0
    have e16_1 : (node p1052 (node (node p1053 p1053) p1053)) = v3 := by grind
    subst e16_1
    have e16_2 : (node (node p1052 (node (node p1053 p1053) p1053)) (node p1052 (node (node p1053 p1053) p1053))) = p1050 := by grind
    subst e16_2
    rw [op_c1 hm16]
    show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1051))
    by_cases hm17 : c1 v1 p1051
    · obtain ⟨p1058, p1059, p1060, p1061, ea17, eb17⟩ := c1_elim hm17
      have e17_0 : (node (node (node p1058 p1058) p1058) p1059) = v1 := by grind
      subst e17_0
      have e17_1 : (node p1058 (node p1060 (node (node p1061 p1061) p1061))) = p1051 := by grind
      subst e17_1
      rw [op_c1 hm17]
      show v0 = (op (node (node (node (node (node (node p1058 p1058) p1058) p1059) (node (node (node p1058 p1058) p1058) p1059)) (node (node (node p1058 p1058) p1058) p1059)) v0) p1059)
      have hn18 : ¬ c1 (node (node (node (node (node (node p1058 p1058) p1058) p1059) (node (node (node p1058 p1058) p1058) p1059)) (node (node (node p1058 p1058) p1058) p1059)) v0) p1059 := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn19 : ¬ c2 (node (node (node (node (node (node p1058 p1058) p1058) p1059) (node (node (node p1058 p1058) p1058) p1059)) (node (node (node p1058 p1058) p1058) p1059)) v0) p1059 := by
        intro h
        obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy20 : c3 (node (node (node (node (node (node p1058 p1058) p1058) p1059) (node (node (node p1058 p1058) p1058) p1059)) (node (node (node p1058 p1058) p1058) p1059)) v0) p1059 := c3_intro p1058 p1059 v0
      rw [op_c3 hn18 hn19 hy20]
      show v0 = v0
      rfl
    · by_cases hm21 : c2 v1 p1051
      · obtain ⟨p1076, p1077, p1078, ea21, eb21⟩ := c2_elim hm21
        have e21_0 : (node (node (node p1076 p1076) p1076) p1077) = v1 := by grind
        subst e21_0
        have e21_1 : (node p1076 p1078) = p1051 := by grind
        subst e21_1
        rw [op_c2 hm17 hm21]
        show v0 = (op (node (node (node (node (node (node p1076 p1076) p1076) p1077) (node (node (node p1076 p1076) p1076) p1077)) (node (node (node p1076 p1076) p1076) p1077)) v0) p1077)
        have hn22 : ¬ c1 (node (node (node (node (node (node p1076 p1076) p1076) p1077) (node (node (node p1076 p1076) p1076) p1077)) (node (node (node p1076 p1076) p1076) p1077)) v0) p1077 := by
          intro h
          obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn23 : ¬ c2 (node (node (node (node (node (node p1076 p1076) p1076) p1077) (node (node (node p1076 p1076) p1076) p1077)) (node (node (node p1076 p1076) p1076) p1077)) v0) p1077 := by
          intro h
          obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy24 : c3 (node (node (node (node (node (node p1076 p1076) p1076) p1077) (node (node (node p1076 p1076) p1076) p1077)) (node (node (node p1076 p1076) p1076) p1077)) v0) p1077 := c3_intro p1076 p1077 v0
        rw [op_c3 hn22 hn23 hy24]
        show v0 = v0
        rfl
      · by_cases hm25 : c3 v1 p1051
        · obtain ⟨p1096, p1097, p1098, ea25, eb25⟩ := c3_elim hm25
          have e25_0 : (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098) = v1 := by grind
          subst e25_0
          have e25_1 : p1051 = p1097 := by grind
          subst e25_1
          rw [op_c3 hm17 hm21 hm25]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) v0) p1098)
          have hn26 : ¬ c1 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) v0) p1098 := by
            intro h
            obtain ⟨p1109, p1110, p1111, p1112, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn27 : ¬ c2 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) v0) p1098 := by
            intro h
            obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy28 : c3 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) p1098)) v0) p1098 := c3_intro (node (node (node p1096 p1096) p1096) p1051) p1098 v0
          rw [op_c3 hn26 hn27 hy28]
          show v0 = v0
          rfl
        · rw [op_free hm17 hm21 hm25]
          show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1051))
          by_cases hm29 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1051)
          · obtain ⟨p1119, p1120, p1121, p1122, ea29, eb29⟩ := c1_elim hm29
            have e29_0 : (node p1121 (node (node p1122 p1122) p1122)) = p1051 := by grind
            subst e29_0
            have e29_1 : v1 = p1119 := by grind
            subst e29_1
            have e29_2 : v0 = p1120 := by grind
            subst e29_2
            rw [op_c1 hm29]
            show v0 = v0
            rfl
          · have hy30 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1051) := c2_intro v1 v0 p1051
            rw [op_c2 hm29 hy30]
            show v0 = v0
            rfl
  · by_cases hm31 : c2 v2 (node (node v3 v3) v3)
    · obtain ⟨p1140, p1141, p1142, ea31, eb31⟩ := c2_elim hm31
      have e31_0 : (node (node (node (node v3 v3) (node v3 v3)) (node v3 v3)) p1141) = v2 := by grind
      subst e31_0
      have e31_1 : (node v3 v3) = p1140 := by grind
      subst e31_1
      have e31_2 : v3 = p1142 := by grind
      subst e31_2
      rw [op_c2 hm16 hm31]
      show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1141))
      by_cases hm32 : c1 v1 p1141
      · obtain ⟨p1150, p1151, p1152, p1153, ea32, eb32⟩ := c1_elim hm32
        have e32_0 : (node (node (node p1150 p1150) p1150) p1151) = v1 := by grind
        subst e32_0
        have e32_1 : (node p1150 (node p1152 (node (node p1153 p1153) p1153))) = p1141 := by grind
        subst e32_1
        rw [op_c1 hm32]
        show v0 = (op (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151)
        have hn33 : ¬ c1 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := by
          intro h
          obtain ⟨p1162, p1163, p1164, p1165, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn34 : ¬ c2 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := by
          intro h
          obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy35 : c3 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := c3_intro p1150 p1151 v0
        rw [op_c3 hn33 hn34 hy35]
        show v0 = v0
        rfl
      · by_cases hm36 : c2 v1 p1141
        · obtain ⟨p1172, p1173, p1174, ea36, eb36⟩ := c2_elim hm36
          have e36_0 : (node (node (node p1172 p1172) p1172) p1173) = v1 := by grind
          subst e36_0
          have e36_1 : (node p1172 p1174) = p1141 := by grind
          subst e36_1
          rw [op_c2 hm32 hm36]
          show v0 = (op (node (node (node (node (node (node p1172 p1172) p1172) p1173) (node (node (node p1172 p1172) p1172) p1173)) (node (node (node p1172 p1172) p1172) p1173)) v0) p1173)
          have hn37 : ¬ c1 (node (node (node (node (node (node p1172 p1172) p1172) p1173) (node (node (node p1172 p1172) p1172) p1173)) (node (node (node p1172 p1172) p1172) p1173)) v0) p1173 := by
            intro h
            obtain ⟨p1186, p1187, p1188, p1189, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn38 : ¬ c2 (node (node (node (node (node (node p1172 p1172) p1172) p1173) (node (node (node p1172 p1172) p1172) p1173)) (node (node (node p1172 p1172) p1172) p1173)) v0) p1173 := by
            intro h
            obtain ⟨p1190, p1191, p1192, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy39 : c3 (node (node (node (node (node (node p1172 p1172) p1172) p1173) (node (node (node p1172 p1172) p1172) p1173)) (node (node (node p1172 p1172) p1172) p1173)) v0) p1173 := c3_intro p1172 p1173 v0
          rw [op_c3 hn37 hn38 hy39]
          show v0 = v0
          rfl
        · by_cases hm40 : c3 v1 p1141
          · obtain ⟨p1196, p1197, p1198, ea40, eb40⟩ := c3_elim hm40
            have e40_0 : (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198) = v1 := by grind
            subst e40_0
            have e40_1 : p1141 = p1197 := by grind
            subst e40_1
            rw [op_c3 hm32 hm36 hm40]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) v0) p1198)
            have hn41 : ¬ c1 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) v0) p1198 := by
              intro h
              obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn42 : ¬ c2 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) v0) p1198 := by
              intro h
              obtain ⟨p1217, p1218, p1219, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy43 : c3 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) p1198)) v0) p1198 := c3_intro (node (node (node p1196 p1196) p1196) p1141) p1198 v0
            rw [op_c3 hn41 hn42 hy43]
            show v0 = v0
            rfl
          · rw [op_free hm32 hm36 hm40]
            show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1141))
            by_cases hm44 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1141)
            · obtain ⟨p1223, p1224, p1225, p1226, ea44, eb44⟩ := c1_elim hm44
              have e44_0 : (node p1225 (node (node p1226 p1226) p1226)) = p1141 := by grind
              subst e44_0
              have e44_1 : v1 = p1223 := by grind
              subst e44_1
              have e44_2 : v0 = p1224 := by grind
              subst e44_2
              rw [op_c1 hm44]
              show v0 = v0
              rfl
            · have hy45 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1141) := c2_intro v1 v0 p1141
              rw [op_c2 hm44 hy45]
              show v0 = v0
              rfl
    · by_cases hm46 : c3 v2 (node (node v3 v3) v3)
      · obtain ⟨p1248, p1249, p1250, ea46, eb46⟩ := c3_elim hm46
        have e46_0 : (node (node (node (node (node (node p1248 p1248) p1248) (node (node v3 v3) v3)) (node (node (node p1248 p1248) p1248) (node (node v3 v3) v3))) (node (node (node p1248 p1248) p1248) (node (node v3 v3) v3))) p1250) = v2 := by grind
        subst e46_0
        have e46_1 : (node (node v3 v3) v3) = p1249 := by grind
        subst e46_1
        rw [op_c3 hm16 hm31 hm46]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1250))
        by_cases hm47 : c1 v1 p1250
        · obtain ⟨p1261, p1262, p1263, p1264, ea47, eb47⟩ := c1_elim hm47
          have e47_0 : (node (node (node p1261 p1261) p1261) p1262) = v1 := by grind
          subst e47_0
          have e47_1 : (node p1261 (node p1263 (node (node p1264 p1264) p1264))) = p1250 := by grind
          subst e47_1
          rw [op_c1 hm47]
          show v0 = (op (node (node (node (node (node (node p1261 p1261) p1261) p1262) (node (node (node p1261 p1261) p1261) p1262)) (node (node (node p1261 p1261) p1261) p1262)) v0) p1262)
          have hn48 : ¬ c1 (node (node (node (node (node (node p1261 p1261) p1261) p1262) (node (node (node p1261 p1261) p1261) p1262)) (node (node (node p1261 p1261) p1261) p1262)) v0) p1262 := by
            intro h
            obtain ⟨p1276, p1277, p1278, p1279, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn49 : ¬ c2 (node (node (node (node (node (node p1261 p1261) p1261) p1262) (node (node (node p1261 p1261) p1261) p1262)) (node (node (node p1261 p1261) p1261) p1262)) v0) p1262 := by
            intro h
            obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy50 : c3 (node (node (node (node (node (node p1261 p1261) p1261) p1262) (node (node (node p1261 p1261) p1261) p1262)) (node (node (node p1261 p1261) p1261) p1262)) v0) p1262 := c3_intro p1261 p1262 v0
          rw [op_c3 hn48 hn49 hy50]
          show v0 = v0
          rfl
        · by_cases hm51 : c2 v1 p1250
          · obtain ⟨p1286, p1287, p1288, ea51, eb51⟩ := c2_elim hm51
            have e51_0 : (node (node (node p1286 p1286) p1286) p1287) = v1 := by grind
            subst e51_0
            have e51_1 : (node p1286 p1288) = p1250 := by grind
            subst e51_1
            rw [op_c2 hm47 hm51]
            show v0 = (op (node (node (node (node (node (node p1286 p1286) p1286) p1287) (node (node (node p1286 p1286) p1286) p1287)) (node (node (node p1286 p1286) p1286) p1287)) v0) p1287)
            have hn52 : ¬ c1 (node (node (node (node (node (node p1286 p1286) p1286) p1287) (node (node (node p1286 p1286) p1286) p1287)) (node (node (node p1286 p1286) p1286) p1287)) v0) p1287 := by
              intro h
              obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn53 : ¬ c2 (node (node (node (node (node (node p1286 p1286) p1286) p1287) (node (node (node p1286 p1286) p1286) p1287)) (node (node (node p1286 p1286) p1286) p1287)) v0) p1287 := by
              intro h
              obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy54 : c3 (node (node (node (node (node (node p1286 p1286) p1286) p1287) (node (node (node p1286 p1286) p1286) p1287)) (node (node (node p1286 p1286) p1286) p1287)) v0) p1287 := c3_intro p1286 p1287 v0
            rw [op_c3 hn52 hn53 hy54]
            show v0 = v0
            rfl
          · by_cases hm55 : c3 v1 p1250
            · obtain ⟨p1313, p1314, p1315, ea55, eb55⟩ := c3_elim hm55
              have e55_0 : (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315) = v1 := by grind
              subst e55_0
              have e55_1 : p1250 = p1314 := by grind
              subst e55_1
              rw [op_c3 hm47 hm51 hm55]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) v0) p1315)
              have hn56 : ¬ c1 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) v0) p1315 := by
                intro h
                obtain ⟨p1333, p1334, p1335, p1336, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn57 : ¬ c2 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) v0) p1315 := by
                intro h
                obtain ⟨p1337, p1338, p1339, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy58 : c3 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1315)) v0) p1315 := c3_intro (node (node (node p1313 p1313) p1313) p1250) p1315 v0
              rw [op_c3 hn56 hn57 hy58]
              show v0 = v0
              rfl
            · rw [op_free hm47 hm51 hm55]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1250))
              by_cases hm59 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1250)
              · obtain ⟨p1343, p1344, p1345, p1346, ea59, eb59⟩ := c1_elim hm59
                have e59_0 : (node p1345 (node (node p1346 p1346) p1346)) = p1250 := by grind
                subst e59_0
                have e59_1 : v1 = p1343 := by grind
                subst e59_1
                have e59_2 : v0 = p1344 := by grind
                subst e59_2
                rw [op_c1 hm59]
                show v0 = v0
                rfl
              · have hy60 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1250) := c2_intro v1 v0 p1250
                rw [op_c2 hm59 hy60]
                show v0 = v0
                rfl
      · rw [op_free hm16 hm31 hm46]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 (node (node v3 v3) v3))))
        by_cases hm61 : c1 v1 (node v2 (node (node v3 v3) v3))
        · obtain ⟨p1371, p1372, p1373, p1374, ea61, eb61⟩ := c1_elim hm61
          have e61_0 : (node (node (node v2 v2) v2) p1372) = v1 := by grind
          subst e61_0
          have e61_1 : (node (node p1374 p1374) p1374) = v3 := by grind
          subst e61_1
          have e61_2 : v2 = p1371 := by grind
          subst e61_2
          have e61_3 : (node (node (node p1374 p1374) p1374) (node (node p1374 p1374) p1374)) = p1373 := by grind
          subst e61_3
          rw [op_c1 hm61]
          show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1372) (node (node (node v2 v2) v2) p1372)) (node (node (node v2 v2) v2) p1372)) v0) p1372)
          have hn62 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1372) (node (node (node v2 v2) v2) p1372)) (node (node (node v2 v2) v2) p1372)) v0) p1372 := by
            intro h
            obtain ⟨p1389, p1390, p1391, p1392, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn63 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1372) (node (node (node v2 v2) v2) p1372)) (node (node (node v2 v2) v2) p1372)) v0) p1372 := by
            intro h
            obtain ⟨p1393, p1394, p1395, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy64 : c3 (node (node (node (node (node (node v2 v2) v2) p1372) (node (node (node v2 v2) v2) p1372)) (node (node (node v2 v2) v2) p1372)) v0) p1372 := c3_intro v2 p1372 v0
          rw [op_c3 hn62 hn63 hy64]
          show v0 = v0
          rfl
        · by_cases hm65 : c2 v1 (node v2 (node (node v3 v3) v3))
          · obtain ⟨p1399, p1400, p1401, ea65, eb65⟩ := c2_elim hm65
            have e65_0 : (node (node (node v2 v2) v2) p1400) = v1 := by grind
            subst e65_0
            have e65_1 : v2 = p1399 := by grind
            subst e65_1
            have e65_2 : (node (node v3 v3) v3) = p1401 := by grind
            subst e65_2
            rw [op_c2 hm61 hm65]
            show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1400) (node (node (node v2 v2) v2) p1400)) (node (node (node v2 v2) v2) p1400)) v0) p1400)
            have hn66 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1400) (node (node (node v2 v2) v2) p1400)) (node (node (node v2 v2) v2) p1400)) v0) p1400 := by
              intro h
              obtain ⟨p1419, p1420, p1421, p1422, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn67 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1400) (node (node (node v2 v2) v2) p1400)) (node (node (node v2 v2) v2) p1400)) v0) p1400 := by
              intro h
              obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy68 : c3 (node (node (node (node (node (node v2 v2) v2) p1400) (node (node (node v2 v2) v2) p1400)) (node (node (node v2 v2) v2) p1400)) v0) p1400 := c3_intro v2 p1400 v0
            rw [op_c3 hn66 hn67 hy68]
            show v0 = v0
            rfl
          · by_cases hm69 : c3 v1 (node v2 (node (node v3 v3) v3))
            · obtain ⟨p1429, p1430, p1431, ea69, eb69⟩ := c3_elim hm69
              have e69_0 : (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431) = v1 := by grind
              subst e69_0
              have e69_1 : (node v2 (node (node v3 v3) v3)) = p1430 := by grind
              subst e69_1
              rw [op_c3 hm61 hm65 hm69]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) v0) p1431)
              have hn70 : ¬ c1 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) v0) p1431 := by
                intro h
                obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn71 : ¬ c2 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) v0) p1431 := by
                intro h
                obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy72 : c3 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3)))) p1431)) v0) p1431 := c3_intro (node (node (node p1429 p1429) p1429) (node v2 (node (node v3 v3) v3))) p1431 v0
              rw [op_c3 hn70 hn71 hy72]
              show v0 = v0
              rfl
            · rw [op_free hm61 hm65 hm69]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v3 v3) v3))))
              have hy73 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v3 v3) v3))) := c1_intro v1 v0 v2 v3
              rw [op_c1 hy73]
              show v0 = v0
              rfl

end MDLab.TermModel.A9e2f543263

#print axioms MDLab.TermModel.A9e2f543263.law
