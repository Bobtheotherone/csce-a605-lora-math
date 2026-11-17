/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*((y*y)*w)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A74dcb1ff0b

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 (node (node X0 X0) X3)))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (node (node (l (l (l a))) (l (l (l a)))) (r (r (r b))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 (node (node X0 X0) X3))) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (r (r (r b))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 (node (node X0 X0) X3))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 (op (op v1 v1) v3)))) := by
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
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 (op (node v1 v1) v3))))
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
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 (op (node v1 v1) v3))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op (node v1 v1) v3))))
  by_cases hm10 : c1 (node v1 v1) v3
  · obtain ⟨p1030, p1031, p1032, p1033, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node p1030 p1030) p1030) = v1 := by grind
    subst e10_0
    have e10_1 : (node p1030 (node p1032 (node (node p1030 p1030) p1033))) = v3 := by grind
    subst e10_1
    have e10_2 : (node (node p1030 p1030) p1030) = p1031 := by grind
    subst e10_2
    rw [op_c1 hm10]
    show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (op (node (node p1030 p1030) p1030) (op v2 (node (node p1030 p1030) p1030))))
    have hn11 : ¬ c1 v2 (node (node p1030 p1030) p1030) := by
      intro h
      obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    by_cases hm12 : c2 v2 (node (node p1030 p1030) p1030)
    · obtain ⟨p1042, p1043, p1044, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node (node (node (node p1030 p1030) (node p1030 p1030)) (node p1030 p1030)) p1043) = v2 := by grind
      subst e12_0
      have e12_1 : (node p1030 p1030) = p1042 := by grind
      subst e12_1
      have e12_2 : p1030 = p1044 := by grind
      subst e12_2
      rw [op_c2 hn11 hm12]
      show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (op (node (node p1030 p1030) p1030) p1043))
      have hn13 : ¬ c1 (node (node p1030 p1030) p1030) p1043 := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 (node (node p1030 p1030) p1030) p1043 := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn15 : ¬ c3 (node (node p1030 p1030) p1030) p1043 := by
        intro h
        obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14 hn15]
      show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1043))
      by_cases hm16 : c1 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1043)
      · obtain ⟨p1058, p1059, p1060, p1061, ea16, eb16⟩ := c1_elim hm16
        have e16_0 : (node p1060 (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) p1061)) = p1043 := by grind
        subst e16_0
        have e16_1 : (node (node p1030 p1030) p1030) = p1058 := by grind
        subst e16_1
        have e16_2 : v0 = p1059 := by grind
        subst e16_2
        rw [op_c1 hm16]
        show v0 = v0
        rfl
      · have hy17 : c2 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1043) := c2_intro (node (node p1030 p1030) p1030) v0 p1043
        rw [op_c2 hm16 hy17]
        show v0 = v0
        rfl
    · by_cases hm18 : c3 v2 (node (node p1030 p1030) p1030)
      · obtain ⟨p1069, p1070, p1071, ea18, eb18⟩ := c3_elim hm18
        have e18_0 : (node (node (node (node (node (node p1069 p1069) p1069) (node (node p1030 p1030) p1030)) (node (node (node p1069 p1069) p1069) (node (node p1030 p1030) p1030))) (node (node (node p1069 p1069) p1069) (node (node p1030 p1030) p1030))) p1071) = v2 := by grind
        subst e18_0
        have e18_1 : (node (node p1030 p1030) p1030) = p1070 := by grind
        subst e18_1
        rw [op_c3 hn11 hm12 hm18]
        show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (op (node (node p1030 p1030) p1030) p1071))
        have hn19 : ¬ c1 (node (node p1030 p1030) p1030) p1071 := by
          intro h
          obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn20 : ¬ c2 (node (node p1030 p1030) p1030) p1071 := by
          intro h
          obtain ⟨p1082, p1083, p1084, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn21 : ¬ c3 (node (node p1030 p1030) p1030) p1071 := by
          intro h
          obtain ⟨p1085, p1086, p1087, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn19 hn20 hn21]
        show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1071))
        by_cases hm22 : c1 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1071)
        · obtain ⟨p1088, p1089, p1090, p1091, ea22, eb22⟩ := c1_elim hm22
          have e22_0 : (node p1090 (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) p1091)) = p1071 := by grind
          subst e22_0
          have e22_1 : (node (node p1030 p1030) p1030) = p1088 := by grind
          subst e22_1
          have e22_2 : v0 = p1089 := by grind
          subst e22_2
          rw [op_c1 hm22]
          show v0 = v0
          rfl
        · have hy23 : c2 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) p1071) := c2_intro (node (node p1030 p1030) p1030) v0 p1071
          rw [op_c2 hm22 hy23]
          show v0 = v0
          rfl
      · rw [op_free hn11 hm12 hm18]
        show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (op (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030))))
        have hn24 : ¬ c1 (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030)) := by
          intro h
          obtain ⟨p1102, p1103, p1104, p1105, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn25 : ¬ c2 (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030)) := by
          intro h
          obtain ⟨p1106, p1107, p1108, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn26 : ¬ c3 (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030)) := by
          intro h
          obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn24 hn25 hn26]
        show v0 = (op (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030))))
        have hn27 : ¬ c1 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030))) := by
          intro h
          obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy28 : c2 (node (node (node (node (node p1030 p1030) p1030) (node (node p1030 p1030) p1030)) (node (node p1030 p1030) p1030)) v0) (node (node (node p1030 p1030) p1030) (node v2 (node (node p1030 p1030) p1030))) := c2_intro (node (node p1030 p1030) p1030) v0 (node v2 (node (node p1030 p1030) p1030))
        rw [op_c2 hn27 hy28]
        show v0 = v0
        rfl
  · by_cases hm29 : c2 (node v1 v1) v3
    · obtain ⟨p1119, p1120, p1121, ea29, eb29⟩ := c2_elim hm29
      have e29_0 : (node (node p1119 p1119) p1119) = v1 := by grind
      subst e29_0
      have e29_1 : (node p1119 p1121) = v3 := by grind
      subst e29_1
      have e29_2 : (node (node p1119 p1119) p1119) = p1120 := by grind
      subst e29_2
      rw [op_c2 hm10 hm29]
      show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (op (node (node p1119 p1119) p1119) (op v2 (node (node p1119 p1119) p1119))))
      have hn30 : ¬ c1 v2 (node (node p1119 p1119) p1119) := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      by_cases hm31 : c2 v2 (node (node p1119 p1119) p1119)
      · obtain ⟨p1133, p1134, p1135, ea31, eb31⟩ := c2_elim hm31
        have e31_0 : (node (node (node (node p1119 p1119) (node p1119 p1119)) (node p1119 p1119)) p1134) = v2 := by grind
        subst e31_0
        have e31_1 : (node p1119 p1119) = p1133 := by grind
        subst e31_1
        have e31_2 : p1119 = p1135 := by grind
        subst e31_2
        rw [op_c2 hn30 hm31]
        show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (op (node (node p1119 p1119) p1119) p1134))
        have hn32 : ¬ c1 (node (node p1119 p1119) p1119) p1134 := by
          intro h
          obtain ⟨p1143, p1144, p1145, p1146, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn33 : ¬ c2 (node (node p1119 p1119) p1119) p1134 := by
          intro h
          obtain ⟨p1147, p1148, p1149, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn34 : ¬ c3 (node (node p1119 p1119) p1119) p1134 := by
          intro h
          obtain ⟨p1150, p1151, p1152, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn32 hn33 hn34]
        show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1134))
        by_cases hm35 : c1 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1134)
        · obtain ⟨p1153, p1154, p1155, p1156, ea35, eb35⟩ := c1_elim hm35
          have e35_0 : (node p1155 (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) p1156)) = p1134 := by grind
          subst e35_0
          have e35_1 : (node (node p1119 p1119) p1119) = p1153 := by grind
          subst e35_1
          have e35_2 : v0 = p1154 := by grind
          subst e35_2
          rw [op_c1 hm35]
          show v0 = v0
          rfl
        · have hy36 : c2 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1134) := c2_intro (node (node p1119 p1119) p1119) v0 p1134
          rw [op_c2 hm35 hy36]
          show v0 = v0
          rfl
      · by_cases hm37 : c3 v2 (node (node p1119 p1119) p1119)
        · obtain ⟨p1168, p1169, p1170, ea37, eb37⟩ := c3_elim hm37
          have e37_0 : (node (node (node (node (node (node p1168 p1168) p1168) (node (node p1119 p1119) p1119)) (node (node (node p1168 p1168) p1168) (node (node p1119 p1119) p1119))) (node (node (node p1168 p1168) p1168) (node (node p1119 p1119) p1119))) p1170) = v2 := by grind
          subst e37_0
          have e37_1 : (node (node p1119 p1119) p1119) = p1169 := by grind
          subst e37_1
          rw [op_c3 hn30 hm31 hm37]
          show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (op (node (node p1119 p1119) p1119) p1170))
          have hn38 : ¬ c1 (node (node p1119 p1119) p1119) p1170 := by
            intro h
            obtain ⟨p1181, p1182, p1183, p1184, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn39 : ¬ c2 (node (node p1119 p1119) p1119) p1170 := by
            intro h
            obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn40 : ¬ c3 (node (node p1119 p1119) p1119) p1170 := by
            intro h
            obtain ⟨p1188, p1189, p1190, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn38 hn39 hn40]
          show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1170))
          by_cases hm41 : c1 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1170)
          · obtain ⟨p1191, p1192, p1193, p1194, ea41, eb41⟩ := c1_elim hm41
            have e41_0 : (node p1193 (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) p1194)) = p1170 := by grind
            subst e41_0
            have e41_1 : (node (node p1119 p1119) p1119) = p1191 := by grind
            subst e41_1
            have e41_2 : v0 = p1192 := by grind
            subst e41_2
            rw [op_c1 hm41]
            show v0 = v0
            rfl
          · have hy42 : c2 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) p1170) := c2_intro (node (node p1119 p1119) p1119) v0 p1170
            rw [op_c2 hm41 hy42]
            show v0 = v0
            rfl
        · rw [op_free hn30 hm31 hm37]
          show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (op (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119))))
          have hn43 : ¬ c1 (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119)) := by
            intro h
            obtain ⟨p1209, p1210, p1211, p1212, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn44 : ¬ c2 (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119)) := by
            intro h
            obtain ⟨p1213, p1214, p1215, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn45 : ¬ c3 (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119)) := by
            intro h
            obtain ⟨p1216, p1217, p1218, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn43 hn44 hn45]
          show v0 = (op (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119))))
          have hn46 : ¬ c1 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119))) := by
            intro h
            obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy47 : c2 (node (node (node (node (node p1119 p1119) p1119) (node (node p1119 p1119) p1119)) (node (node p1119 p1119) p1119)) v0) (node (node (node p1119 p1119) p1119) (node v2 (node (node p1119 p1119) p1119))) := c2_intro (node (node p1119 p1119) p1119) v0 (node v2 (node (node p1119 p1119) p1119))
          rw [op_c2 hn46 hy47]
          show v0 = v0
          rfl
    · by_cases hm48 : c3 (node v1 v1) v3
      · obtain ⟨p1226, p1227, p1228, ea48, eb48⟩ := c3_elim hm48
        have e48_0 : (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) = v1 := by grind
        subst e48_0
        have e48_1 : v3 = p1227 := by grind
        subst e48_1
        have e48_2 : (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) = p1228 := by grind
        subst e48_2
        rw [op_c3 hm10 hm29 hm48]
        show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (op (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (op v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))))
        have hn49 : ¬ c1 v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) := by
          intro h
          obtain ⟨p1239, p1240, p1241, p1242, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        by_cases hm50 : c2 v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))
        · obtain ⟨p1243, p1244, p1245, ea50, eb50⟩ := c2_elim hm50
          have e50_0 : (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3))) p1244) = v2 := by grind
          subst e50_0
          have e50_1 : (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) = p1243 := by grind
          subst e50_1
          have e50_2 : (node (node (node p1226 p1226) p1226) v3) = p1245 := by grind
          subst e50_2
          rw [op_c2 hn49 hm50]
          show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (op (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244))
          have hn51 : ¬ c1 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244 := by
            intro h
            obtain ⟨p1256, p1257, p1258, p1259, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn52 : ¬ c2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244 := by
            intro h
            obtain ⟨p1260, p1261, p1262, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn53 : ¬ c3 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244 := by
            intro h
            obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn51 hn52 hn53]
          show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244))
          by_cases hm54 : c1 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244)
          · obtain ⟨p1266, p1267, p1268, p1269, ea54, eb54⟩ := c1_elim hm54
            have e54_0 : (node p1268 (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) p1269)) = p1244 := by grind
            subst e54_0
            have e54_1 : (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) = p1266 := by grind
            subst e54_1
            have e54_2 : v0 = p1267 := by grind
            subst e54_2
            rw [op_c1 hm54]
            show v0 = v0
            rfl
          · have hy55 : c2 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1244) := c2_intro (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) v0 p1244
            rw [op_c2 hm54 hy55]
            show v0 = v0
            rfl
        · by_cases hm56 : c3 v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))
          · obtain ⟨p1284, p1285, p1286, ea56, eb56⟩ := c3_elim hm56
            have e56_0 : (node (node (node (node (node (node p1284 p1284) p1284) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node p1284 p1284) p1284) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))) (node (node (node p1284 p1284) p1284) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))) p1286) = v2 := by grind
            subst e56_0
            have e56_1 : (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) = p1285 := by grind
            subst e56_1
            rw [op_c3 hn49 hm50 hm56]
            show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (op (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286))
            have hn57 : ¬ c1 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286 := by
              intro h
              obtain ⟨p1300, p1301, p1302, p1303, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn58 : ¬ c2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286 := by
              intro h
              obtain ⟨p1304, p1305, p1306, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn59 : ¬ c3 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286 := by
              intro h
              obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn57 hn58 hn59]
            show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286))
            by_cases hm60 : c1 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286)
            · obtain ⟨p1310, p1311, p1312, p1313, ea60, eb60⟩ := c1_elim hm60
              have e60_0 : (node p1312 (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) p1313)) = p1286 := by grind
              subst e60_0
              have e60_1 : (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) = p1310 := by grind
              subst e60_1
              have e60_2 : v0 = p1311 := by grind
              subst e60_2
              rw [op_c1 hm60]
              show v0 = v0
              rfl
            · have hy61 : c2 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) p1286) := c2_intro (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) v0 p1286
              rw [op_c2 hm60 hy61]
              show v0 = v0
              rfl
          · rw [op_free hn49 hm50 hm56]
            show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (op (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))))
            have hn62 : ¬ c1 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) := by
              intro h
              obtain ⟨p1331, p1332, p1333, p1334, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn63 : ¬ c2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) := by
              intro h
              obtain ⟨p1335, p1336, p1337, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn64 : ¬ c3 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn62 hn63 hn64]
            show v0 = (op (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))))
            have hn65 : ¬ c1 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))) := by
              intro h
              obtain ⟨p1341, p1342, p1343, p1344, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy66 : c2 (node (node (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3))) v0) (node (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))) := c2_intro (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)) v0 (node v2 (node (node (node (node (node p1226 p1226) p1226) v3) (node (node (node p1226 p1226) p1226) v3)) (node (node (node p1226 p1226) p1226) v3)))
            rw [op_c2 hn65 hy66]
            show v0 = v0
            rfl
      · rw [op_free hm10 hm29 hm48]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (node (node v1 v1) v3))))
        by_cases hm67 : c1 v2 (node (node v1 v1) v3)
        · obtain ⟨p1348, p1349, p1350, p1351, ea67, eb67⟩ := c1_elim hm67
          have e67_0 : (node (node (node (node v1 v1) (node v1 v1)) (node v1 v1)) p1349) = v2 := by grind
          subst e67_0
          have e67_1 : (node p1350 (node (node (node v1 v1) (node v1 v1)) p1351)) = v3 := by grind
          subst e67_1
          have e67_2 : (node v1 v1) = p1348 := by grind
          subst e67_2
          rw [op_c1 hm67]
          show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1349))
          by_cases hm68 : c1 v1 p1349
          · obtain ⟨p1366, p1367, p1368, p1369, ea68, eb68⟩ := c1_elim hm68
            have e68_0 : (node (node (node p1366 p1366) p1366) p1367) = v1 := by grind
            subst e68_0
            have e68_1 : (node p1366 (node p1368 (node (node p1366 p1366) p1369))) = p1349 := by grind
            subst e68_1
            rw [op_c1 hm68]
            show v0 = (op (node (node (node (node (node (node p1366 p1366) p1366) p1367) (node (node (node p1366 p1366) p1366) p1367)) (node (node (node p1366 p1366) p1366) p1367)) v0) p1367)
            have hn69 : ¬ c1 (node (node (node (node (node (node p1366 p1366) p1366) p1367) (node (node (node p1366 p1366) p1366) p1367)) (node (node (node p1366 p1366) p1366) p1367)) v0) p1367 := by
              intro h
              obtain ⟨p1384, p1385, p1386, p1387, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn70 : ¬ c2 (node (node (node (node (node (node p1366 p1366) p1366) p1367) (node (node (node p1366 p1366) p1366) p1367)) (node (node (node p1366 p1366) p1366) p1367)) v0) p1367 := by
              intro h
              obtain ⟨p1388, p1389, p1390, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy71 : c3 (node (node (node (node (node (node p1366 p1366) p1366) p1367) (node (node (node p1366 p1366) p1366) p1367)) (node (node (node p1366 p1366) p1366) p1367)) v0) p1367 := c3_intro p1366 p1367 v0
            rw [op_c3 hn69 hn70 hy71]
            show v0 = v0
            rfl
          · by_cases hm72 : c2 v1 p1349
            · obtain ⟨p1394, p1395, p1396, ea72, eb72⟩ := c2_elim hm72
              have e72_0 : (node (node (node p1394 p1394) p1394) p1395) = v1 := by grind
              subst e72_0
              have e72_1 : (node p1394 p1396) = p1349 := by grind
              subst e72_1
              rw [op_c2 hm68 hm72]
              show v0 = (op (node (node (node (node (node (node p1394 p1394) p1394) p1395) (node (node (node p1394 p1394) p1394) p1395)) (node (node (node p1394 p1394) p1394) p1395)) v0) p1395)
              have hn73 : ¬ c1 (node (node (node (node (node (node p1394 p1394) p1394) p1395) (node (node (node p1394 p1394) p1394) p1395)) (node (node (node p1394 p1394) p1394) p1395)) v0) p1395 := by
                intro h
                obtain ⟨p1414, p1415, p1416, p1417, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn74 : ¬ c2 (node (node (node (node (node (node p1394 p1394) p1394) p1395) (node (node (node p1394 p1394) p1394) p1395)) (node (node (node p1394 p1394) p1394) p1395)) v0) p1395 := by
                intro h
                obtain ⟨p1418, p1419, p1420, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy75 : c3 (node (node (node (node (node (node p1394 p1394) p1394) p1395) (node (node (node p1394 p1394) p1394) p1395)) (node (node (node p1394 p1394) p1394) p1395)) v0) p1395 := c3_intro p1394 p1395 v0
              rw [op_c3 hn73 hn74 hy75]
              show v0 = v0
              rfl
            · by_cases hm76 : c3 v1 p1349
              · obtain ⟨p1424, p1425, p1426, ea76, eb76⟩ := c3_elim hm76
                have e76_0 : (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426) = v1 := by grind
                subst e76_0
                have e76_1 : p1349 = p1425 := by grind
                subst e76_1
                rw [op_c3 hm68 hm72 hm76]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) v0) p1426)
                have hn77 : ¬ c1 (node (node (node (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) v0) p1426 := by
                  intro h
                  obtain ⟨p1447, p1448, p1449, p1450, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn78 : ¬ c2 (node (node (node (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) v0) p1426 := by
                  intro h
                  obtain ⟨p1451, p1452, p1453, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy79 : c3 (node (node (node (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) (node (node (node (node (node (node p1424 p1424) p1424) p1349) (node (node (node p1424 p1424) p1424) p1349)) (node (node (node p1424 p1424) p1424) p1349)) p1426)) v0) p1426 := c3_intro (node (node (node p1424 p1424) p1424) p1349) p1426 v0
                rw [op_c3 hn77 hn78 hy79]
                show v0 = v0
                rfl
              · rw [op_free hm68 hm72 hm76]
                show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1349))
                by_cases hm80 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1349)
                · obtain ⟨p1457, p1458, p1459, p1460, ea80, eb80⟩ := c1_elim hm80
                  have e80_0 : (node p1459 (node (node v1 v1) p1460)) = p1349 := by grind
                  subst e80_0
                  have e80_1 : v1 = p1457 := by grind
                  subst e80_1
                  have e80_2 : v0 = p1458 := by grind
                  subst e80_2
                  rw [op_c1 hm80]
                  show v0 = v0
                  rfl
                · have hy81 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1349) := c2_intro v1 v0 p1349
                  rw [op_c2 hm80 hy81]
                  show v0 = v0
                  rfl
        · by_cases hm82 : c2 v2 (node (node v1 v1) v3)
          · obtain ⟨p1488, p1489, p1490, ea82, eb82⟩ := c2_elim hm82
            have e82_0 : (node (node (node (node v1 v1) (node v1 v1)) (node v1 v1)) p1489) = v2 := by grind
            subst e82_0
            have e82_1 : (node v1 v1) = p1488 := by grind
            subst e82_1
            have e82_2 : v3 = p1490 := by grind
            subst e82_2
            rw [op_c2 hm67 hm82]
            show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1489))
            by_cases hm83 : c1 v1 p1489
            · obtain ⟨p1508, p1509, p1510, p1511, ea83, eb83⟩ := c1_elim hm83
              have e83_0 : (node (node (node p1508 p1508) p1508) p1509) = v1 := by grind
              subst e83_0
              have e83_1 : (node p1508 (node p1510 (node (node p1508 p1508) p1511))) = p1489 := by grind
              subst e83_1
              rw [op_c1 hm83]
              show v0 = (op (node (node (node (node (node (node p1508 p1508) p1508) p1509) (node (node (node p1508 p1508) p1508) p1509)) (node (node (node p1508 p1508) p1508) p1509)) v0) p1509)
              have hn84 : ¬ c1 (node (node (node (node (node (node p1508 p1508) p1508) p1509) (node (node (node p1508 p1508) p1508) p1509)) (node (node (node p1508 p1508) p1508) p1509)) v0) p1509 := by
                intro h
                obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn85 : ¬ c2 (node (node (node (node (node (node p1508 p1508) p1508) p1509) (node (node (node p1508 p1508) p1508) p1509)) (node (node (node p1508 p1508) p1508) p1509)) v0) p1509 := by
                intro h
                obtain ⟨p1534, p1535, p1536, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy86 : c3 (node (node (node (node (node (node p1508 p1508) p1508) p1509) (node (node (node p1508 p1508) p1508) p1509)) (node (node (node p1508 p1508) p1508) p1509)) v0) p1509 := c3_intro p1508 p1509 v0
              rw [op_c3 hn84 hn85 hy86]
              show v0 = v0
              rfl
            · by_cases hm87 : c2 v1 p1489
              · obtain ⟨p1540, p1541, p1542, ea87, eb87⟩ := c2_elim hm87
                have e87_0 : (node (node (node p1540 p1540) p1540) p1541) = v1 := by grind
                subst e87_0
                have e87_1 : (node p1540 p1542) = p1489 := by grind
                subst e87_1
                rw [op_c2 hm83 hm87]
                show v0 = (op (node (node (node (node (node (node p1540 p1540) p1540) p1541) (node (node (node p1540 p1540) p1540) p1541)) (node (node (node p1540 p1540) p1540) p1541)) v0) p1541)
                have hn88 : ¬ c1 (node (node (node (node (node (node p1540 p1540) p1540) p1541) (node (node (node p1540 p1540) p1540) p1541)) (node (node (node p1540 p1540) p1540) p1541)) v0) p1541 := by
                  intro h
                  obtain ⟨p1564, p1565, p1566, p1567, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn89 : ¬ c2 (node (node (node (node (node (node p1540 p1540) p1540) p1541) (node (node (node p1540 p1540) p1540) p1541)) (node (node (node p1540 p1540) p1540) p1541)) v0) p1541 := by
                  intro h
                  obtain ⟨p1568, p1569, p1570, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy90 : c3 (node (node (node (node (node (node p1540 p1540) p1540) p1541) (node (node (node p1540 p1540) p1540) p1541)) (node (node (node p1540 p1540) p1540) p1541)) v0) p1541 := c3_intro p1540 p1541 v0
                rw [op_c3 hn88 hn89 hy90]
                show v0 = v0
                rfl
              · by_cases hm91 : c3 v1 p1489
                · obtain ⟨p1574, p1575, p1576, ea91, eb91⟩ := c3_elim hm91
                  have e91_0 : (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576) = v1 := by grind
                  subst e91_0
                  have e91_1 : p1489 = p1575 := by grind
                  subst e91_1
                  rw [op_c3 hm83 hm87 hm91]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) v0) p1576)
                  have hn92 : ¬ c1 (node (node (node (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) v0) p1576 := by
                    intro h
                    obtain ⟨p1601, p1602, p1603, p1604, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn93 : ¬ c2 (node (node (node (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) v0) p1576 := by
                    intro h
                    obtain ⟨p1605, p1606, p1607, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy94 : c3 (node (node (node (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) (node (node (node (node (node (node p1574 p1574) p1574) p1489) (node (node (node p1574 p1574) p1574) p1489)) (node (node (node p1574 p1574) p1574) p1489)) p1576)) v0) p1576 := c3_intro (node (node (node p1574 p1574) p1574) p1489) p1576 v0
                  rw [op_c3 hn92 hn93 hy94]
                  show v0 = v0
                  rfl
                · rw [op_free hm83 hm87 hm91]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1489))
                  by_cases hm95 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1489)
                  · obtain ⟨p1611, p1612, p1613, p1614, ea95, eb95⟩ := c1_elim hm95
                    have e95_0 : (node p1613 (node (node v1 v1) p1614)) = p1489 := by grind
                    subst e95_0
                    have e95_1 : v1 = p1611 := by grind
                    subst e95_1
                    have e95_2 : v0 = p1612 := by grind
                    subst e95_2
                    rw [op_c1 hm95]
                    show v0 = v0
                    rfl
                  · have hy96 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1489) := c2_intro v1 v0 p1489
                    rw [op_c2 hm95 hy96]
                    show v0 = v0
                    rfl
          · by_cases hm97 : c3 v2 (node (node v1 v1) v3)
            · obtain ⟨p1646, p1647, p1648, ea97, eb97⟩ := c3_elim hm97
              have e97_0 : (node (node (node (node (node (node p1646 p1646) p1646) (node (node v1 v1) v3)) (node (node (node p1646 p1646) p1646) (node (node v1 v1) v3))) (node (node (node p1646 p1646) p1646) (node (node v1 v1) v3))) p1648) = v2 := by grind
              subst e97_0
              have e97_1 : (node (node v1 v1) v3) = p1647 := by grind
              subst e97_1
              rw [op_c3 hm67 hm82 hm97]
              show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1648))
              by_cases hm98 : c1 v1 p1648
              · obtain ⟨p1669, p1670, p1671, p1672, ea98, eb98⟩ := c1_elim hm98
                have e98_0 : (node (node (node p1669 p1669) p1669) p1670) = v1 := by grind
                subst e98_0
                have e98_1 : (node p1669 (node p1671 (node (node p1669 p1669) p1672))) = p1648 := by grind
                subst e98_1
                rw [op_c1 hm98]
                show v0 = (op (node (node (node (node (node (node p1669 p1669) p1669) p1670) (node (node (node p1669 p1669) p1669) p1670)) (node (node (node p1669 p1669) p1669) p1670)) v0) p1670)
                have hn99 : ¬ c1 (node (node (node (node (node (node p1669 p1669) p1669) p1670) (node (node (node p1669 p1669) p1669) p1670)) (node (node (node p1669 p1669) p1669) p1670)) v0) p1670 := by
                  intro h
                  obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn100 : ¬ c2 (node (node (node (node (node (node p1669 p1669) p1669) p1670) (node (node (node p1669 p1669) p1669) p1670)) (node (node (node p1669 p1669) p1669) p1670)) v0) p1670 := by
                  intro h
                  obtain ⟨p1698, p1699, p1700, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy101 : c3 (node (node (node (node (node (node p1669 p1669) p1669) p1670) (node (node (node p1669 p1669) p1669) p1670)) (node (node (node p1669 p1669) p1669) p1670)) v0) p1670 := c3_intro p1669 p1670 v0
                rw [op_c3 hn99 hn100 hy101]
                show v0 = v0
                rfl
              · by_cases hm102 : c2 v1 p1648
                · obtain ⟨p1704, p1705, p1706, ea102, eb102⟩ := c2_elim hm102
                  have e102_0 : (node (node (node p1704 p1704) p1704) p1705) = v1 := by grind
                  subst e102_0
                  have e102_1 : (node p1704 p1706) = p1648 := by grind
                  subst e102_1
                  rw [op_c2 hm98 hm102]
                  show v0 = (op (node (node (node (node (node (node p1704 p1704) p1704) p1705) (node (node (node p1704 p1704) p1704) p1705)) (node (node (node p1704 p1704) p1704) p1705)) v0) p1705)
                  have hn103 : ¬ c1 (node (node (node (node (node (node p1704 p1704) p1704) p1705) (node (node (node p1704 p1704) p1704) p1705)) (node (node (node p1704 p1704) p1704) p1705)) v0) p1705 := by
                    intro h
                    obtain ⟨p1731, p1732, p1733, p1734, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn104 : ¬ c2 (node (node (node (node (node (node p1704 p1704) p1704) p1705) (node (node (node p1704 p1704) p1704) p1705)) (node (node (node p1704 p1704) p1704) p1705)) v0) p1705 := by
                    intro h
                    obtain ⟨p1735, p1736, p1737, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy105 : c3 (node (node (node (node (node (node p1704 p1704) p1704) p1705) (node (node (node p1704 p1704) p1704) p1705)) (node (node (node p1704 p1704) p1704) p1705)) v0) p1705 := c3_intro p1704 p1705 v0
                  rw [op_c3 hn103 hn104 hy105]
                  show v0 = v0
                  rfl
                · by_cases hm106 : c3 v1 p1648
                  · obtain ⟨p1741, p1742, p1743, ea106, eb106⟩ := c3_elim hm106
                    have e106_0 : (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743) = v1 := by grind
                    subst e106_0
                    have e106_1 : p1648 = p1742 := by grind
                    subst e106_1
                    rw [op_c3 hm98 hm102 hm106]
                    show v0 = (op (node (node (node (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) v0) p1743)
                    have hn107 : ¬ c1 (node (node (node (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) v0) p1743 := by
                      intro h
                      obtain ⟨p1771, p1772, p1773, p1774, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn108 : ¬ c2 (node (node (node (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) v0) p1743 := by
                      intro h
                      obtain ⟨p1775, p1776, p1777, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy109 : c3 (node (node (node (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) (node (node (node (node (node (node p1741 p1741) p1741) p1648) (node (node (node p1741 p1741) p1741) p1648)) (node (node (node p1741 p1741) p1741) p1648)) p1743)) v0) p1743 := c3_intro (node (node (node p1741 p1741) p1741) p1648) p1743 v0
                    rw [op_c3 hn107 hn108 hy109]
                    show v0 = v0
                    rfl
                  · rw [op_free hm98 hm102 hm106]
                    show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1648))
                    by_cases hm110 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1648)
                    · obtain ⟨p1781, p1782, p1783, p1784, ea110, eb110⟩ := c1_elim hm110
                      have e110_0 : (node p1783 (node (node v1 v1) p1784)) = p1648 := by grind
                      subst e110_0
                      have e110_1 : v1 = p1781 := by grind
                      subst e110_1
                      have e110_2 : v0 = p1782 := by grind
                      subst e110_2
                      rw [op_c1 hm110]
                      show v0 = v0
                      rfl
                    · have hy111 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1648) := c2_intro v1 v0 p1648
                      rw [op_c2 hm110 hy111]
                      show v0 = v0
                      rfl
            · rw [op_free hm67 hm82 hm97]
              show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 (node (node v1 v1) v3))))
              by_cases hm112 : c1 v1 (node v2 (node (node v1 v1) v3))
              · obtain ⟨p1819, p1820, p1821, p1822, ea112, eb112⟩ := c1_elim hm112
                have e112_0 : (node (node (node v2 v2) v2) p1820) = v1 := by grind
                subst e112_0
                have e112_1 : (node (node v2 v2) p1822) = v3 := by grind
                subst e112_1
                have e112_2 : v2 = p1819 := by grind
                subst e112_2
                have e112_3 : (node (node (node (node v2 v2) v2) p1820) (node (node (node v2 v2) v2) p1820)) = p1821 := by grind
                subst e112_3
                rw [op_c1 hm112]
                show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1820) (node (node (node v2 v2) v2) p1820)) (node (node (node v2 v2) v2) p1820)) v0) p1820)
                have hn113 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1820) (node (node (node v2 v2) v2) p1820)) (node (node (node v2 v2) v2) p1820)) v0) p1820 := by
                  intro h
                  obtain ⟨p1847, p1848, p1849, p1850, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn114 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1820) (node (node (node v2 v2) v2) p1820)) (node (node (node v2 v2) v2) p1820)) v0) p1820 := by
                  intro h
                  obtain ⟨p1851, p1852, p1853, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy115 : c3 (node (node (node (node (node (node v2 v2) v2) p1820) (node (node (node v2 v2) v2) p1820)) (node (node (node v2 v2) v2) p1820)) v0) p1820 := c3_intro v2 p1820 v0
                rw [op_c3 hn113 hn114 hy115]
                show v0 = v0
                rfl
              · by_cases hm116 : c2 v1 (node v2 (node (node v1 v1) v3))
                · obtain ⟨p1857, p1858, p1859, ea116, eb116⟩ := c2_elim hm116
                  have e116_0 : (node (node (node v2 v2) v2) p1858) = v1 := by grind
                  subst e116_0
                  have e116_1 : v2 = p1857 := by grind
                  subst e116_1
                  have e116_2 : (node (node (node (node (node v2 v2) v2) p1858) (node (node (node v2 v2) v2) p1858)) v3) = p1859 := by grind
                  subst e116_2
                  rw [op_c2 hm112 hm116]
                  show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1858) (node (node (node v2 v2) v2) p1858)) (node (node (node v2 v2) v2) p1858)) v0) p1858)
                  have hn117 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1858) (node (node (node v2 v2) v2) p1858)) (node (node (node v2 v2) v2) p1858)) v0) p1858 := by
                    intro h
                    obtain ⟨p1887, p1888, p1889, p1890, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn118 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1858) (node (node (node v2 v2) v2) p1858)) (node (node (node v2 v2) v2) p1858)) v0) p1858 := by
                    intro h
                    obtain ⟨p1891, p1892, p1893, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy119 : c3 (node (node (node (node (node (node v2 v2) v2) p1858) (node (node (node v2 v2) v2) p1858)) (node (node (node v2 v2) v2) p1858)) v0) p1858 := c3_intro v2 p1858 v0
                  rw [op_c3 hn117 hn118 hy119]
                  show v0 = v0
                  rfl
                · have hn120 : ¬ c3 v1 (node v2 (node (node v1 v1) v3)) := by
                    intro h
                    obtain ⟨p1897, p1898, p1899, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hm112 hm116 hn120]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v1 v1) v3))))
                  have hy121 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v1 v1) v3))) := c1_intro v1 v0 v2 v3
                  rw [op_c1 hy121]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A74dcb1ff0b

#print axioms MDLab.TermModel.A74dcb1ff0b.law
