/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*(w*w)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A5a28b3e128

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 (node X3 X3)))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (node (l (r (r b))) (l (r (r b))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 (node X3 X3))) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (l (r (r b))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 (node X3 X3))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 (op v3 v3)))) := by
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
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 (op v3 v3))))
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
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 (op v3 v3))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op v3 v3))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (node v3 v3))))
  by_cases hm13 : c1 v2 (node v3 v3)
  · obtain ⟨p1040, p1041, p1042, p1043, ea13, eb13⟩ := c1_elim hm13
    have e13_0 : (node (node (node (node p1042 (node p1043 p1043)) (node p1042 (node p1043 p1043))) (node p1042 (node p1043 p1043))) p1041) = v2 := by grind
    subst e13_0
    have e13_1 : (node p1042 (node p1043 p1043)) = v3 := by grind
    subst e13_1
    have e13_2 : (node p1042 (node p1043 p1043)) = p1040 := by grind
    subst e13_2
    rw [op_c1 hm13]
    show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1041))
    by_cases hm14 : c1 v1 p1041
    · obtain ⟨p1048, p1049, p1050, p1051, ea14, eb14⟩ := c1_elim hm14
      have e14_0 : (node (node (node p1048 p1048) p1048) p1049) = v1 := by grind
      subst e14_0
      have e14_1 : (node p1048 (node p1050 (node p1051 p1051))) = p1041 := by grind
      subst e14_1
      rw [op_c1 hm14]
      show v0 = (op (node (node (node (node (node (node p1048 p1048) p1048) p1049) (node (node (node p1048 p1048) p1048) p1049)) (node (node (node p1048 p1048) p1048) p1049)) v0) p1049)
      have hn15 : ¬ c1 (node (node (node (node (node (node p1048 p1048) p1048) p1049) (node (node (node p1048 p1048) p1048) p1049)) (node (node (node p1048 p1048) p1048) p1049)) v0) p1049 := by
        intro h
        obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node (node (node (node (node (node p1048 p1048) p1048) p1049) (node (node (node p1048 p1048) p1048) p1049)) (node (node (node p1048 p1048) p1048) p1049)) v0) p1049 := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy17 : c3 (node (node (node (node (node (node p1048 p1048) p1048) p1049) (node (node (node p1048 p1048) p1048) p1049)) (node (node (node p1048 p1048) p1048) p1049)) v0) p1049 := c3_intro p1048 p1049 v0
      rw [op_c3 hn15 hn16 hy17]
      show v0 = v0
      rfl
    · by_cases hm18 : c2 v1 p1041
      · obtain ⟨p1066, p1067, p1068, ea18, eb18⟩ := c2_elim hm18
        have e18_0 : (node (node (node p1066 p1066) p1066) p1067) = v1 := by grind
        subst e18_0
        have e18_1 : (node p1066 p1068) = p1041 := by grind
        subst e18_1
        rw [op_c2 hm14 hm18]
        show v0 = (op (node (node (node (node (node (node p1066 p1066) p1066) p1067) (node (node (node p1066 p1066) p1066) p1067)) (node (node (node p1066 p1066) p1066) p1067)) v0) p1067)
        have hn19 : ¬ c1 (node (node (node (node (node (node p1066 p1066) p1066) p1067) (node (node (node p1066 p1066) p1066) p1067)) (node (node (node p1066 p1066) p1066) p1067)) v0) p1067 := by
          intro h
          obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn20 : ¬ c2 (node (node (node (node (node (node p1066 p1066) p1066) p1067) (node (node (node p1066 p1066) p1066) p1067)) (node (node (node p1066 p1066) p1066) p1067)) v0) p1067 := by
          intro h
          obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy21 : c3 (node (node (node (node (node (node p1066 p1066) p1066) p1067) (node (node (node p1066 p1066) p1066) p1067)) (node (node (node p1066 p1066) p1066) p1067)) v0) p1067 := c3_intro p1066 p1067 v0
        rw [op_c3 hn19 hn20 hy21]
        show v0 = v0
        rfl
      · by_cases hm22 : c3 v1 p1041
        · obtain ⟨p1086, p1087, p1088, ea22, eb22⟩ := c3_elim hm22
          have e22_0 : (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088) = v1 := by grind
          subst e22_0
          have e22_1 : p1041 = p1087 := by grind
          subst e22_1
          rw [op_c3 hm14 hm18 hm22]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) v0) p1088)
          have hn23 : ¬ c1 (node (node (node (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) v0) p1088 := by
            intro h
            obtain ⟨p1099, p1100, p1101, p1102, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn24 : ¬ c2 (node (node (node (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) v0) p1088 := by
            intro h
            obtain ⟨p1103, p1104, p1105, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy25 : c3 (node (node (node (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) (node (node (node (node (node (node p1086 p1086) p1086) p1041) (node (node (node p1086 p1086) p1086) p1041)) (node (node (node p1086 p1086) p1086) p1041)) p1088)) v0) p1088 := c3_intro (node (node (node p1086 p1086) p1086) p1041) p1088 v0
          rw [op_c3 hn23 hn24 hy25]
          show v0 = v0
          rfl
        · rw [op_free hm14 hm18 hm22]
          show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1041))
          by_cases hm26 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1041)
          · obtain ⟨p1109, p1110, p1111, p1112, ea26, eb26⟩ := c1_elim hm26
            have e26_0 : (node p1111 (node p1112 p1112)) = p1041 := by grind
            subst e26_0
            have e26_1 : v1 = p1109 := by grind
            subst e26_1
            have e26_2 : v0 = p1110 := by grind
            subst e26_2
            rw [op_c1 hm26]
            show v0 = v0
            rfl
          · have hy27 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1041) := c2_intro v1 v0 p1041
            rw [op_c2 hm26 hy27]
            show v0 = v0
            rfl
  · by_cases hm28 : c2 v2 (node v3 v3)
    · obtain ⟨p1130, p1131, p1132, ea28, eb28⟩ := c2_elim hm28
      have e28_0 : (node (node (node v3 v3) v3) p1131) = v2 := by grind
      subst e28_0
      have e28_1 : v3 = p1130 := by grind
      subst e28_1
      have e28_2 : v3 = p1132 := by grind
      subst e28_2
      rw [op_c2 hm13 hm28]
      show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1131))
      by_cases hm29 : c1 v1 p1131
      · obtain ⟨p1140, p1141, p1142, p1143, ea29, eb29⟩ := c1_elim hm29
        have e29_0 : (node (node (node p1140 p1140) p1140) p1141) = v1 := by grind
        subst e29_0
        have e29_1 : (node p1140 (node p1142 (node p1143 p1143))) = p1131 := by grind
        subst e29_1
        rw [op_c1 hm29]
        show v0 = (op (node (node (node (node (node (node p1140 p1140) p1140) p1141) (node (node (node p1140 p1140) p1140) p1141)) (node (node (node p1140 p1140) p1140) p1141)) v0) p1141)
        have hn30 : ¬ c1 (node (node (node (node (node (node p1140 p1140) p1140) p1141) (node (node (node p1140 p1140) p1140) p1141)) (node (node (node p1140 p1140) p1140) p1141)) v0) p1141 := by
          intro h
          obtain ⟨p1152, p1153, p1154, p1155, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn31 : ¬ c2 (node (node (node (node (node (node p1140 p1140) p1140) p1141) (node (node (node p1140 p1140) p1140) p1141)) (node (node (node p1140 p1140) p1140) p1141)) v0) p1141 := by
          intro h
          obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy32 : c3 (node (node (node (node (node (node p1140 p1140) p1140) p1141) (node (node (node p1140 p1140) p1140) p1141)) (node (node (node p1140 p1140) p1140) p1141)) v0) p1141 := c3_intro p1140 p1141 v0
        rw [op_c3 hn30 hn31 hy32]
        show v0 = v0
        rfl
      · by_cases hm33 : c2 v1 p1131
        · obtain ⟨p1162, p1163, p1164, ea33, eb33⟩ := c2_elim hm33
          have e33_0 : (node (node (node p1162 p1162) p1162) p1163) = v1 := by grind
          subst e33_0
          have e33_1 : (node p1162 p1164) = p1131 := by grind
          subst e33_1
          rw [op_c2 hm29 hm33]
          show v0 = (op (node (node (node (node (node (node p1162 p1162) p1162) p1163) (node (node (node p1162 p1162) p1162) p1163)) (node (node (node p1162 p1162) p1162) p1163)) v0) p1163)
          have hn34 : ¬ c1 (node (node (node (node (node (node p1162 p1162) p1162) p1163) (node (node (node p1162 p1162) p1162) p1163)) (node (node (node p1162 p1162) p1162) p1163)) v0) p1163 := by
            intro h
            obtain ⟨p1176, p1177, p1178, p1179, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn35 : ¬ c2 (node (node (node (node (node (node p1162 p1162) p1162) p1163) (node (node (node p1162 p1162) p1162) p1163)) (node (node (node p1162 p1162) p1162) p1163)) v0) p1163 := by
            intro h
            obtain ⟨p1180, p1181, p1182, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy36 : c3 (node (node (node (node (node (node p1162 p1162) p1162) p1163) (node (node (node p1162 p1162) p1162) p1163)) (node (node (node p1162 p1162) p1162) p1163)) v0) p1163 := c3_intro p1162 p1163 v0
          rw [op_c3 hn34 hn35 hy36]
          show v0 = v0
          rfl
        · by_cases hm37 : c3 v1 p1131
          · obtain ⟨p1186, p1187, p1188, ea37, eb37⟩ := c3_elim hm37
            have e37_0 : (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188) = v1 := by grind
            subst e37_0
            have e37_1 : p1131 = p1187 := by grind
            subst e37_1
            rw [op_c3 hm29 hm33 hm37]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) v0) p1188)
            have hn38 : ¬ c1 (node (node (node (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) v0) p1188 := by
              intro h
              obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn39 : ¬ c2 (node (node (node (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) v0) p1188 := by
              intro h
              obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy40 : c3 (node (node (node (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) (node (node (node (node (node (node p1186 p1186) p1186) p1131) (node (node (node p1186 p1186) p1186) p1131)) (node (node (node p1186 p1186) p1186) p1131)) p1188)) v0) p1188 := c3_intro (node (node (node p1186 p1186) p1186) p1131) p1188 v0
            rw [op_c3 hn38 hn39 hy40]
            show v0 = v0
            rfl
          · rw [op_free hm29 hm33 hm37]
            show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1131))
            by_cases hm41 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1131)
            · obtain ⟨p1213, p1214, p1215, p1216, ea41, eb41⟩ := c1_elim hm41
              have e41_0 : (node p1215 (node p1216 p1216)) = p1131 := by grind
              subst e41_0
              have e41_1 : v1 = p1213 := by grind
              subst e41_1
              have e41_2 : v0 = p1214 := by grind
              subst e41_2
              rw [op_c1 hm41]
              show v0 = v0
              rfl
            · have hy42 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1131) := c2_intro v1 v0 p1131
              rw [op_c2 hm41 hy42]
              show v0 = v0
              rfl
    · by_cases hm43 : c3 v2 (node v3 v3)
      · obtain ⟨p1238, p1239, p1240, ea43, eb43⟩ := c3_elim hm43
        have e43_0 : (node (node (node (node (node (node p1238 p1238) p1238) (node v3 v3)) (node (node (node p1238 p1238) p1238) (node v3 v3))) (node (node (node p1238 p1238) p1238) (node v3 v3))) p1240) = v2 := by grind
        subst e43_0
        have e43_1 : (node v3 v3) = p1239 := by grind
        subst e43_1
        rw [op_c3 hm13 hm28 hm43]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1240))
        by_cases hm44 : c1 v1 p1240
        · obtain ⟨p1251, p1252, p1253, p1254, ea44, eb44⟩ := c1_elim hm44
          have e44_0 : (node (node (node p1251 p1251) p1251) p1252) = v1 := by grind
          subst e44_0
          have e44_1 : (node p1251 (node p1253 (node p1254 p1254))) = p1240 := by grind
          subst e44_1
          rw [op_c1 hm44]
          show v0 = (op (node (node (node (node (node (node p1251 p1251) p1251) p1252) (node (node (node p1251 p1251) p1251) p1252)) (node (node (node p1251 p1251) p1251) p1252)) v0) p1252)
          have hn45 : ¬ c1 (node (node (node (node (node (node p1251 p1251) p1251) p1252) (node (node (node p1251 p1251) p1251) p1252)) (node (node (node p1251 p1251) p1251) p1252)) v0) p1252 := by
            intro h
            obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn46 : ¬ c2 (node (node (node (node (node (node p1251 p1251) p1251) p1252) (node (node (node p1251 p1251) p1251) p1252)) (node (node (node p1251 p1251) p1251) p1252)) v0) p1252 := by
            intro h
            obtain ⟨p1270, p1271, p1272, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy47 : c3 (node (node (node (node (node (node p1251 p1251) p1251) p1252) (node (node (node p1251 p1251) p1251) p1252)) (node (node (node p1251 p1251) p1251) p1252)) v0) p1252 := c3_intro p1251 p1252 v0
          rw [op_c3 hn45 hn46 hy47]
          show v0 = v0
          rfl
        · by_cases hm48 : c2 v1 p1240
          · obtain ⟨p1276, p1277, p1278, ea48, eb48⟩ := c2_elim hm48
            have e48_0 : (node (node (node p1276 p1276) p1276) p1277) = v1 := by grind
            subst e48_0
            have e48_1 : (node p1276 p1278) = p1240 := by grind
            subst e48_1
            rw [op_c2 hm44 hm48]
            show v0 = (op (node (node (node (node (node (node p1276 p1276) p1276) p1277) (node (node (node p1276 p1276) p1276) p1277)) (node (node (node p1276 p1276) p1276) p1277)) v0) p1277)
            have hn49 : ¬ c1 (node (node (node (node (node (node p1276 p1276) p1276) p1277) (node (node (node p1276 p1276) p1276) p1277)) (node (node (node p1276 p1276) p1276) p1277)) v0) p1277 := by
              intro h
              obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn50 : ¬ c2 (node (node (node (node (node (node p1276 p1276) p1276) p1277) (node (node (node p1276 p1276) p1276) p1277)) (node (node (node p1276 p1276) p1276) p1277)) v0) p1277 := by
              intro h
              obtain ⟨p1297, p1298, p1299, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy51 : c3 (node (node (node (node (node (node p1276 p1276) p1276) p1277) (node (node (node p1276 p1276) p1276) p1277)) (node (node (node p1276 p1276) p1276) p1277)) v0) p1277 := c3_intro p1276 p1277 v0
            rw [op_c3 hn49 hn50 hy51]
            show v0 = v0
            rfl
          · by_cases hm52 : c3 v1 p1240
            · obtain ⟨p1303, p1304, p1305, ea52, eb52⟩ := c3_elim hm52
              have e52_0 : (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305) = v1 := by grind
              subst e52_0
              have e52_1 : p1240 = p1304 := by grind
              subst e52_1
              rw [op_c3 hm44 hm48 hm52]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) v0) p1305)
              have hn53 : ¬ c1 (node (node (node (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) v0) p1305 := by
                intro h
                obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn54 : ¬ c2 (node (node (node (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) v0) p1305 := by
                intro h
                obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy55 : c3 (node (node (node (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) (node (node (node (node (node (node p1303 p1303) p1303) p1240) (node (node (node p1303 p1303) p1303) p1240)) (node (node (node p1303 p1303) p1303) p1240)) p1305)) v0) p1305 := c3_intro (node (node (node p1303 p1303) p1303) p1240) p1305 v0
              rw [op_c3 hn53 hn54 hy55]
              show v0 = v0
              rfl
            · rw [op_free hm44 hm48 hm52]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1240))
              by_cases hm56 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1240)
              · obtain ⟨p1333, p1334, p1335, p1336, ea56, eb56⟩ := c1_elim hm56
                have e56_0 : (node p1335 (node p1336 p1336)) = p1240 := by grind
                subst e56_0
                have e56_1 : v1 = p1333 := by grind
                subst e56_1
                have e56_2 : v0 = p1334 := by grind
                subst e56_2
                rw [op_c1 hm56]
                show v0 = v0
                rfl
              · have hy57 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1240) := c2_intro v1 v0 p1240
                rw [op_c2 hm56 hy57]
                show v0 = v0
                rfl
      · rw [op_free hm13 hm28 hm43]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 (node v3 v3))))
        by_cases hm58 : c1 v1 (node v2 (node v3 v3))
        · obtain ⟨p1361, p1362, p1363, p1364, ea58, eb58⟩ := c1_elim hm58
          have e58_0 : (node (node (node v2 v2) v2) p1362) = v1 := by grind
          subst e58_0
          have e58_1 : (node p1364 p1364) = v3 := by grind
          subst e58_1
          have e58_2 : v2 = p1361 := by grind
          subst e58_2
          have e58_3 : (node p1364 p1364) = p1363 := by grind
          subst e58_3
          rw [op_c1 hm58]
          show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1362) (node (node (node v2 v2) v2) p1362)) (node (node (node v2 v2) v2) p1362)) v0) p1362)
          have hn59 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1362) (node (node (node v2 v2) v2) p1362)) (node (node (node v2 v2) v2) p1362)) v0) p1362 := by
            intro h
            obtain ⟨p1379, p1380, p1381, p1382, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn60 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1362) (node (node (node v2 v2) v2) p1362)) (node (node (node v2 v2) v2) p1362)) v0) p1362 := by
            intro h
            obtain ⟨p1383, p1384, p1385, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy61 : c3 (node (node (node (node (node (node v2 v2) v2) p1362) (node (node (node v2 v2) v2) p1362)) (node (node (node v2 v2) v2) p1362)) v0) p1362 := c3_intro v2 p1362 v0
          rw [op_c3 hn59 hn60 hy61]
          show v0 = v0
          rfl
        · by_cases hm62 : c2 v1 (node v2 (node v3 v3))
          · obtain ⟨p1389, p1390, p1391, ea62, eb62⟩ := c2_elim hm62
            have e62_0 : (node (node (node v2 v2) v2) p1390) = v1 := by grind
            subst e62_0
            have e62_1 : v2 = p1389 := by grind
            subst e62_1
            have e62_2 : (node v3 v3) = p1391 := by grind
            subst e62_2
            rw [op_c2 hm58 hm62]
            show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1390) (node (node (node v2 v2) v2) p1390)) (node (node (node v2 v2) v2) p1390)) v0) p1390)
            have hn63 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1390) (node (node (node v2 v2) v2) p1390)) (node (node (node v2 v2) v2) p1390)) v0) p1390 := by
              intro h
              obtain ⟨p1409, p1410, p1411, p1412, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn64 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1390) (node (node (node v2 v2) v2) p1390)) (node (node (node v2 v2) v2) p1390)) v0) p1390 := by
              intro h
              obtain ⟨p1413, p1414, p1415, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy65 : c3 (node (node (node (node (node (node v2 v2) v2) p1390) (node (node (node v2 v2) v2) p1390)) (node (node (node v2 v2) v2) p1390)) v0) p1390 := c3_intro v2 p1390 v0
            rw [op_c3 hn63 hn64 hy65]
            show v0 = v0
            rfl
          · by_cases hm66 : c3 v1 (node v2 (node v3 v3))
            · obtain ⟨p1419, p1420, p1421, ea66, eb66⟩ := c3_elim hm66
              have e66_0 : (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421) = v1 := by grind
              subst e66_0
              have e66_1 : (node v2 (node v3 v3)) = p1420 := by grind
              subst e66_1
              rw [op_c3 hm58 hm62 hm66]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) v0) p1421)
              have hn67 : ¬ c1 (node (node (node (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) v0) p1421 := by
                intro h
                obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn68 : ¬ c2 (node (node (node (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) v0) p1421 := by
                intro h
                obtain ⟨p1446, p1447, p1448, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy69 : c3 (node (node (node (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) (node (node (node (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3)))) p1421)) v0) p1421 := c3_intro (node (node (node p1419 p1419) p1419) (node v2 (node v3 v3))) p1421 v0
              rw [op_c3 hn67 hn68 hy69]
              show v0 = v0
              rfl
            · rw [op_free hm58 hm62 hm66]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node v3 v3))))
              have hy70 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node v3 v3))) := c1_intro v1 v0 v2 v3
              rw [op_c1 hy70]
              show v0 = v0
              rfl

end MDLab.TermModel.A5a28b3e128

#print axioms MDLab.TermModel.A5a28b3e128.law
