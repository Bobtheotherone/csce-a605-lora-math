/-!
# A term model for  x = (((y*(z*z))*w)*z)*(x*(z*(z*z)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A25aae891bc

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

/-- rule 1:  (node (node (node X0 (node X1 X1)) X2) X1) * (node X3 (node X1 (node X1 X1)))  ->  X3 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (r (l a))) (l (r (l (l a))))) ∧ b = (node (l b) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a)))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node X1 X1)) X2) X1) ∧ b = (node X3 (node X1 (node X1 X1))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (r (l a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 (node X1 X1)) X2) X1) (node X3 (node X1 (node X1 X1))) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 X1) * (node X2 (node X1 (node X1 X1)))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (r a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node X2 (node X1 (node X1 X1))) :=
  ⟨(l a), (r a), (l b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node X0 X1) (node X2 (node X1 (node X1 X1))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2))))))  ->  X1 -/
def c3 (a b : Tr) : Prop := b = (node (l b) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))) (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2)))))) :=
  ⟨a, (l b), (l (r (l (r b)))), rfl, h⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 X0 (node X1 (node (node X0 (node X2 (node X2 X2))) (node (node X0 (node X2 (node X2 X2))) (node X0 (node X2 (node X2 X2)))))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 (op v2 v2)) v3) v2) (op v0 (op v2 (op v2 v2)))) := by
  have hn1 : ¬ c1 v2 v2 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v2 v2 := by
    intro h
    obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn3 : ¬ c3 v2 v2 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (op v1 (node v2 v2)) v3) v2) (op v0 (op v2 (node v2 v2))))
  by_cases hm4 : c1 v1 (node v2 v2)
  · obtain ⟨p1010, p1011, p1012, p1013, ea4, eb4⟩ := c1_elim hm4
    have e4_0 : (node (node (node p1010 (node p1011 p1011)) p1012) p1011) = v1 := by grind
    subst e4_0
    have e4_1 : (node p1011 (node p1011 p1011)) = v2 := by grind
    subst e4_1
    have e4_2 : (node p1011 (node p1011 p1011)) = p1013 := by grind
    subst e4_2
    rw [op_c1 hm4]
    show v0 = (op (op (op (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
    have hn5 : ¬ c1 (node p1011 (node p1011 p1011)) v3 := by
      intro h
      obtain ⟨p1018, p1019, p1020, p1021, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    by_cases hm6 : c2 (node p1011 (node p1011 p1011)) v3
    · obtain ⟨p1022, p1023, p1024, ea6, eb6⟩ := c2_elim hm6
      have e6_0 : (node p1024 (node (node p1011 p1011) (node (node p1011 p1011) (node p1011 p1011)))) = v3 := by grind
      subst e6_0
      have e6_1 : p1011 = p1022 := by grind
      subst e6_1
      have e6_2 : (node p1011 p1011) = p1023 := by grind
      subst e6_2
      rw [op_c2 hn5 hm6]
      show v0 = (op (op p1024 (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
      have hn7 : ¬ c1 p1024 (node p1011 (node p1011 p1011)) := by
        intro h
        obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn8 : ¬ c2 p1024 (node p1011 (node p1011 p1011)) := by
        intro h
        obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn9 : ¬ c3 p1024 (node p1011 (node p1011 p1011)) := by
        intro h
        obtain ⟨p1035, p1036, p1037, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn7 hn8 hn9]
      show v0 = (op (node p1024 (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
      have hn10 : ¬ c1 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
        intro h
        obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn11 : ¬ c2 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn12 : ¬ c3 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn10 hn11 hn12]
      show v0 = (op (node p1024 (node p1011 (node p1011 p1011))) (op v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
      have hn13 : ¬ c1 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn15 : ¬ c3 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
        intro h
        obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14 hn15]
      show v0 = (op (node p1024 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
      by_cases hm16 : c1 (node p1024 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))))
      · obtain ⟨p1058, p1059, p1060, p1061, ea16, eb16⟩ := c1_elim hm16
        have e16_0 : (node (node p1058 (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) p1060) = p1024 := by grind
        subst e16_0
        have e16_1 : (node p1011 (node p1011 p1011)) = p1059 := by grind
        subst e16_1
        have e16_2 : v0 = p1061 := by grind
        subst e16_2
        rw [op_c1 hm16]
        show v0 = v0
        rfl
      · have hy17 : c2 (node p1024 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))) := c2_intro p1024 (node p1011 (node p1011 p1011)) v0
        rw [op_c2 hm16 hy17]
        show v0 = v0
        rfl
    · by_cases hm18 : c3 (node p1011 (node p1011 p1011)) v3
      · obtain ⟨p1069, p1070, p1071, ea18, eb18⟩ := c3_elim hm18
        have e18_0 : (node p1070 (node (node (node p1011 (node p1011 p1011)) (node p1071 (node p1071 p1071))) (node (node (node p1011 (node p1011 p1011)) (node p1071 (node p1071 p1071))) (node (node p1011 (node p1011 p1011)) (node p1071 (node p1071 p1071)))))) = v3 := by grind
        subst e18_0
        have e18_1 : (node p1011 (node p1011 p1011)) = p1069 := by grind
        subst e18_1
        rw [op_c3 hn5 hm6 hm18]
        show v0 = (op (op p1070 (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn19 : ¬ c1 p1070 (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn20 : ¬ c2 p1070 (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1082, p1083, p1084, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn21 : ¬ c3 p1070 (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1085, p1086, p1087, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn19 hn20 hn21]
        show v0 = (op (node p1070 (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn22 : ¬ c1 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1088, p1089, p1090, p1091, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn23 : ¬ c2 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1092, p1093, p1094, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn24 : ¬ c3 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1095, p1096, p1097, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn22 hn23 hn24]
        show v0 = (op (node p1070 (node p1011 (node p1011 p1011))) (op v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn25 : ¬ c1 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn26 : ¬ c2 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1102, p1103, p1104, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn27 : ¬ c3 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1105, p1106, p1107, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn25 hn26 hn27]
        show v0 = (op (node p1070 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        by_cases hm28 : c1 (node p1070 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))))
        · obtain ⟨p1108, p1109, p1110, p1111, ea28, eb28⟩ := c1_elim hm28
          have e28_0 : (node (node p1108 (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) p1110) = p1070 := by grind
          subst e28_0
          have e28_1 : (node p1011 (node p1011 p1011)) = p1109 := by grind
          subst e28_1
          have e28_2 : v0 = p1111 := by grind
          subst e28_2
          rw [op_c1 hm28]
          show v0 = v0
          rfl
        · have hy29 : c2 (node p1070 (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))) := c2_intro p1070 (node p1011 (node p1011 p1011)) v0
          rw [op_c2 hm28 hy29]
          show v0 = v0
          rfl
      · rw [op_free hn5 hm6 hm18]
        show v0 = (op (op (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn30 : ¬ c1 (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1122, p1123, p1124, p1125, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn31 : ¬ c2 (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1126, p1127, p1128, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c3 (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011)) := by
          intro h
          obtain ⟨p1129, p1130, p1131, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn30 hn31 hn32]
        show v0 = (op (node (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (op v0 (op (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn33 : ¬ c1 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1132, p1133, p1134, p1135, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn34 : ¬ c2 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1136, p1137, p1138, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn35 : ¬ c3 (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))) := by
          intro h
          obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn33 hn34 hn35]
        show v0 = (op (node (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (op v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn36 : ¬ c1 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn37 : ¬ c2 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn38 : ¬ c3 v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011)))) := by
          intro h
          obtain ⟨p1149, p1150, p1151, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn36 hn37 hn38]
        show v0 = (op (node (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))))
        have hn39 : ¬ c1 (node (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))) := by
          intro h
          obtain ⟨p1152, p1153, p1154, p1155, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy40 : c2 (node (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011))) (node v0 (node (node p1011 (node p1011 p1011)) (node (node p1011 (node p1011 p1011)) (node p1011 (node p1011 p1011))))) := c2_intro (node (node p1011 (node p1011 p1011)) v3) (node p1011 (node p1011 p1011)) v0
        rw [op_c2 hn39 hy40]
        show v0 = v0
        rfl
  · by_cases hm41 : c2 v1 (node v2 v2)
    · obtain ⟨p1159, p1160, p1161, ea41, eb41⟩ := c2_elim hm41
      have e41_0 : (node p1159 p1160) = v1 := by grind
      subst e41_0
      have e41_1 : (node p1160 (node p1160 p1160)) = v2 := by grind
      subst e41_1
      have e41_2 : (node p1160 (node p1160 p1160)) = p1161 := by grind
      subst e41_2
      rw [op_c2 hm4 hm41]
      show v0 = (op (op (op (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
      have hn42 : ¬ c1 (node p1160 (node p1160 p1160)) v3 := by
        intro h
        obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      by_cases hm43 : c2 (node p1160 (node p1160 p1160)) v3
      · obtain ⟨p1173, p1174, p1175, ea43, eb43⟩ := c2_elim hm43
        have e43_0 : (node p1175 (node (node p1160 p1160) (node (node p1160 p1160) (node p1160 p1160)))) = v3 := by grind
        subst e43_0
        have e43_1 : p1160 = p1173 := by grind
        subst e43_1
        have e43_2 : (node p1160 p1160) = p1174 := by grind
        subst e43_2
        rw [op_c2 hn42 hm43]
        show v0 = (op (op p1175 (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
        have hn44 : ¬ c1 p1175 (node p1160 (node p1160 p1160)) := by
          intro h
          obtain ⟨p1183, p1184, p1185, p1186, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn45 : ¬ c2 p1175 (node p1160 (node p1160 p1160)) := by
          intro h
          obtain ⟨p1187, p1188, p1189, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn46 : ¬ c3 p1175 (node p1160 (node p1160 p1160)) := by
          intro h
          obtain ⟨p1190, p1191, p1192, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn44 hn45 hn46]
        show v0 = (op (node p1175 (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
        have hn47 : ¬ c1 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
          intro h
          obtain ⟨p1193, p1194, p1195, p1196, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn48 : ¬ c2 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
          intro h
          obtain ⟨p1197, p1198, p1199, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn49 : ¬ c3 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
          intro h
          obtain ⟨p1200, p1201, p1202, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn47 hn48 hn49]
        show v0 = (op (node p1175 (node p1160 (node p1160 p1160))) (op v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
        have hn50 : ¬ c1 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn51 : ¬ c2 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
          intro h
          obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn52 : ¬ c3 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
          intro h
          obtain ⟨p1210, p1211, p1212, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn50 hn51 hn52]
        show v0 = (op (node p1175 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
        by_cases hm53 : c1 (node p1175 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))))
        · obtain ⟨p1213, p1214, p1215, p1216, ea53, eb53⟩ := c1_elim hm53
          have e53_0 : (node (node p1213 (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) p1215) = p1175 := by grind
          subst e53_0
          have e53_1 : (node p1160 (node p1160 p1160)) = p1214 := by grind
          subst e53_1
          have e53_2 : v0 = p1216 := by grind
          subst e53_2
          rw [op_c1 hm53]
          show v0 = v0
          rfl
        · have hy54 : c2 (node p1175 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))) := c2_intro p1175 (node p1160 (node p1160 p1160)) v0
          rw [op_c2 hm53 hy54]
          show v0 = v0
          rfl
      · by_cases hm55 : c3 (node p1160 (node p1160 p1160)) v3
        · obtain ⟨p1228, p1229, p1230, ea55, eb55⟩ := c3_elim hm55
          have e55_0 : (node p1229 (node (node (node p1160 (node p1160 p1160)) (node p1230 (node p1230 p1230))) (node (node (node p1160 (node p1160 p1160)) (node p1230 (node p1230 p1230))) (node (node p1160 (node p1160 p1160)) (node p1230 (node p1230 p1230)))))) = v3 := by grind
          subst e55_0
          have e55_1 : (node p1160 (node p1160 p1160)) = p1228 := by grind
          subst e55_1
          rw [op_c3 hn42 hm43 hm55]
          show v0 = (op (op p1229 (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn56 : ¬ c1 p1229 (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1241, p1242, p1243, p1244, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn57 : ¬ c2 p1229 (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1245, p1246, p1247, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn58 : ¬ c3 p1229 (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1248, p1249, p1250, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn56 hn57 hn58]
          show v0 = (op (node p1229 (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn59 : ¬ c1 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1251, p1252, p1253, p1254, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn60 : ¬ c2 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1255, p1256, p1257, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn61 : ¬ c3 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1258, p1259, p1260, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn59 hn60 hn61]
          show v0 = (op (node p1229 (node p1160 (node p1160 p1160))) (op v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn62 : ¬ c1 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1261, p1262, p1263, p1264, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn63 : ¬ c2 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1265, p1266, p1267, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn64 : ¬ c3 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1268, p1269, p1270, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn62 hn63 hn64]
          show v0 = (op (node p1229 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          by_cases hm65 : c1 (node p1229 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))))
          · obtain ⟨p1271, p1272, p1273, p1274, ea65, eb65⟩ := c1_elim hm65
            have e65_0 : (node (node p1271 (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) p1273) = p1229 := by grind
            subst e65_0
            have e65_1 : (node p1160 (node p1160 p1160)) = p1272 := by grind
            subst e65_1
            have e65_2 : v0 = p1274 := by grind
            subst e65_2
            rw [op_c1 hm65]
            show v0 = v0
            rfl
          · have hy66 : c2 (node p1229 (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))) := c2_intro p1229 (node p1160 (node p1160 p1160)) v0
            rw [op_c2 hm65 hy66]
            show v0 = v0
            rfl
        · rw [op_free hn42 hm43 hm55]
          show v0 = (op (op (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn67 : ¬ c1 (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1289, p1290, p1291, p1292, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn68 : ¬ c2 (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1293, p1294, p1295, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn69 : ¬ c3 (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160)) := by
            intro h
            obtain ⟨p1296, p1297, p1298, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn67 hn68 hn69]
          show v0 = (op (node (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (op v0 (op (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn70 : ¬ c1 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1299, p1300, p1301, p1302, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn71 : ¬ c2 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1303, p1304, p1305, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn72 : ¬ c3 (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))) := by
            intro h
            obtain ⟨p1306, p1307, p1308, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn70 hn71 hn72]
          show v0 = (op (node (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (op v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn73 : ¬ c1 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1309, p1310, p1311, p1312, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn74 : ¬ c2 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1313, p1314, p1315, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn75 : ¬ c3 v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160)))) := by
            intro h
            obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn73 hn74 hn75]
          show v0 = (op (node (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))))
          have hn76 : ¬ c1 (node (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))) := by
            intro h
            obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy77 : c2 (node (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160))) (node v0 (node (node p1160 (node p1160 p1160)) (node (node p1160 (node p1160 p1160)) (node p1160 (node p1160 p1160))))) := c2_intro (node (node p1160 (node p1160 p1160)) v3) (node p1160 (node p1160 p1160)) v0
          rw [op_c2 hn76 hy77]
          show v0 = v0
          rfl
    · by_cases hm78 : c3 v1 (node v2 v2)
      · obtain ⟨p1326, p1327, p1328, ea78, eb78⟩ := c3_elim hm78
        have e78_0 : (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) = v2 := by grind
        subst e78_0
        have e78_1 : v1 = p1326 := by grind
        subst e78_1
        have e78_2 : (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) = p1327 := by grind
        subst e78_2
        rw [op_c3 hm4 hm41 hm78]
        show v0 = (op (op (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
        have hn79 : ¬ c1 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3 := by
          intro h
          obtain ⟨p1339, p1340, p1341, p1342, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        by_cases hm80 : c2 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3
        · obtain ⟨p1343, p1344, p1345, ea80, eb80⟩ := c2_elim hm80
          have e80_0 : (node p1345 (node (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) = v3 := by grind
          subst e80_0
          have e80_1 : (node v1 (node p1328 (node p1328 p1328))) = p1343 := by grind
          subst e80_1
          have e80_2 : (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))) = p1344 := by grind
          subst e80_2
          rw [op_c2 hn79 hm80]
          show v0 = (op (op p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
          have hn81 : ¬ c1 p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
            intro h
            obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn82 : ¬ c2 p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
            intro h
            obtain ⟨p1360, p1361, p1362, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn83 : ¬ c3 p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
            intro h
            obtain ⟨p1363, p1364, p1365, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn81 hn82 hn83]
          show v0 = (op (node p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
          have hn84 : ¬ c1 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
            intro h
            obtain ⟨p1366, p1367, p1368, p1369, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn85 : ¬ c2 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
            intro h
            obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn86 : ¬ c3 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
            intro h
            obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn84 hn85 hn86]
          show v0 = (op (node p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
          have hn87 : ¬ c1 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
            intro h
            obtain ⟨p1376, p1377, p1378, p1379, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn88 : ¬ c2 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
            intro h
            obtain ⟨p1380, p1381, p1382, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn89 : ¬ c3 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
            intro h
            obtain ⟨p1383, p1384, p1385, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn87 hn88 hn89]
          show v0 = (op (node p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
          by_cases hm90 : c1 (node p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))))
          · obtain ⟨p1386, p1387, p1388, p1389, ea90, eb90⟩ := c1_elim hm90
            have e90_0 : (node (node p1386 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) p1388) = p1345 := by grind
            subst e90_0
            have e90_1 : (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) = p1387 := by grind
            subst e90_1
            have e90_2 : v0 = p1389 := by grind
            subst e90_2
            rw [op_c1 hm90]
            show v0 = v0
            rfl
          · have hy91 : c2 (node p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))) := c2_intro p1345 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v0
            rw [op_c2 hm90 hy91]
            show v0 = v0
            rfl
        · by_cases hm92 : c3 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3
          · obtain ⟨p1404, p1405, p1406, ea92, eb92⟩ := c3_elim hm92
            have e92_0 : (node p1405 (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node p1406 (node p1406 p1406))) (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node p1406 (node p1406 p1406))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node p1406 (node p1406 p1406)))))) = v3 := by grind
            subst e92_0
            have e92_1 : (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) = p1404 := by grind
            subst e92_1
            rw [op_c3 hn79 hm80 hm92]
            show v0 = (op (op p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn93 : ¬ c1 p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1420, p1421, p1422, p1423, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn94 : ¬ c2 p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn95 : ¬ c3 p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn93 hn94 hn95]
            show v0 = (op (node p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn96 : ¬ c1 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1430, p1431, p1432, p1433, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn97 : ¬ c2 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn98 : ¬ c3 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn96 hn97 hn98]
            show v0 = (op (node p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn99 : ¬ c1 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn100 : ¬ c2 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1444, p1445, p1446, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn101 : ¬ c3 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn99 hn100 hn101]
            show v0 = (op (node p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            by_cases hm102 : c1 (node p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))))
            · obtain ⟨p1450, p1451, p1452, p1453, ea102, eb102⟩ := c1_elim hm102
              have e102_0 : (node (node p1450 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) p1452) = p1405 := by grind
              subst e102_0
              have e102_1 : (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) = p1451 := by grind
              subst e102_1
              have e102_2 : v0 = p1453 := by grind
              subst e102_2
              rw [op_c1 hm102]
              show v0 = v0
              rfl
            · have hy103 : c2 (node p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))) := c2_intro p1405 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v0
              rw [op_c2 hm102 hy103]
              show v0 = v0
              rfl
          · rw [op_free hn79 hm80 hm92]
            show v0 = (op (op (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn104 : ¬ c1 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1471, p1472, p1473, p1474, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn105 : ¬ c2 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1475, p1476, p1477, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn106 : ¬ c3 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) := by
              intro h
              obtain ⟨p1478, p1479, p1480, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn104 hn105 hn106]
            show v0 = (op (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (op (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn107 : ¬ c1 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1481, p1482, p1483, p1484, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn108 : ¬ c2 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1485, p1486, p1487, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn109 : ¬ c3 (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) := by
              intro h
              obtain ⟨p1488, p1489, p1490, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn107 hn108 hn109]
            show v0 = (op (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (op v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn110 : ¬ c1 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1491, p1492, p1493, p1494, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn111 : ¬ c2 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1495, p1496, p1497, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn112 : ¬ c3 v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))))) := by
              intro h
              obtain ⟨p1498, p1499, p1500, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn110 hn111 hn112]
            show v0 = (op (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))))
            have hn113 : ¬ c1 (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))) := by
              intro h
              obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy114 : c2 (node (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))) (node v0 (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328)))))))) := c2_intro (node (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v3) (node (node v1 (node p1328 (node p1328 p1328))) (node (node v1 (node p1328 (node p1328 p1328))) (node v1 (node p1328 (node p1328 p1328))))) v0
            rw [op_c2 hn113 hy114]
            show v0 = v0
            rfl
      · rw [op_free hm4 hm41 hm78]
        show v0 = (op (op (op (node v1 (node v2 v2)) v3) v2) (op v0 (op v2 (node v2 v2))))
        by_cases hm115 : c1 (node v1 (node v2 v2)) v3
        · obtain ⟨p1508, p1509, p1510, p1511, ea115, eb115⟩ := c1_elim hm115
          have e115_0 : (node (node p1508 (node (node v2 v2) (node v2 v2))) p1510) = v1 := by grind
          subst e115_0
          have e115_1 : (node p1511 (node (node v2 v2) (node (node v2 v2) (node v2 v2)))) = v3 := by grind
          subst e115_1
          have e115_2 : (node v2 v2) = p1509 := by grind
          subst e115_2
          rw [op_c1 hm115]
          show v0 = (op (op p1511 v2) (op v0 (op v2 (node v2 v2))))
          by_cases hm116 : c1 p1511 v2
          · obtain ⟨p1526, p1527, p1528, p1529, ea116, eb116⟩ := c1_elim hm116
            have e116_0 : (node p1529 (node p1527 (node p1527 p1527))) = v2 := by grind
            subst e116_0
            have e116_1 : (node (node (node p1526 (node p1527 p1527)) p1528) p1527) = p1511 := by grind
            subst e116_1
            rw [op_c1 hm116]
            show v0 = (op p1529 (op v0 (op (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))))
            have hn117 : ¬ c1 (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))) := by
              intro h
              obtain ⟨p1544, p1545, p1546, p1547, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn118 : ¬ c2 (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))) := by
              intro h
              obtain ⟨p1548, p1549, p1550, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn119 : ¬ c3 (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))) := by
              intro h
              obtain ⟨p1551, p1552, p1553, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn117 hn118 hn119]
            show v0 = (op p1529 (op v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))))
            have hn120 : ¬ c1 v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527))))) := by
              intro h
              obtain ⟨p1554, p1555, p1556, p1557, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn121 : ¬ c2 v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527))))) := by
              intro h
              obtain ⟨p1558, p1559, p1560, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn122 : ¬ c3 v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527))))) := by
              intro h
              obtain ⟨p1561, p1562, p1563, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn120 hn121 hn122]
            show v0 = (op p1529 (node v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))))
            have hn123 : ¬ c1 p1529 (node v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))) := by
              intro h
              obtain ⟨p1564, p1565, p1566, p1567, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn124 : ¬ c2 p1529 (node v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))) := by
              intro h
              obtain ⟨p1568, p1569, p1570, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy125 : c3 p1529 (node v0 (node (node p1529 (node p1527 (node p1527 p1527))) (node (node p1529 (node p1527 (node p1527 p1527))) (node p1529 (node p1527 (node p1527 p1527)))))) := c3_intro p1529 v0 p1527
            rw [op_c3 hn123 hn124 hy125]
            show v0 = v0
            rfl
          · by_cases hm126 : c2 p1511 v2
            · obtain ⟨p1574, p1575, p1576, ea126, eb126⟩ := c2_elim hm126
              have e126_0 : (node p1576 (node p1575 (node p1575 p1575))) = v2 := by grind
              subst e126_0
              have e126_1 : (node p1574 p1575) = p1511 := by grind
              subst e126_1
              rw [op_c2 hm116 hm126]
              show v0 = (op p1576 (op v0 (op (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))))
              have hn127 : ¬ c1 (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))) := by
                intro h
                obtain ⟨p1594, p1595, p1596, p1597, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn128 : ¬ c2 (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))) := by
                intro h
                obtain ⟨p1598, p1599, p1600, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn129 : ¬ c3 (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))) := by
                intro h
                obtain ⟨p1601, p1602, p1603, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn127 hn128 hn129]
              show v0 = (op p1576 (op v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))))
              have hn130 : ¬ c1 v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575))))) := by
                intro h
                obtain ⟨p1604, p1605, p1606, p1607, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn131 : ¬ c2 v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575))))) := by
                intro h
                obtain ⟨p1608, p1609, p1610, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn132 : ¬ c3 v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575))))) := by
                intro h
                obtain ⟨p1611, p1612, p1613, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn130 hn131 hn132]
              show v0 = (op p1576 (node v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))))
              have hn133 : ¬ c1 p1576 (node v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))) := by
                intro h
                obtain ⟨p1614, p1615, p1616, p1617, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn134 : ¬ c2 p1576 (node v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))) := by
                intro h
                obtain ⟨p1618, p1619, p1620, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy135 : c3 p1576 (node v0 (node (node p1576 (node p1575 (node p1575 p1575))) (node (node p1576 (node p1575 (node p1575 p1575))) (node p1576 (node p1575 (node p1575 p1575)))))) := c3_intro p1576 v0 p1575
              rw [op_c3 hn133 hn134 hy135]
              show v0 = v0
              rfl
            · by_cases hm136 : c3 p1511 v2
              · obtain ⟨p1624, p1625, p1626, ea136, eb136⟩ := c3_elim hm136
                have e136_0 : (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) = v2 := by grind
                subst e136_0
                have e136_1 : p1511 = p1624 := by grind
                subst e136_1
                rw [op_c3 hm116 hm126 hm136]
                show v0 = (op p1625 (op v0 (op (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))))
                have hn137 : ¬ c1 (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))) := by
                  intro h
                  obtain ⟨p1647, p1648, p1649, p1650, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn138 : ¬ c2 (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))) := by
                  intro h
                  obtain ⟨p1651, p1652, p1653, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn139 : ¬ c3 (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))) := by
                  intro h
                  obtain ⟨p1654, p1655, p1656, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn137 hn138 hn139]
                show v0 = (op p1625 (op v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))))
                have hn140 : ¬ c1 v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))))) := by
                  intro h
                  obtain ⟨p1657, p1658, p1659, p1660, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn141 : ¬ c2 v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))))) := by
                  intro h
                  obtain ⟨p1661, p1662, p1663, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn142 : ¬ c3 v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))))) := by
                  intro h
                  obtain ⟨p1664, p1665, p1666, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn140 hn141 hn142]
                show v0 = (op p1625 (node v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))))
                have hn143 : ¬ c1 p1625 (node v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))) := by
                  intro h
                  obtain ⟨p1667, p1668, p1669, p1670, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn144 : ¬ c2 p1625 (node v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))) := by
                  intro h
                  obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy145 : c3 p1625 (node v0 (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626)))))) (node p1625 (node (node p1511 (node p1626 (node p1626 p1626))) (node (node p1511 (node p1626 (node p1626 p1626))) (node p1511 (node p1626 (node p1626 p1626))))))))) := c3_intro p1625 v0 (node p1511 (node p1626 (node p1626 p1626)))
                rw [op_c3 hn143 hn144 hy145]
                show v0 = v0
                rfl
              · rw [op_free hm116 hm126 hm136]
                show v0 = (op (node p1511 v2) (op v0 (op v2 (node v2 v2))))
                have hn146 : ¬ c1 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p1677, p1678, p1679, p1680, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn147 : ¬ c2 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p1681, p1682, p1683, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn148 : ¬ c3 v2 (node v2 v2) := by
                  intro h
                  obtain ⟨p1684, p1685, p1686, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn146 hn147 hn148]
                show v0 = (op (node p1511 v2) (op v0 (node v2 (node v2 v2))))
                have hn149 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p1687, p1688, p1689, p1690, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn150 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p1691, p1692, p1693, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn151 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                  intro h
                  obtain ⟨p1694, p1695, p1696, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn149 hn150 hn151]
                show v0 = (op (node p1511 v2) (node v0 (node v2 (node v2 v2))))
                by_cases hm152 : c1 (node p1511 v2) (node v0 (node v2 (node v2 v2)))
                · obtain ⟨p1697, p1698, p1699, p1700, ea152, eb152⟩ := c1_elim hm152
                  have e152_0 : (node (node p1697 (node v2 v2)) p1699) = p1511 := by grind
                  subst e152_0
                  have e152_1 : v2 = p1698 := by grind
                  subst e152_1
                  have e152_2 : v0 = p1700 := by grind
                  subst e152_2
                  rw [op_c1 hm152]
                  show v0 = v0
                  rfl
                · have hy153 : c2 (node p1511 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p1511 v2 v0
                  rw [op_c2 hm152 hy153]
                  show v0 = v0
                  rfl
        · by_cases hm154 : c2 (node v1 (node v2 v2)) v3
          · obtain ⟨p1728, p1729, p1730, ea154, eb154⟩ := c2_elim hm154
            have e154_0 : (node p1730 (node (node v2 v2) (node (node v2 v2) (node v2 v2)))) = v3 := by grind
            subst e154_0
            have e154_1 : v1 = p1728 := by grind
            subst e154_1
            have e154_2 : (node v2 v2) = p1729 := by grind
            subst e154_2
            rw [op_c2 hm115 hm154]
            show v0 = (op (op p1730 v2) (op v0 (op v2 (node v2 v2))))
            by_cases hm155 : c1 p1730 v2
            · obtain ⟨p1748, p1749, p1750, p1751, ea155, eb155⟩ := c1_elim hm155
              have e155_0 : (node p1751 (node p1749 (node p1749 p1749))) = v2 := by grind
              subst e155_0
              have e155_1 : (node (node (node p1748 (node p1749 p1749)) p1750) p1749) = p1730 := by grind
              subst e155_1
              rw [op_c1 hm155]
              show v0 = (op p1751 (op v0 (op (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))))
              have hn156 : ¬ c1 (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))) := by
                intro h
                obtain ⟨p1770, p1771, p1772, p1773, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn157 : ¬ c2 (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))) := by
                intro h
                obtain ⟨p1774, p1775, p1776, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn158 : ¬ c3 (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))) := by
                intro h
                obtain ⟨p1777, p1778, p1779, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn156 hn157 hn158]
              show v0 = (op p1751 (op v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))))
              have hn159 : ¬ c1 v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749))))) := by
                intro h
                obtain ⟨p1780, p1781, p1782, p1783, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn160 : ¬ c2 v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749))))) := by
                intro h
                obtain ⟨p1784, p1785, p1786, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn161 : ¬ c3 v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749))))) := by
                intro h
                obtain ⟨p1787, p1788, p1789, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn159 hn160 hn161]
              show v0 = (op p1751 (node v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))))
              have hn162 : ¬ c1 p1751 (node v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))) := by
                intro h
                obtain ⟨p1790, p1791, p1792, p1793, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn163 : ¬ c2 p1751 (node v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))) := by
                intro h
                obtain ⟨p1794, p1795, p1796, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy164 : c3 p1751 (node v0 (node (node p1751 (node p1749 (node p1749 p1749))) (node (node p1751 (node p1749 (node p1749 p1749))) (node p1751 (node p1749 (node p1749 p1749)))))) := c3_intro p1751 v0 p1749
              rw [op_c3 hn162 hn163 hy164]
              show v0 = v0
              rfl
            · by_cases hm165 : c2 p1730 v2
              · obtain ⟨p1800, p1801, p1802, ea165, eb165⟩ := c2_elim hm165
                have e165_0 : (node p1802 (node p1801 (node p1801 p1801))) = v2 := by grind
                subst e165_0
                have e165_1 : (node p1800 p1801) = p1730 := by grind
                subst e165_1
                rw [op_c2 hm155 hm165]
                show v0 = (op p1802 (op v0 (op (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))))
                have hn166 : ¬ c1 (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))) := by
                  intro h
                  obtain ⟨p1824, p1825, p1826, p1827, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn167 : ¬ c2 (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))) := by
                  intro h
                  obtain ⟨p1828, p1829, p1830, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn168 : ¬ c3 (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))) := by
                  intro h
                  obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn166 hn167 hn168]
                show v0 = (op p1802 (op v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))))
                have hn169 : ¬ c1 v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801))))) := by
                  intro h
                  obtain ⟨p1834, p1835, p1836, p1837, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn170 : ¬ c2 v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801))))) := by
                  intro h
                  obtain ⟨p1838, p1839, p1840, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn171 : ¬ c3 v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801))))) := by
                  intro h
                  obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn169 hn170 hn171]
                show v0 = (op p1802 (node v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))))
                have hn172 : ¬ c1 p1802 (node v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))) := by
                  intro h
                  obtain ⟨p1844, p1845, p1846, p1847, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn173 : ¬ c2 p1802 (node v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))) := by
                  intro h
                  obtain ⟨p1848, p1849, p1850, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy174 : c3 p1802 (node v0 (node (node p1802 (node p1801 (node p1801 p1801))) (node (node p1802 (node p1801 (node p1801 p1801))) (node p1802 (node p1801 (node p1801 p1801)))))) := c3_intro p1802 v0 p1801
                rw [op_c3 hn172 hn173 hy174]
                show v0 = v0
                rfl
              · by_cases hm175 : c3 p1730 v2
                · obtain ⟨p1854, p1855, p1856, ea175, eb175⟩ := c3_elim hm175
                  have e175_0 : (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) = v2 := by grind
                  subst e175_0
                  have e175_1 : p1730 = p1854 := by grind
                  subst e175_1
                  rw [op_c3 hm155 hm165 hm175]
                  show v0 = (op p1855 (op v0 (op (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))))
                  have hn176 : ¬ c1 (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))) := by
                    intro h
                    obtain ⟨p1881, p1882, p1883, p1884, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn177 : ¬ c2 (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))) := by
                    intro h
                    obtain ⟨p1885, p1886, p1887, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn178 : ¬ c3 (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))) := by
                    intro h
                    obtain ⟨p1888, p1889, p1890, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn176 hn177 hn178]
                  show v0 = (op p1855 (op v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))))
                  have hn179 : ¬ c1 v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))))) := by
                    intro h
                    obtain ⟨p1891, p1892, p1893, p1894, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn180 : ¬ c2 v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))))) := by
                    intro h
                    obtain ⟨p1895, p1896, p1897, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn181 : ¬ c3 v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))))) := by
                    intro h
                    obtain ⟨p1898, p1899, p1900, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn179 hn180 hn181]
                  show v0 = (op p1855 (node v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))))
                  have hn182 : ¬ c1 p1855 (node v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))) := by
                    intro h
                    obtain ⟨p1901, p1902, p1903, p1904, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn183 : ¬ c2 p1855 (node v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))) := by
                    intro h
                    obtain ⟨p1905, p1906, p1907, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy184 : c3 p1855 (node v0 (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856)))))) (node p1855 (node (node p1730 (node p1856 (node p1856 p1856))) (node (node p1730 (node p1856 (node p1856 p1856))) (node p1730 (node p1856 (node p1856 p1856))))))))) := c3_intro p1855 v0 (node p1730 (node p1856 (node p1856 p1856)))
                  rw [op_c3 hn182 hn183 hy184]
                  show v0 = v0
                  rfl
                · rw [op_free hm155 hm165 hm175]
                  show v0 = (op (node p1730 v2) (op v0 (op v2 (node v2 v2))))
                  have hn185 : ¬ c1 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p1911, p1912, p1913, p1914, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn186 : ¬ c2 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p1915, p1916, p1917, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn187 : ¬ c3 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p1918, p1919, p1920, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn185 hn186 hn187]
                  show v0 = (op (node p1730 v2) (op v0 (node v2 (node v2 v2))))
                  have hn188 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p1921, p1922, p1923, p1924, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn189 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p1925, p1926, p1927, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn190 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p1928, p1929, p1930, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn188 hn189 hn190]
                  show v0 = (op (node p1730 v2) (node v0 (node v2 (node v2 v2))))
                  by_cases hm191 : c1 (node p1730 v2) (node v0 (node v2 (node v2 v2)))
                  · obtain ⟨p1931, p1932, p1933, p1934, ea191, eb191⟩ := c1_elim hm191
                    have e191_0 : (node (node p1931 (node v2 v2)) p1933) = p1730 := by grind
                    subst e191_0
                    have e191_1 : v2 = p1932 := by grind
                    subst e191_1
                    have e191_2 : v0 = p1934 := by grind
                    subst e191_2
                    rw [op_c1 hm191]
                    show v0 = v0
                    rfl
                  · have hy192 : c2 (node p1730 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p1730 v2 v0
                    rw [op_c2 hm191 hy192]
                    show v0 = v0
                    rfl
          · by_cases hm193 : c3 (node v1 (node v2 v2)) v3
            · obtain ⟨p1966, p1967, p1968, ea193, eb193⟩ := c3_elim hm193
              have e193_0 : (node p1967 (node (node (node v1 (node v2 v2)) (node p1968 (node p1968 p1968))) (node (node (node v1 (node v2 v2)) (node p1968 (node p1968 p1968))) (node (node v1 (node v2 v2)) (node p1968 (node p1968 p1968)))))) = v3 := by grind
              subst e193_0
              have e193_1 : (node v1 (node v2 v2)) = p1966 := by grind
              subst e193_1
              rw [op_c3 hm115 hm154 hm193]
              show v0 = (op (op p1967 v2) (op v0 (op v2 (node v2 v2))))
              by_cases hm194 : c1 p1967 v2
              · obtain ⟨p1989, p1990, p1991, p1992, ea194, eb194⟩ := c1_elim hm194
                have e194_0 : (node p1992 (node p1990 (node p1990 p1990))) = v2 := by grind
                subst e194_0
                have e194_1 : (node (node (node p1989 (node p1990 p1990)) p1991) p1990) = p1967 := by grind
                subst e194_1
                rw [op_c1 hm194]
                show v0 = (op p1992 (op v0 (op (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))))
                have hn195 : ¬ c1 (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))) := by
                  intro h
                  obtain ⟨p2014, p2015, p2016, p2017, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn196 : ¬ c2 (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))) := by
                  intro h
                  obtain ⟨p2018, p2019, p2020, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn197 : ¬ c3 (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))) := by
                  intro h
                  obtain ⟨p2021, p2022, p2023, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn195 hn196 hn197]
                show v0 = (op p1992 (op v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))))
                have hn198 : ¬ c1 v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990))))) := by
                  intro h
                  obtain ⟨p2024, p2025, p2026, p2027, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn199 : ¬ c2 v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990))))) := by
                  intro h
                  obtain ⟨p2028, p2029, p2030, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn200 : ¬ c3 v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990))))) := by
                  intro h
                  obtain ⟨p2031, p2032, p2033, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn198 hn199 hn200]
                show v0 = (op p1992 (node v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))))
                have hn201 : ¬ c1 p1992 (node v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))) := by
                  intro h
                  obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn202 : ¬ c2 p1992 (node v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))) := by
                  intro h
                  obtain ⟨p2038, p2039, p2040, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy203 : c3 p1992 (node v0 (node (node p1992 (node p1990 (node p1990 p1990))) (node (node p1992 (node p1990 (node p1990 p1990))) (node p1992 (node p1990 (node p1990 p1990)))))) := c3_intro p1992 v0 p1990
                rw [op_c3 hn201 hn202 hy203]
                show v0 = v0
                rfl
              · by_cases hm204 : c2 p1967 v2
                · obtain ⟨p2044, p2045, p2046, ea204, eb204⟩ := c2_elim hm204
                  have e204_0 : (node p2046 (node p2045 (node p2045 p2045))) = v2 := by grind
                  subst e204_0
                  have e204_1 : (node p2044 p2045) = p1967 := by grind
                  subst e204_1
                  rw [op_c2 hm194 hm204]
                  show v0 = (op p2046 (op v0 (op (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))))
                  have hn205 : ¬ c1 (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))) := by
                    intro h
                    obtain ⟨p2071, p2072, p2073, p2074, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn206 : ¬ c2 (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))) := by
                    intro h
                    obtain ⟨p2075, p2076, p2077, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn207 : ¬ c3 (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))) := by
                    intro h
                    obtain ⟨p2078, p2079, p2080, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn205 hn206 hn207]
                  show v0 = (op p2046 (op v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))))
                  have hn208 : ¬ c1 v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045))))) := by
                    intro h
                    obtain ⟨p2081, p2082, p2083, p2084, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn209 : ¬ c2 v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045))))) := by
                    intro h
                    obtain ⟨p2085, p2086, p2087, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn210 : ¬ c3 v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045))))) := by
                    intro h
                    obtain ⟨p2088, p2089, p2090, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn208 hn209 hn210]
                  show v0 = (op p2046 (node v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))))
                  have hn211 : ¬ c1 p2046 (node v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))) := by
                    intro h
                    obtain ⟨p2091, p2092, p2093, p2094, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn212 : ¬ c2 p2046 (node v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))) := by
                    intro h
                    obtain ⟨p2095, p2096, p2097, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy213 : c3 p2046 (node v0 (node (node p2046 (node p2045 (node p2045 p2045))) (node (node p2046 (node p2045 (node p2045 p2045))) (node p2046 (node p2045 (node p2045 p2045)))))) := c3_intro p2046 v0 p2045
                  rw [op_c3 hn211 hn212 hy213]
                  show v0 = v0
                  rfl
                · by_cases hm214 : c3 p1967 v2
                  · obtain ⟨p2101, p2102, p2103, ea214, eb214⟩ := c3_elim hm214
                    have e214_0 : (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) = v2 := by grind
                    subst e214_0
                    have e214_1 : p1967 = p2101 := by grind
                    subst e214_1
                    rw [op_c3 hm194 hm204 hm214]
                    show v0 = (op p2102 (op v0 (op (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))))
                    have hn215 : ¬ c1 (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))) := by
                      intro h
                      obtain ⟨p2131, p2132, p2133, p2134, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn216 : ¬ c2 (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))) := by
                      intro h
                      obtain ⟨p2135, p2136, p2137, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn217 : ¬ c3 (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))) := by
                      intro h
                      obtain ⟨p2138, p2139, p2140, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn215 hn216 hn217]
                    show v0 = (op p2102 (op v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))))
                    have hn218 : ¬ c1 v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))))) := by
                      intro h
                      obtain ⟨p2141, p2142, p2143, p2144, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn219 : ¬ c2 v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))))) := by
                      intro h
                      obtain ⟨p2145, p2146, p2147, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn220 : ¬ c3 v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))))) := by
                      intro h
                      obtain ⟨p2148, p2149, p2150, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn218 hn219 hn220]
                    show v0 = (op p2102 (node v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))))
                    have hn221 : ¬ c1 p2102 (node v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))) := by
                      intro h
                      obtain ⟨p2151, p2152, p2153, p2154, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn222 : ¬ c2 p2102 (node v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))) := by
                      intro h
                      obtain ⟨p2155, p2156, p2157, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy223 : c3 p2102 (node v0 (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103)))))) (node p2102 (node (node p1967 (node p2103 (node p2103 p2103))) (node (node p1967 (node p2103 (node p2103 p2103))) (node p1967 (node p2103 (node p2103 p2103))))))))) := c3_intro p2102 v0 (node p1967 (node p2103 (node p2103 p2103)))
                    rw [op_c3 hn221 hn222 hy223]
                    show v0 = v0
                    rfl
                  · rw [op_free hm194 hm204 hm214]
                    show v0 = (op (node p1967 v2) (op v0 (op v2 (node v2 v2))))
                    have hn224 : ¬ c1 v2 (node v2 v2) := by
                      intro h
                      obtain ⟨p2161, p2162, p2163, p2164, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn225 : ¬ c2 v2 (node v2 v2) := by
                      intro h
                      obtain ⟨p2165, p2166, p2167, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn226 : ¬ c3 v2 (node v2 v2) := by
                      intro h
                      obtain ⟨p2168, p2169, p2170, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn224 hn225 hn226]
                    show v0 = (op (node p1967 v2) (op v0 (node v2 (node v2 v2))))
                    have hn227 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                      intro h
                      obtain ⟨p2171, p2172, p2173, p2174, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn228 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                      intro h
                      obtain ⟨p2175, p2176, p2177, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn229 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                      intro h
                      obtain ⟨p2178, p2179, p2180, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn227 hn228 hn229]
                    show v0 = (op (node p1967 v2) (node v0 (node v2 (node v2 v2))))
                    by_cases hm230 : c1 (node p1967 v2) (node v0 (node v2 (node v2 v2)))
                    · obtain ⟨p2181, p2182, p2183, p2184, ea230, eb230⟩ := c1_elim hm230
                      have e230_0 : (node (node p2181 (node v2 v2)) p2183) = p1967 := by grind
                      subst e230_0
                      have e230_1 : v2 = p2182 := by grind
                      subst e230_1
                      have e230_2 : v0 = p2184 := by grind
                      subst e230_2
                      rw [op_c1 hm230]
                      show v0 = v0
                      rfl
                    · have hy231 : c2 (node p1967 v2) (node v0 (node v2 (node v2 v2))) := c2_intro p1967 v2 v0
                      rw [op_c2 hm230 hy231]
                      show v0 = v0
                      rfl
            · rw [op_free hm115 hm154 hm193]
              show v0 = (op (op (node (node v1 (node v2 v2)) v3) v2) (op v0 (op v2 (node v2 v2))))
              by_cases hm232 : c1 (node (node v1 (node v2 v2)) v3) v2
              · obtain ⟨p2219, p2220, p2221, p2222, ea232, eb232⟩ := c1_elim hm232
                have e232_0 : (node p2219 (node v3 v3)) = v1 := by grind
                subst e232_0
                have e232_1 : (node p2222 (node v3 (node v3 v3))) = v2 := by grind
                subst e232_1
                have e232_2 : v3 = p2220 := by grind
                subst e232_2
                have e232_3 : (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))) = p2221 := by grind
                subst e232_3
                rw [op_c1 hm232]
                show v0 = (op p2222 (op v0 (op (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))))
                have hn233 : ¬ c1 (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))) := by
                  intro h
                  obtain ⟨p2247, p2248, p2249, p2250, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn234 : ¬ c2 (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))) := by
                  intro h
                  obtain ⟨p2251, p2252, p2253, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn235 : ¬ c3 (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))) := by
                  intro h
                  obtain ⟨p2254, p2255, p2256, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn233 hn234 hn235]
                show v0 = (op p2222 (op v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))))
                have hn236 : ¬ c1 v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3))))) := by
                  intro h
                  obtain ⟨p2257, p2258, p2259, p2260, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn237 : ¬ c2 v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3))))) := by
                  intro h
                  obtain ⟨p2261, p2262, p2263, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn238 : ¬ c3 v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3))))) := by
                  intro h
                  obtain ⟨p2264, p2265, p2266, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn236 hn237 hn238]
                show v0 = (op p2222 (node v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))))
                have hn239 : ¬ c1 p2222 (node v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))) := by
                  intro h
                  obtain ⟨p2267, p2268, p2269, p2270, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn240 : ¬ c2 p2222 (node v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))) := by
                  intro h
                  obtain ⟨p2271, p2272, p2273, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy241 : c3 p2222 (node v0 (node (node p2222 (node v3 (node v3 v3))) (node (node p2222 (node v3 (node v3 v3))) (node p2222 (node v3 (node v3 v3)))))) := c3_intro p2222 v0 v3
                rw [op_c3 hn239 hn240 hy241]
                show v0 = v0
                rfl
              · by_cases hm242 : c2 (node (node v1 (node v2 v2)) v3) v2
                · obtain ⟨p2277, p2278, p2279, ea242, eb242⟩ := c2_elim hm242
                  have e242_0 : (node p2279 (node v3 (node v3 v3))) = v2 := by grind
                  subst e242_0
                  have e242_1 : (node v1 (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3))))) = p2277 := by grind
                  subst e242_1
                  have e242_2 : v3 = p2278 := by grind
                  subst e242_2
                  rw [op_c2 hm232 hm242]
                  show v0 = (op p2279 (op v0 (op (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))))
                  have hn243 : ¬ c1 (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))) := by
                    intro h
                    obtain ⟨p2307, p2308, p2309, p2310, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn244 : ¬ c2 (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))) := by
                    intro h
                    obtain ⟨p2311, p2312, p2313, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn245 : ¬ c3 (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))) := by
                    intro h
                    obtain ⟨p2314, p2315, p2316, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn243 hn244 hn245]
                  show v0 = (op p2279 (op v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))))
                  have hn246 : ¬ c1 v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3))))) := by
                    intro h
                    obtain ⟨p2317, p2318, p2319, p2320, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn247 : ¬ c2 v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3))))) := by
                    intro h
                    obtain ⟨p2321, p2322, p2323, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn248 : ¬ c3 v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3))))) := by
                    intro h
                    obtain ⟨p2324, p2325, p2326, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn246 hn247 hn248]
                  show v0 = (op p2279 (node v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))))
                  have hn249 : ¬ c1 p2279 (node v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))) := by
                    intro h
                    obtain ⟨p2327, p2328, p2329, p2330, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn250 : ¬ c2 p2279 (node v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))) := by
                    intro h
                    obtain ⟨p2331, p2332, p2333, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy251 : c3 p2279 (node v0 (node (node p2279 (node v3 (node v3 v3))) (node (node p2279 (node v3 (node v3 v3))) (node p2279 (node v3 (node v3 v3)))))) := c3_intro p2279 v0 v3
                  rw [op_c3 hn249 hn250 hy251]
                  show v0 = v0
                  rfl
                · have hn252 : ¬ c3 (node (node v1 (node v2 v2)) v3) v2 := by
                    intro h
                    obtain ⟨p2337, p2338, p2339, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hm232 hm242 hn252]
                  show v0 = (op (node (node (node v1 (node v2 v2)) v3) v2) (op v0 (op v2 (node v2 v2))))
                  have hn253 : ¬ c1 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p2340, p2341, p2342, p2343, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn254 : ¬ c2 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p2344, p2345, p2346, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn255 : ¬ c3 v2 (node v2 v2) := by
                    intro h
                    obtain ⟨p2347, p2348, p2349, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn253 hn254 hn255]
                  show v0 = (op (node (node (node v1 (node v2 v2)) v3) v2) (op v0 (node v2 (node v2 v2))))
                  have hn256 : ¬ c1 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p2350, p2351, p2352, p2353, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn257 : ¬ c2 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p2354, p2355, p2356, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn258 : ¬ c3 v0 (node v2 (node v2 v2)) := by
                    intro h
                    obtain ⟨p2357, p2358, p2359, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn256 hn257 hn258]
                  show v0 = (op (node (node (node v1 (node v2 v2)) v3) v2) (node v0 (node v2 (node v2 v2))))
                  have hy259 : c1 (node (node (node v1 (node v2 v2)) v3) v2) (node v0 (node v2 (node v2 v2))) := c1_intro v1 v2 v3 v0
                  rw [op_c1 hy259]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A25aae891bc

#print axioms MDLab.TermModel.A25aae891bc.law
