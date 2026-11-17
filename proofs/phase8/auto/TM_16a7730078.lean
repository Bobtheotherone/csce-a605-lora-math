/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*((y*(y*y))*w)))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A16a7730078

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 (node (node X0 (node X0 X0)) X3)))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (node (node (l (l (l a))) (node (l (l (l a))) (l (l (l a))))) (r (r (r b))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 (node (node X0 (node X0 X0)) X3))) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (r (r (r b))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 (node (node X0 (node X0 X0)) X3))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 (op (op v1 (op v1 v1)) v3)))) := by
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
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 (op (op v1 (node v1 v1)) v3))))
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
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 (op (op v1 (node v1 v1)) v3))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op (op v1 (node v1 v1)) v3))))
  have hn10 : ¬ c1 v1 (node v1 v1) := by
    intro h
    obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn11 : ¬ c2 v1 (node v1 v1) := by
    intro h
    obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn12 : ¬ c3 v1 (node v1 v1) := by
    intro h
    obtain ⟨p1037, p1038, p1039, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn10 hn11 hn12]
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op (node v1 (node v1 v1)) v3))))
  by_cases hm13 : c1 (node v1 (node v1 v1)) v3
  · obtain ⟨p1040, p1041, p1042, p1043, ea13, eb13⟩ := c1_elim hm13
    have e13_0 : (node (node p1040 p1040) p1040) = v1 := by grind
    subst e13_0
    have e13_1 : (node p1040 (node p1042 (node (node p1040 (node p1040 p1040)) p1043))) = v3 := by grind
    subst e13_1
    have e13_2 : (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) = p1041 := by grind
    subst e13_2
    rw [op_c1 hm13]
    show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (op (node (node p1040 p1040) p1040) (op v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))))
    have hn14 : ¬ c1 v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) := by
      intro h
      obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    by_cases hm15 : c2 v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))
    · obtain ⟨p1052, p1053, p1054, ea15, eb15⟩ := c2_elim hm15
      have e15_0 : (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) p1053) = v2 := by grind
      subst e15_0
      have e15_1 : (node (node p1040 p1040) p1040) = p1052 := by grind
      subst e15_1
      have e15_2 : (node (node p1040 p1040) p1040) = p1054 := by grind
      subst e15_2
      rw [op_c2 hn14 hm15]
      show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (op (node (node p1040 p1040) p1040) p1053))
      have hn16 : ¬ c1 (node (node p1040 p1040) p1040) p1053 := by
        intro h
        obtain ⟨p1058, p1059, p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c2 (node (node p1040 p1040) p1040) p1053 := by
        intro h
        obtain ⟨p1062, p1063, p1064, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c3 (node (node p1040 p1040) p1040) p1053 := by
        intro h
        obtain ⟨p1065, p1066, p1067, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn16 hn17 hn18]
      show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1053))
      by_cases hm19 : c1 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1053)
      · obtain ⟨p1068, p1069, p1070, p1071, ea19, eb19⟩ := c1_elim hm19
        have e19_0 : (node p1070 (node (node (node (node p1040 p1040) p1040) (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) p1071)) = p1053 := by grind
        subst e19_0
        have e19_1 : (node (node p1040 p1040) p1040) = p1068 := by grind
        subst e19_1
        have e19_2 : v0 = p1069 := by grind
        subst e19_2
        rw [op_c1 hm19]
        show v0 = v0
        rfl
      · have hy20 : c2 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1053) := c2_intro (node (node p1040 p1040) p1040) v0 p1053
        rw [op_c2 hm19 hy20]
        show v0 = v0
        rfl
    · by_cases hm21 : c3 v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))
      · obtain ⟨p1079, p1080, p1081, ea21, eb21⟩ := c3_elim hm21
        have e21_0 : (node (node (node (node (node (node p1079 p1079) p1079) (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) (node (node (node p1079 p1079) p1079) (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))) (node (node (node p1079 p1079) p1079) (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))) p1081) = v2 := by grind
        subst e21_0
        have e21_1 : (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) = p1080 := by grind
        subst e21_1
        rw [op_c3 hn14 hm15 hm21]
        show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (op (node (node p1040 p1040) p1040) p1081))
        have hn22 : ¬ c1 (node (node p1040 p1040) p1040) p1081 := by
          intro h
          obtain ⟨p1088, p1089, p1090, p1091, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn23 : ¬ c2 (node (node p1040 p1040) p1040) p1081 := by
          intro h
          obtain ⟨p1092, p1093, p1094, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn24 : ¬ c3 (node (node p1040 p1040) p1040) p1081 := by
          intro h
          obtain ⟨p1095, p1096, p1097, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn22 hn23 hn24]
        show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1081))
        by_cases hm25 : c1 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1081)
        · obtain ⟨p1098, p1099, p1100, p1101, ea25, eb25⟩ := c1_elim hm25
          have e25_0 : (node p1100 (node (node (node (node p1040 p1040) p1040) (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) p1101)) = p1081 := by grind
          subst e25_0
          have e25_1 : (node (node p1040 p1040) p1040) = p1098 := by grind
          subst e25_1
          have e25_2 : v0 = p1099 := by grind
          subst e25_2
          rw [op_c1 hm25]
          show v0 = v0
          rfl
        · have hy26 : c2 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) p1081) := c2_intro (node (node p1040 p1040) p1040) v0 p1081
          rw [op_c2 hm25 hy26]
          show v0 = v0
          rfl
      · rw [op_free hn14 hm15 hm21]
        show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (op (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))))
        have hn27 : ¬ c1 (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) := by
          intro h
          obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn28 : ¬ c2 (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) := by
          intro h
          obtain ⟨p1116, p1117, p1118, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn29 : ¬ c3 (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040))) := by
          intro h
          obtain ⟨p1119, p1120, p1121, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn27 hn28 hn29]
        show v0 = (op (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))))
        have hn30 : ¬ c1 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))) := by
          intro h
          obtain ⟨p1122, p1123, p1124, p1125, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy31 : c2 (node (node (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)) (node (node p1040 p1040) p1040)) v0) (node (node (node p1040 p1040) p1040) (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))) := c2_intro (node (node p1040 p1040) p1040) v0 (node v2 (node (node (node p1040 p1040) p1040) (node (node p1040 p1040) p1040)))
        rw [op_c2 hn30 hy31]
        show v0 = v0
        rfl
  · by_cases hm32 : c2 (node v1 (node v1 v1)) v3
    · obtain ⟨p1129, p1130, p1131, ea32, eb32⟩ := c2_elim hm32
      have e32_0 : (node (node p1129 p1129) p1129) = v1 := by grind
      subst e32_0
      have e32_1 : (node p1129 p1131) = v3 := by grind
      subst e32_1
      have e32_2 : (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) = p1130 := by grind
      subst e32_2
      rw [op_c2 hm13 hm32]
      show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (op (node (node p1129 p1129) p1129) (op v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))))
      have hn33 : ¬ c1 v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) := by
        intro h
        obtain ⟨p1139, p1140, p1141, p1142, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      by_cases hm34 : c2 v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))
      · obtain ⟨p1143, p1144, p1145, ea34, eb34⟩ := c2_elim hm34
        have e34_0 : (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) p1144) = v2 := by grind
        subst e34_0
        have e34_1 : (node (node p1129 p1129) p1129) = p1143 := by grind
        subst e34_1
        have e34_2 : (node (node p1129 p1129) p1129) = p1145 := by grind
        subst e34_2
        rw [op_c2 hn33 hm34]
        show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (op (node (node p1129 p1129) p1129) p1144))
        have hn35 : ¬ c1 (node (node p1129 p1129) p1129) p1144 := by
          intro h
          obtain ⟨p1153, p1154, p1155, p1156, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn36 : ¬ c2 (node (node p1129 p1129) p1129) p1144 := by
          intro h
          obtain ⟨p1157, p1158, p1159, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn37 : ¬ c3 (node (node p1129 p1129) p1129) p1144 := by
          intro h
          obtain ⟨p1160, p1161, p1162, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn35 hn36 hn37]
        show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1144))
        by_cases hm38 : c1 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1144)
        · obtain ⟨p1163, p1164, p1165, p1166, ea38, eb38⟩ := c1_elim hm38
          have e38_0 : (node p1165 (node (node (node (node p1129 p1129) p1129) (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) p1166)) = p1144 := by grind
          subst e38_0
          have e38_1 : (node (node p1129 p1129) p1129) = p1163 := by grind
          subst e38_1
          have e38_2 : v0 = p1164 := by grind
          subst e38_2
          rw [op_c1 hm38]
          show v0 = v0
          rfl
        · have hy39 : c2 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1144) := c2_intro (node (node p1129 p1129) p1129) v0 p1144
          rw [op_c2 hm38 hy39]
          show v0 = v0
          rfl
      · by_cases hm40 : c3 v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))
        · obtain ⟨p1178, p1179, p1180, ea40, eb40⟩ := c3_elim hm40
          have e40_0 : (node (node (node (node (node (node p1178 p1178) p1178) (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) (node (node (node p1178 p1178) p1178) (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))) (node (node (node p1178 p1178) p1178) (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))) p1180) = v2 := by grind
          subst e40_0
          have e40_1 : (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) = p1179 := by grind
          subst e40_1
          rw [op_c3 hn33 hm34 hm40]
          show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (op (node (node p1129 p1129) p1129) p1180))
          have hn41 : ¬ c1 (node (node p1129 p1129) p1129) p1180 := by
            intro h
            obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn42 : ¬ c2 (node (node p1129 p1129) p1129) p1180 := by
            intro h
            obtain ⟨p1195, p1196, p1197, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn43 : ¬ c3 (node (node p1129 p1129) p1129) p1180 := by
            intro h
            obtain ⟨p1198, p1199, p1200, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn41 hn42 hn43]
          show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1180))
          by_cases hm44 : c1 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1180)
          · obtain ⟨p1201, p1202, p1203, p1204, ea44, eb44⟩ := c1_elim hm44
            have e44_0 : (node p1203 (node (node (node (node p1129 p1129) p1129) (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) p1204)) = p1180 := by grind
            subst e44_0
            have e44_1 : (node (node p1129 p1129) p1129) = p1201 := by grind
            subst e44_1
            have e44_2 : v0 = p1202 := by grind
            subst e44_2
            rw [op_c1 hm44]
            show v0 = v0
            rfl
          · have hy45 : c2 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) p1180) := c2_intro (node (node p1129 p1129) p1129) v0 p1180
            rw [op_c2 hm44 hy45]
            show v0 = v0
            rfl
        · rw [op_free hn33 hm34 hm40]
          show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (op (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))))
          have hn46 : ¬ c1 (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) := by
            intro h
            obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn47 : ¬ c2 (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) := by
            intro h
            obtain ⟨p1223, p1224, p1225, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn48 : ¬ c3 (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129))) := by
            intro h
            obtain ⟨p1226, p1227, p1228, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn46 hn47 hn48]
          show v0 = (op (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))))
          have hn49 : ¬ c1 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))) := by
            intro h
            obtain ⟨p1229, p1230, p1231, p1232, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy50 : c2 (node (node (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)) (node (node p1129 p1129) p1129)) v0) (node (node (node p1129 p1129) p1129) (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))) := c2_intro (node (node p1129 p1129) p1129) v0 (node v2 (node (node (node p1129 p1129) p1129) (node (node p1129 p1129) p1129)))
          rw [op_c2 hn49 hy50]
          show v0 = v0
          rfl
    · by_cases hm51 : c3 (node v1 (node v1 v1)) v3
      · obtain ⟨p1236, p1237, p1238, ea51, eb51⟩ := c3_elim hm51
        have e51_0 : (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) = v1 := by grind
        subst e51_0
        have e51_1 : v3 = p1237 := by grind
        subst e51_1
        have e51_2 : (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) = p1238 := by grind
        subst e51_2
        rw [op_c3 hm13 hm32 hm51]
        show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (op (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (op v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))))
        have hn52 : ¬ c1 v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) := by
          intro h
          obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        by_cases hm53 : c2 v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))
        · obtain ⟨p1253, p1254, p1255, ea53, eb53⟩ := c2_elim hm53
          have e53_0 : (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) p1254) = v2 := by grind
          subst e53_0
          have e53_1 : (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) = p1253 := by grind
          subst e53_1
          have e53_2 : (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) = p1255 := by grind
          subst e53_2
          rw [op_c2 hn52 hm53]
          show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (op (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254))
          have hn54 : ¬ c1 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254 := by
            intro h
            obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn55 : ¬ c2 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254 := by
            intro h
            obtain ⟨p1270, p1271, p1272, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn56 : ¬ c3 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254 := by
            intro h
            obtain ⟨p1273, p1274, p1275, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn54 hn55 hn56]
          show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254))
          by_cases hm57 : c1 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254)
          · obtain ⟨p1276, p1277, p1278, p1279, ea57, eb57⟩ := c1_elim hm57
            have e57_0 : (node p1278 (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) p1279)) = p1254 := by grind
            subst e57_0
            have e57_1 : (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) = p1276 := by grind
            subst e57_1
            have e57_2 : v0 = p1277 := by grind
            subst e57_2
            rw [op_c1 hm57]
            show v0 = v0
            rfl
          · have hy58 : c2 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1254) := c2_intro (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) v0 p1254
            rw [op_c2 hm57 hy58]
            show v0 = v0
            rfl
        · by_cases hm59 : c3 v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))
          · obtain ⟨p1294, p1295, p1296, ea59, eb59⟩ := c3_elim hm59
            have e59_0 : (node (node (node (node (node (node p1294 p1294) p1294) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) (node (node (node p1294 p1294) p1294) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))) (node (node (node p1294 p1294) p1294) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))) p1296) = v2 := by grind
            subst e59_0
            have e59_1 : (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) = p1295 := by grind
            subst e59_1
            rw [op_c3 hn52 hm53 hm59]
            show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (op (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296))
            have hn60 : ¬ c1 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296 := by
              intro h
              obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn61 : ¬ c2 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296 := by
              intro h
              obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn62 : ¬ c3 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296 := by
              intro h
              obtain ⟨p1317, p1318, p1319, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn60 hn61 hn62]
            show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296))
            by_cases hm63 : c1 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296)
            · obtain ⟨p1320, p1321, p1322, p1323, ea63, eb63⟩ := c1_elim hm63
              have e63_0 : (node p1322 (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) p1323)) = p1296 := by grind
              subst e63_0
              have e63_1 : (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) = p1320 := by grind
              subst e63_1
              have e63_2 : v0 = p1321 := by grind
              subst e63_2
              rw [op_c1 hm63]
              show v0 = v0
              rfl
            · have hy64 : c2 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) p1296) := c2_intro (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) v0 p1296
              rw [op_c2 hm63 hy64]
              show v0 = v0
              rfl
          · rw [op_free hn52 hm53 hm59]
            show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (op (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))))
            have hn65 : ¬ c1 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) := by
              intro h
              obtain ⟨p1341, p1342, p1343, p1344, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn66 : ¬ c2 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) := by
              intro h
              obtain ⟨p1345, p1346, p1347, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn67 : ¬ c3 (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)))) := by
              intro h
              obtain ⟨p1348, p1349, p1350, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn65 hn66 hn67]
            show v0 = (op (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))))
            have hn68 : ¬ c1 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))) := by
              intro h
              obtain ⟨p1351, p1352, p1353, p1354, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy69 : c2 (node (node (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))) v0) (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))) := c2_intro (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) v0 (node v2 (node (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3)) (node (node (node (node (node p1236 p1236) p1236) v3) (node (node (node p1236 p1236) p1236) v3)) (node (node (node p1236 p1236) p1236) v3))))
            rw [op_c2 hn68 hy69]
            show v0 = v0
            rfl
      · rw [op_free hm13 hm32 hm51]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (node (node v1 (node v1 v1)) v3))))
        by_cases hm70 : c1 v2 (node (node v1 (node v1 v1)) v3)
        · obtain ⟨p1358, p1359, p1360, p1361, ea70, eb70⟩ := c1_elim hm70
          have e70_0 : (node (node (node (node v1 (node v1 v1)) (node v1 (node v1 v1))) (node v1 (node v1 v1))) p1359) = v2 := by grind
          subst e70_0
          have e70_1 : (node p1360 (node (node (node v1 (node v1 v1)) (node (node v1 (node v1 v1)) (node v1 (node v1 v1)))) p1361)) = v3 := by grind
          subst e70_1
          have e70_2 : (node v1 (node v1 v1)) = p1358 := by grind
          subst e70_2
          rw [op_c1 hm70]
          show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1359))
          by_cases hm71 : c1 v1 p1359
          · obtain ⟨p1376, p1377, p1378, p1379, ea71, eb71⟩ := c1_elim hm71
            have e71_0 : (node (node (node p1376 p1376) p1376) p1377) = v1 := by grind
            subst e71_0
            have e71_1 : (node p1376 (node p1378 (node (node p1376 (node p1376 p1376)) p1379))) = p1359 := by grind
            subst e71_1
            rw [op_c1 hm71]
            show v0 = (op (node (node (node (node (node (node p1376 p1376) p1376) p1377) (node (node (node p1376 p1376) p1376) p1377)) (node (node (node p1376 p1376) p1376) p1377)) v0) p1377)
            have hn72 : ¬ c1 (node (node (node (node (node (node p1376 p1376) p1376) p1377) (node (node (node p1376 p1376) p1376) p1377)) (node (node (node p1376 p1376) p1376) p1377)) v0) p1377 := by
              intro h
              obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn73 : ¬ c2 (node (node (node (node (node (node p1376 p1376) p1376) p1377) (node (node (node p1376 p1376) p1376) p1377)) (node (node (node p1376 p1376) p1376) p1377)) v0) p1377 := by
              intro h
              obtain ⟨p1398, p1399, p1400, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy74 : c3 (node (node (node (node (node (node p1376 p1376) p1376) p1377) (node (node (node p1376 p1376) p1376) p1377)) (node (node (node p1376 p1376) p1376) p1377)) v0) p1377 := c3_intro p1376 p1377 v0
            rw [op_c3 hn72 hn73 hy74]
            show v0 = v0
            rfl
          · by_cases hm75 : c2 v1 p1359
            · obtain ⟨p1404, p1405, p1406, ea75, eb75⟩ := c2_elim hm75
              have e75_0 : (node (node (node p1404 p1404) p1404) p1405) = v1 := by grind
              subst e75_0
              have e75_1 : (node p1404 p1406) = p1359 := by grind
              subst e75_1
              rw [op_c2 hm71 hm75]
              show v0 = (op (node (node (node (node (node (node p1404 p1404) p1404) p1405) (node (node (node p1404 p1404) p1404) p1405)) (node (node (node p1404 p1404) p1404) p1405)) v0) p1405)
              have hn76 : ¬ c1 (node (node (node (node (node (node p1404 p1404) p1404) p1405) (node (node (node p1404 p1404) p1404) p1405)) (node (node (node p1404 p1404) p1404) p1405)) v0) p1405 := by
                intro h
                obtain ⟨p1424, p1425, p1426, p1427, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn77 : ¬ c2 (node (node (node (node (node (node p1404 p1404) p1404) p1405) (node (node (node p1404 p1404) p1404) p1405)) (node (node (node p1404 p1404) p1404) p1405)) v0) p1405 := by
                intro h
                obtain ⟨p1428, p1429, p1430, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy78 : c3 (node (node (node (node (node (node p1404 p1404) p1404) p1405) (node (node (node p1404 p1404) p1404) p1405)) (node (node (node p1404 p1404) p1404) p1405)) v0) p1405 := c3_intro p1404 p1405 v0
              rw [op_c3 hn76 hn77 hy78]
              show v0 = v0
              rfl
            · by_cases hm79 : c3 v1 p1359
              · obtain ⟨p1434, p1435, p1436, ea79, eb79⟩ := c3_elim hm79
                have e79_0 : (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436) = v1 := by grind
                subst e79_0
                have e79_1 : p1359 = p1435 := by grind
                subst e79_1
                rw [op_c3 hm71 hm75 hm79]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) v0) p1436)
                have hn80 : ¬ c1 (node (node (node (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) v0) p1436 := by
                  intro h
                  obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn81 : ¬ c2 (node (node (node (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) v0) p1436 := by
                  intro h
                  obtain ⟨p1461, p1462, p1463, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy82 : c3 (node (node (node (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) (node (node (node (node (node (node p1434 p1434) p1434) p1359) (node (node (node p1434 p1434) p1434) p1359)) (node (node (node p1434 p1434) p1434) p1359)) p1436)) v0) p1436 := c3_intro (node (node (node p1434 p1434) p1434) p1359) p1436 v0
                rw [op_c3 hn80 hn81 hy82]
                show v0 = v0
                rfl
              · rw [op_free hm71 hm75 hm79]
                show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1359))
                by_cases hm83 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1359)
                · obtain ⟨p1467, p1468, p1469, p1470, ea83, eb83⟩ := c1_elim hm83
                  have e83_0 : (node p1469 (node (node v1 (node v1 v1)) p1470)) = p1359 := by grind
                  subst e83_0
                  have e83_1 : v1 = p1467 := by grind
                  subst e83_1
                  have e83_2 : v0 = p1468 := by grind
                  subst e83_2
                  rw [op_c1 hm83]
                  show v0 = v0
                  rfl
                · have hy84 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1359) := c2_intro v1 v0 p1359
                  rw [op_c2 hm83 hy84]
                  show v0 = v0
                  rfl
        · by_cases hm85 : c2 v2 (node (node v1 (node v1 v1)) v3)
          · obtain ⟨p1498, p1499, p1500, ea85, eb85⟩ := c2_elim hm85
            have e85_0 : (node (node (node (node v1 (node v1 v1)) (node v1 (node v1 v1))) (node v1 (node v1 v1))) p1499) = v2 := by grind
            subst e85_0
            have e85_1 : (node v1 (node v1 v1)) = p1498 := by grind
            subst e85_1
            have e85_2 : v3 = p1500 := by grind
            subst e85_2
            rw [op_c2 hm70 hm85]
            show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1499))
            by_cases hm86 : c1 v1 p1499
            · obtain ⟨p1518, p1519, p1520, p1521, ea86, eb86⟩ := c1_elim hm86
              have e86_0 : (node (node (node p1518 p1518) p1518) p1519) = v1 := by grind
              subst e86_0
              have e86_1 : (node p1518 (node p1520 (node (node p1518 (node p1518 p1518)) p1521))) = p1499 := by grind
              subst e86_1
              rw [op_c1 hm86]
              show v0 = (op (node (node (node (node (node (node p1518 p1518) p1518) p1519) (node (node (node p1518 p1518) p1518) p1519)) (node (node (node p1518 p1518) p1518) p1519)) v0) p1519)
              have hn87 : ¬ c1 (node (node (node (node (node (node p1518 p1518) p1518) p1519) (node (node (node p1518 p1518) p1518) p1519)) (node (node (node p1518 p1518) p1518) p1519)) v0) p1519 := by
                intro h
                obtain ⟨p1540, p1541, p1542, p1543, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn88 : ¬ c2 (node (node (node (node (node (node p1518 p1518) p1518) p1519) (node (node (node p1518 p1518) p1518) p1519)) (node (node (node p1518 p1518) p1518) p1519)) v0) p1519 := by
                intro h
                obtain ⟨p1544, p1545, p1546, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy89 : c3 (node (node (node (node (node (node p1518 p1518) p1518) p1519) (node (node (node p1518 p1518) p1518) p1519)) (node (node (node p1518 p1518) p1518) p1519)) v0) p1519 := c3_intro p1518 p1519 v0
              rw [op_c3 hn87 hn88 hy89]
              show v0 = v0
              rfl
            · by_cases hm90 : c2 v1 p1499
              · obtain ⟨p1550, p1551, p1552, ea90, eb90⟩ := c2_elim hm90
                have e90_0 : (node (node (node p1550 p1550) p1550) p1551) = v1 := by grind
                subst e90_0
                have e90_1 : (node p1550 p1552) = p1499 := by grind
                subst e90_1
                rw [op_c2 hm86 hm90]
                show v0 = (op (node (node (node (node (node (node p1550 p1550) p1550) p1551) (node (node (node p1550 p1550) p1550) p1551)) (node (node (node p1550 p1550) p1550) p1551)) v0) p1551)
                have hn91 : ¬ c1 (node (node (node (node (node (node p1550 p1550) p1550) p1551) (node (node (node p1550 p1550) p1550) p1551)) (node (node (node p1550 p1550) p1550) p1551)) v0) p1551 := by
                  intro h
                  obtain ⟨p1574, p1575, p1576, p1577, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn92 : ¬ c2 (node (node (node (node (node (node p1550 p1550) p1550) p1551) (node (node (node p1550 p1550) p1550) p1551)) (node (node (node p1550 p1550) p1550) p1551)) v0) p1551 := by
                  intro h
                  obtain ⟨p1578, p1579, p1580, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy93 : c3 (node (node (node (node (node (node p1550 p1550) p1550) p1551) (node (node (node p1550 p1550) p1550) p1551)) (node (node (node p1550 p1550) p1550) p1551)) v0) p1551 := c3_intro p1550 p1551 v0
                rw [op_c3 hn91 hn92 hy93]
                show v0 = v0
                rfl
              · by_cases hm94 : c3 v1 p1499
                · obtain ⟨p1584, p1585, p1586, ea94, eb94⟩ := c3_elim hm94
                  have e94_0 : (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586) = v1 := by grind
                  subst e94_0
                  have e94_1 : p1499 = p1585 := by grind
                  subst e94_1
                  rw [op_c3 hm86 hm90 hm94]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) v0) p1586)
                  have hn95 : ¬ c1 (node (node (node (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) v0) p1586 := by
                    intro h
                    obtain ⟨p1611, p1612, p1613, p1614, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn96 : ¬ c2 (node (node (node (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) v0) p1586 := by
                    intro h
                    obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy97 : c3 (node (node (node (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) (node (node (node (node (node (node p1584 p1584) p1584) p1499) (node (node (node p1584 p1584) p1584) p1499)) (node (node (node p1584 p1584) p1584) p1499)) p1586)) v0) p1586 := c3_intro (node (node (node p1584 p1584) p1584) p1499) p1586 v0
                  rw [op_c3 hn95 hn96 hy97]
                  show v0 = v0
                  rfl
                · rw [op_free hm86 hm90 hm94]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1499))
                  by_cases hm98 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1499)
                  · obtain ⟨p1621, p1622, p1623, p1624, ea98, eb98⟩ := c1_elim hm98
                    have e98_0 : (node p1623 (node (node v1 (node v1 v1)) p1624)) = p1499 := by grind
                    subst e98_0
                    have e98_1 : v1 = p1621 := by grind
                    subst e98_1
                    have e98_2 : v0 = p1622 := by grind
                    subst e98_2
                    rw [op_c1 hm98]
                    show v0 = v0
                    rfl
                  · have hy99 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1499) := c2_intro v1 v0 p1499
                    rw [op_c2 hm98 hy99]
                    show v0 = v0
                    rfl
          · by_cases hm100 : c3 v2 (node (node v1 (node v1 v1)) v3)
            · obtain ⟨p1656, p1657, p1658, ea100, eb100⟩ := c3_elim hm100
              have e100_0 : (node (node (node (node (node (node p1656 p1656) p1656) (node (node v1 (node v1 v1)) v3)) (node (node (node p1656 p1656) p1656) (node (node v1 (node v1 v1)) v3))) (node (node (node p1656 p1656) p1656) (node (node v1 (node v1 v1)) v3))) p1658) = v2 := by grind
              subst e100_0
              have e100_1 : (node (node v1 (node v1 v1)) v3) = p1657 := by grind
              subst e100_1
              rw [op_c3 hm70 hm85 hm100]
              show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1658))
              by_cases hm101 : c1 v1 p1658
              · obtain ⟨p1679, p1680, p1681, p1682, ea101, eb101⟩ := c1_elim hm101
                have e101_0 : (node (node (node p1679 p1679) p1679) p1680) = v1 := by grind
                subst e101_0
                have e101_1 : (node p1679 (node p1681 (node (node p1679 (node p1679 p1679)) p1682))) = p1658 := by grind
                subst e101_1
                rw [op_c1 hm101]
                show v0 = (op (node (node (node (node (node (node p1679 p1679) p1679) p1680) (node (node (node p1679 p1679) p1679) p1680)) (node (node (node p1679 p1679) p1679) p1680)) v0) p1680)
                have hn102 : ¬ c1 (node (node (node (node (node (node p1679 p1679) p1679) p1680) (node (node (node p1679 p1679) p1679) p1680)) (node (node (node p1679 p1679) p1679) p1680)) v0) p1680 := by
                  intro h
                  obtain ⟨p1704, p1705, p1706, p1707, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn103 : ¬ c2 (node (node (node (node (node (node p1679 p1679) p1679) p1680) (node (node (node p1679 p1679) p1679) p1680)) (node (node (node p1679 p1679) p1679) p1680)) v0) p1680 := by
                  intro h
                  obtain ⟨p1708, p1709, p1710, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy104 : c3 (node (node (node (node (node (node p1679 p1679) p1679) p1680) (node (node (node p1679 p1679) p1679) p1680)) (node (node (node p1679 p1679) p1679) p1680)) v0) p1680 := c3_intro p1679 p1680 v0
                rw [op_c3 hn102 hn103 hy104]
                show v0 = v0
                rfl
              · by_cases hm105 : c2 v1 p1658
                · obtain ⟨p1714, p1715, p1716, ea105, eb105⟩ := c2_elim hm105
                  have e105_0 : (node (node (node p1714 p1714) p1714) p1715) = v1 := by grind
                  subst e105_0
                  have e105_1 : (node p1714 p1716) = p1658 := by grind
                  subst e105_1
                  rw [op_c2 hm101 hm105]
                  show v0 = (op (node (node (node (node (node (node p1714 p1714) p1714) p1715) (node (node (node p1714 p1714) p1714) p1715)) (node (node (node p1714 p1714) p1714) p1715)) v0) p1715)
                  have hn106 : ¬ c1 (node (node (node (node (node (node p1714 p1714) p1714) p1715) (node (node (node p1714 p1714) p1714) p1715)) (node (node (node p1714 p1714) p1714) p1715)) v0) p1715 := by
                    intro h
                    obtain ⟨p1741, p1742, p1743, p1744, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn107 : ¬ c2 (node (node (node (node (node (node p1714 p1714) p1714) p1715) (node (node (node p1714 p1714) p1714) p1715)) (node (node (node p1714 p1714) p1714) p1715)) v0) p1715 := by
                    intro h
                    obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy108 : c3 (node (node (node (node (node (node p1714 p1714) p1714) p1715) (node (node (node p1714 p1714) p1714) p1715)) (node (node (node p1714 p1714) p1714) p1715)) v0) p1715 := c3_intro p1714 p1715 v0
                  rw [op_c3 hn106 hn107 hy108]
                  show v0 = v0
                  rfl
                · by_cases hm109 : c3 v1 p1658
                  · obtain ⟨p1751, p1752, p1753, ea109, eb109⟩ := c3_elim hm109
                    have e109_0 : (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753) = v1 := by grind
                    subst e109_0
                    have e109_1 : p1658 = p1752 := by grind
                    subst e109_1
                    rw [op_c3 hm101 hm105 hm109]
                    show v0 = (op (node (node (node (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) v0) p1753)
                    have hn110 : ¬ c1 (node (node (node (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) v0) p1753 := by
                      intro h
                      obtain ⟨p1781, p1782, p1783, p1784, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn111 : ¬ c2 (node (node (node (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) v0) p1753 := by
                      intro h
                      obtain ⟨p1785, p1786, p1787, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy112 : c3 (node (node (node (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) (node (node (node (node (node (node p1751 p1751) p1751) p1658) (node (node (node p1751 p1751) p1751) p1658)) (node (node (node p1751 p1751) p1751) p1658)) p1753)) v0) p1753 := c3_intro (node (node (node p1751 p1751) p1751) p1658) p1753 v0
                    rw [op_c3 hn110 hn111 hy112]
                    show v0 = v0
                    rfl
                  · rw [op_free hm101 hm105 hm109]
                    show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1658))
                    by_cases hm113 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1658)
                    · obtain ⟨p1791, p1792, p1793, p1794, ea113, eb113⟩ := c1_elim hm113
                      have e113_0 : (node p1793 (node (node v1 (node v1 v1)) p1794)) = p1658 := by grind
                      subst e113_0
                      have e113_1 : v1 = p1791 := by grind
                      subst e113_1
                      have e113_2 : v0 = p1792 := by grind
                      subst e113_2
                      rw [op_c1 hm113]
                      show v0 = v0
                      rfl
                    · have hy114 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1658) := c2_intro v1 v0 p1658
                      rw [op_c2 hm113 hy114]
                      show v0 = v0
                      rfl
            · rw [op_free hm70 hm85 hm100]
              show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 (node (node v1 (node v1 v1)) v3))))
              by_cases hm115 : c1 v1 (node v2 (node (node v1 (node v1 v1)) v3))
              · obtain ⟨p1829, p1830, p1831, p1832, ea115, eb115⟩ := c1_elim hm115
                have e115_0 : (node (node (node v2 v2) v2) p1830) = v1 := by grind
                subst e115_0
                have e115_1 : (node (node v2 (node v2 v2)) p1832) = v3 := by grind
                subst e115_1
                have e115_2 : v2 = p1829 := by grind
                subst e115_2
                have e115_3 : (node (node (node (node v2 v2) v2) p1830) (node (node (node (node v2 v2) v2) p1830) (node (node (node v2 v2) v2) p1830))) = p1831 := by grind
                subst e115_3
                rw [op_c1 hm115]
                show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1830) (node (node (node v2 v2) v2) p1830)) (node (node (node v2 v2) v2) p1830)) v0) p1830)
                have hn116 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1830) (node (node (node v2 v2) v2) p1830)) (node (node (node v2 v2) v2) p1830)) v0) p1830 := by
                  intro h
                  obtain ⟨p1857, p1858, p1859, p1860, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn117 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1830) (node (node (node v2 v2) v2) p1830)) (node (node (node v2 v2) v2) p1830)) v0) p1830 := by
                  intro h
                  obtain ⟨p1861, p1862, p1863, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy118 : c3 (node (node (node (node (node (node v2 v2) v2) p1830) (node (node (node v2 v2) v2) p1830)) (node (node (node v2 v2) v2) p1830)) v0) p1830 := c3_intro v2 p1830 v0
                rw [op_c3 hn116 hn117 hy118]
                show v0 = v0
                rfl
              · by_cases hm119 : c2 v1 (node v2 (node (node v1 (node v1 v1)) v3))
                · obtain ⟨p1867, p1868, p1869, ea119, eb119⟩ := c2_elim hm119
                  have e119_0 : (node (node (node v2 v2) v2) p1868) = v1 := by grind
                  subst e119_0
                  have e119_1 : v2 = p1867 := by grind
                  subst e119_1
                  have e119_2 : (node (node (node (node (node v2 v2) v2) p1868) (node (node (node (node v2 v2) v2) p1868) (node (node (node v2 v2) v2) p1868))) v3) = p1869 := by grind
                  subst e119_2
                  rw [op_c2 hm115 hm119]
                  show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1868) (node (node (node v2 v2) v2) p1868)) (node (node (node v2 v2) v2) p1868)) v0) p1868)
                  have hn120 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1868) (node (node (node v2 v2) v2) p1868)) (node (node (node v2 v2) v2) p1868)) v0) p1868 := by
                    intro h
                    obtain ⟨p1897, p1898, p1899, p1900, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn121 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1868) (node (node (node v2 v2) v2) p1868)) (node (node (node v2 v2) v2) p1868)) v0) p1868 := by
                    intro h
                    obtain ⟨p1901, p1902, p1903, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy122 : c3 (node (node (node (node (node (node v2 v2) v2) p1868) (node (node (node v2 v2) v2) p1868)) (node (node (node v2 v2) v2) p1868)) v0) p1868 := c3_intro v2 p1868 v0
                  rw [op_c3 hn120 hn121 hy122]
                  show v0 = v0
                  rfl
                · have hn123 : ¬ c3 v1 (node v2 (node (node v1 (node v1 v1)) v3)) := by
                    intro h
                    obtain ⟨p1907, p1908, p1909, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hm115 hm119 hn123]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v1 (node v1 v1)) v3))))
                  have hy124 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node (node v1 (node v1 v1)) v3))) := c1_intro v1 v0 v2 v3
                  rw [op_c1 hy124]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A16a7730078

#print axioms MDLab.TermModel.A16a7730078.law
