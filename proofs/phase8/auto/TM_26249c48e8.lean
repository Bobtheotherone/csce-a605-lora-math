/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*w))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A26249c48e8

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 X3))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (r (r b))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 X3)) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (r (r b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 X3)) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 v3))) := by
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
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 v3)))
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
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 v3)))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 v3)))
  by_cases hm10 : c1 v2 v3
  · obtain ⟨p1030, p1031, p1032, p1033, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node (node p1030 p1030) p1030) p1031) = v2 := by grind
    subst e10_0
    have e10_1 : (node p1030 (node p1032 p1033)) = v3 := by grind
    subst e10_1
    rw [op_c1 hm10]
    show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1031))
    by_cases hm11 : c1 v1 p1031
    · obtain ⟨p1038, p1039, p1040, p1041, ea11, eb11⟩ := c1_elim hm11
      have e11_0 : (node (node (node p1038 p1038) p1038) p1039) = v1 := by grind
      subst e11_0
      have e11_1 : (node p1038 (node p1040 p1041)) = p1031 := by grind
      subst e11_1
      rw [op_c1 hm11]
      show v0 = (op (node (node (node (node (node (node p1038 p1038) p1038) p1039) (node (node (node p1038 p1038) p1038) p1039)) (node (node (node p1038 p1038) p1038) p1039)) v0) p1039)
      have hn12 : ¬ c1 (node (node (node (node (node (node p1038 p1038) p1038) p1039) (node (node (node p1038 p1038) p1038) p1039)) (node (node (node p1038 p1038) p1038) p1039)) v0) p1039 := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn13 : ¬ c2 (node (node (node (node (node (node p1038 p1038) p1038) p1039) (node (node (node p1038 p1038) p1038) p1039)) (node (node (node p1038 p1038) p1038) p1039)) v0) p1039 := by
        intro h
        obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy14 : c3 (node (node (node (node (node (node p1038 p1038) p1038) p1039) (node (node (node p1038 p1038) p1038) p1039)) (node (node (node p1038 p1038) p1038) p1039)) v0) p1039 := c3_intro p1038 p1039 v0
      rw [op_c3 hn12 hn13 hy14]
      show v0 = v0
      rfl
    · by_cases hm15 : c2 v1 p1031
      · obtain ⟨p1056, p1057, p1058, ea15, eb15⟩ := c2_elim hm15
        have e15_0 : (node (node (node p1056 p1056) p1056) p1057) = v1 := by grind
        subst e15_0
        have e15_1 : (node p1056 p1058) = p1031 := by grind
        subst e15_1
        rw [op_c2 hm11 hm15]
        show v0 = (op (node (node (node (node (node (node p1056 p1056) p1056) p1057) (node (node (node p1056 p1056) p1056) p1057)) (node (node (node p1056 p1056) p1056) p1057)) v0) p1057)
        have hn16 : ¬ c1 (node (node (node (node (node (node p1056 p1056) p1056) p1057) (node (node (node p1056 p1056) p1056) p1057)) (node (node (node p1056 p1056) p1056) p1057)) v0) p1057 := by
          intro h
          obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn17 : ¬ c2 (node (node (node (node (node (node p1056 p1056) p1056) p1057) (node (node (node p1056 p1056) p1056) p1057)) (node (node (node p1056 p1056) p1056) p1057)) v0) p1057 := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy18 : c3 (node (node (node (node (node (node p1056 p1056) p1056) p1057) (node (node (node p1056 p1056) p1056) p1057)) (node (node (node p1056 p1056) p1056) p1057)) v0) p1057 := c3_intro p1056 p1057 v0
        rw [op_c3 hn16 hn17 hy18]
        show v0 = v0
        rfl
      · by_cases hm19 : c3 v1 p1031
        · obtain ⟨p1076, p1077, p1078, ea19, eb19⟩ := c3_elim hm19
          have e19_0 : (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078) = v1 := by grind
          subst e19_0
          have e19_1 : p1031 = p1077 := by grind
          subst e19_1
          rw [op_c3 hm11 hm15 hm19]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) v0) p1078)
          have hn20 : ¬ c1 (node (node (node (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) v0) p1078 := by
            intro h
            obtain ⟨p1089, p1090, p1091, p1092, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn21 : ¬ c2 (node (node (node (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) v0) p1078 := by
            intro h
            obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy22 : c3 (node (node (node (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) (node (node (node (node (node (node p1076 p1076) p1076) p1031) (node (node (node p1076 p1076) p1076) p1031)) (node (node (node p1076 p1076) p1076) p1031)) p1078)) v0) p1078 := c3_intro (node (node (node p1076 p1076) p1076) p1031) p1078 v0
          rw [op_c3 hn20 hn21 hy22]
          show v0 = v0
          rfl
        · rw [op_free hm11 hm15 hm19]
          show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1031))
          by_cases hm23 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1031)
          · obtain ⟨p1099, p1100, p1101, p1102, ea23, eb23⟩ := c1_elim hm23
            have e23_0 : (node p1101 p1102) = p1031 := by grind
            subst e23_0
            have e23_1 : v1 = p1099 := by grind
            subst e23_1
            have e23_2 : v0 = p1100 := by grind
            subst e23_2
            rw [op_c1 hm23]
            show v0 = v0
            rfl
          · have hy24 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1031) := c2_intro v1 v0 p1031
            rw [op_c2 hm23 hy24]
            show v0 = v0
            rfl
  · by_cases hm25 : c2 v2 v3
    · obtain ⟨p1120, p1121, p1122, ea25, eb25⟩ := c2_elim hm25
      have e25_0 : (node (node (node p1120 p1120) p1120) p1121) = v2 := by grind
      subst e25_0
      have e25_1 : (node p1120 p1122) = v3 := by grind
      subst e25_1
      rw [op_c2 hm10 hm25]
      show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1121))
      by_cases hm26 : c1 v1 p1121
      · obtain ⟨p1130, p1131, p1132, p1133, ea26, eb26⟩ := c1_elim hm26
        have e26_0 : (node (node (node p1130 p1130) p1130) p1131) = v1 := by grind
        subst e26_0
        have e26_1 : (node p1130 (node p1132 p1133)) = p1121 := by grind
        subst e26_1
        rw [op_c1 hm26]
        show v0 = (op (node (node (node (node (node (node p1130 p1130) p1130) p1131) (node (node (node p1130 p1130) p1130) p1131)) (node (node (node p1130 p1130) p1130) p1131)) v0) p1131)
        have hn27 : ¬ c1 (node (node (node (node (node (node p1130 p1130) p1130) p1131) (node (node (node p1130 p1130) p1130) p1131)) (node (node (node p1130 p1130) p1130) p1131)) v0) p1131 := by
          intro h
          obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn28 : ¬ c2 (node (node (node (node (node (node p1130 p1130) p1130) p1131) (node (node (node p1130 p1130) p1130) p1131)) (node (node (node p1130 p1130) p1130) p1131)) v0) p1131 := by
          intro h
          obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy29 : c3 (node (node (node (node (node (node p1130 p1130) p1130) p1131) (node (node (node p1130 p1130) p1130) p1131)) (node (node (node p1130 p1130) p1130) p1131)) v0) p1131 := c3_intro p1130 p1131 v0
        rw [op_c3 hn27 hn28 hy29]
        show v0 = v0
        rfl
      · by_cases hm30 : c2 v1 p1121
        · obtain ⟨p1152, p1153, p1154, ea30, eb30⟩ := c2_elim hm30
          have e30_0 : (node (node (node p1152 p1152) p1152) p1153) = v1 := by grind
          subst e30_0
          have e30_1 : (node p1152 p1154) = p1121 := by grind
          subst e30_1
          rw [op_c2 hm26 hm30]
          show v0 = (op (node (node (node (node (node (node p1152 p1152) p1152) p1153) (node (node (node p1152 p1152) p1152) p1153)) (node (node (node p1152 p1152) p1152) p1153)) v0) p1153)
          have hn31 : ¬ c1 (node (node (node (node (node (node p1152 p1152) p1152) p1153) (node (node (node p1152 p1152) p1152) p1153)) (node (node (node p1152 p1152) p1152) p1153)) v0) p1153 := by
            intro h
            obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn32 : ¬ c2 (node (node (node (node (node (node p1152 p1152) p1152) p1153) (node (node (node p1152 p1152) p1152) p1153)) (node (node (node p1152 p1152) p1152) p1153)) v0) p1153 := by
            intro h
            obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy33 : c3 (node (node (node (node (node (node p1152 p1152) p1152) p1153) (node (node (node p1152 p1152) p1152) p1153)) (node (node (node p1152 p1152) p1152) p1153)) v0) p1153 := c3_intro p1152 p1153 v0
          rw [op_c3 hn31 hn32 hy33]
          show v0 = v0
          rfl
        · by_cases hm34 : c3 v1 p1121
          · obtain ⟨p1176, p1177, p1178, ea34, eb34⟩ := c3_elim hm34
            have e34_0 : (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178) = v1 := by grind
            subst e34_0
            have e34_1 : p1121 = p1177 := by grind
            subst e34_1
            rw [op_c3 hm26 hm30 hm34]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) v0) p1178)
            have hn35 : ¬ c1 (node (node (node (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) v0) p1178 := by
              intro h
              obtain ⟨p1193, p1194, p1195, p1196, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn36 : ¬ c2 (node (node (node (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) v0) p1178 := by
              intro h
              obtain ⟨p1197, p1198, p1199, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy37 : c3 (node (node (node (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) (node (node (node (node (node (node p1176 p1176) p1176) p1121) (node (node (node p1176 p1176) p1176) p1121)) (node (node (node p1176 p1176) p1176) p1121)) p1178)) v0) p1178 := c3_intro (node (node (node p1176 p1176) p1176) p1121) p1178 v0
            rw [op_c3 hn35 hn36 hy37]
            show v0 = v0
            rfl
          · rw [op_free hm26 hm30 hm34]
            show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1121))
            by_cases hm38 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1121)
            · obtain ⟨p1203, p1204, p1205, p1206, ea38, eb38⟩ := c1_elim hm38
              have e38_0 : (node p1205 p1206) = p1121 := by grind
              subst e38_0
              have e38_1 : v1 = p1203 := by grind
              subst e38_1
              have e38_2 : v0 = p1204 := by grind
              subst e38_2
              rw [op_c1 hm38]
              show v0 = v0
              rfl
            · have hy39 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1121) := c2_intro v1 v0 p1121
              rw [op_c2 hm38 hy39]
              show v0 = v0
              rfl
    · by_cases hm40 : c3 v2 v3
      · obtain ⟨p1228, p1229, p1230, ea40, eb40⟩ := c3_elim hm40
        have e40_0 : (node (node (node (node (node (node p1228 p1228) p1228) v3) (node (node (node p1228 p1228) p1228) v3)) (node (node (node p1228 p1228) p1228) v3)) p1230) = v2 := by grind
        subst e40_0
        have e40_1 : v3 = p1229 := by grind
        subst e40_1
        rw [op_c3 hm10 hm25 hm40]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1230))
        by_cases hm41 : c1 v1 p1230
        · obtain ⟨p1241, p1242, p1243, p1244, ea41, eb41⟩ := c1_elim hm41
          have e41_0 : (node (node (node p1241 p1241) p1241) p1242) = v1 := by grind
          subst e41_0
          have e41_1 : (node p1241 (node p1243 p1244)) = p1230 := by grind
          subst e41_1
          rw [op_c1 hm41]
          show v0 = (op (node (node (node (node (node (node p1241 p1241) p1241) p1242) (node (node (node p1241 p1241) p1241) p1242)) (node (node (node p1241 p1241) p1241) p1242)) v0) p1242)
          have hn42 : ¬ c1 (node (node (node (node (node (node p1241 p1241) p1241) p1242) (node (node (node p1241 p1241) p1241) p1242)) (node (node (node p1241 p1241) p1241) p1242)) v0) p1242 := by
            intro h
            obtain ⟨p1256, p1257, p1258, p1259, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn43 : ¬ c2 (node (node (node (node (node (node p1241 p1241) p1241) p1242) (node (node (node p1241 p1241) p1241) p1242)) (node (node (node p1241 p1241) p1241) p1242)) v0) p1242 := by
            intro h
            obtain ⟨p1260, p1261, p1262, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy44 : c3 (node (node (node (node (node (node p1241 p1241) p1241) p1242) (node (node (node p1241 p1241) p1241) p1242)) (node (node (node p1241 p1241) p1241) p1242)) v0) p1242 := c3_intro p1241 p1242 v0
          rw [op_c3 hn42 hn43 hy44]
          show v0 = v0
          rfl
        · by_cases hm45 : c2 v1 p1230
          · obtain ⟨p1266, p1267, p1268, ea45, eb45⟩ := c2_elim hm45
            have e45_0 : (node (node (node p1266 p1266) p1266) p1267) = v1 := by grind
            subst e45_0
            have e45_1 : (node p1266 p1268) = p1230 := by grind
            subst e45_1
            rw [op_c2 hm41 hm45]
            show v0 = (op (node (node (node (node (node (node p1266 p1266) p1266) p1267) (node (node (node p1266 p1266) p1266) p1267)) (node (node (node p1266 p1266) p1266) p1267)) v0) p1267)
            have hn46 : ¬ c1 (node (node (node (node (node (node p1266 p1266) p1266) p1267) (node (node (node p1266 p1266) p1266) p1267)) (node (node (node p1266 p1266) p1266) p1267)) v0) p1267 := by
              intro h
              obtain ⟨p1283, p1284, p1285, p1286, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn47 : ¬ c2 (node (node (node (node (node (node p1266 p1266) p1266) p1267) (node (node (node p1266 p1266) p1266) p1267)) (node (node (node p1266 p1266) p1266) p1267)) v0) p1267 := by
              intro h
              obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy48 : c3 (node (node (node (node (node (node p1266 p1266) p1266) p1267) (node (node (node p1266 p1266) p1266) p1267)) (node (node (node p1266 p1266) p1266) p1267)) v0) p1267 := c3_intro p1266 p1267 v0
            rw [op_c3 hn46 hn47 hy48]
            show v0 = v0
            rfl
          · by_cases hm49 : c3 v1 p1230
            · obtain ⟨p1293, p1294, p1295, ea49, eb49⟩ := c3_elim hm49
              have e49_0 : (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295) = v1 := by grind
              subst e49_0
              have e49_1 : p1230 = p1294 := by grind
              subst e49_1
              rw [op_c3 hm41 hm45 hm49]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) v0) p1295)
              have hn50 : ¬ c1 (node (node (node (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) v0) p1295 := by
                intro h
                obtain ⟨p1313, p1314, p1315, p1316, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn51 : ¬ c2 (node (node (node (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) v0) p1295 := by
                intro h
                obtain ⟨p1317, p1318, p1319, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy52 : c3 (node (node (node (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) (node (node (node (node (node (node p1293 p1293) p1293) p1230) (node (node (node p1293 p1293) p1293) p1230)) (node (node (node p1293 p1293) p1293) p1230)) p1295)) v0) p1295 := c3_intro (node (node (node p1293 p1293) p1293) p1230) p1295 v0
              rw [op_c3 hn50 hn51 hy52]
              show v0 = v0
              rfl
            · rw [op_free hm41 hm45 hm49]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1230))
              by_cases hm53 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1230)
              · obtain ⟨p1323, p1324, p1325, p1326, ea53, eb53⟩ := c1_elim hm53
                have e53_0 : (node p1325 p1326) = p1230 := by grind
                subst e53_0
                have e53_1 : v1 = p1323 := by grind
                subst e53_1
                have e53_2 : v0 = p1324 := by grind
                subst e53_2
                rw [op_c1 hm53]
                show v0 = v0
                rfl
              · have hy54 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1230) := c2_intro v1 v0 p1230
                rw [op_c2 hm53 hy54]
                show v0 = v0
                rfl
      · rw [op_free hm10 hm25 hm40]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 v3)))
        by_cases hm55 : c1 v1 (node v2 v3)
        · obtain ⟨p1351, p1352, p1353, p1354, ea55, eb55⟩ := c1_elim hm55
          have e55_0 : (node (node (node v2 v2) v2) p1352) = v1 := by grind
          subst e55_0
          have e55_1 : (node p1353 p1354) = v3 := by grind
          subst e55_1
          have e55_2 : v2 = p1351 := by grind
          subst e55_2
          rw [op_c1 hm55]
          show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1352) (node (node (node v2 v2) v2) p1352)) (node (node (node v2 v2) v2) p1352)) v0) p1352)
          have hn56 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1352) (node (node (node v2 v2) v2) p1352)) (node (node (node v2 v2) v2) p1352)) v0) p1352 := by
            intro h
            obtain ⟨p1369, p1370, p1371, p1372, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn57 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1352) (node (node (node v2 v2) v2) p1352)) (node (node (node v2 v2) v2) p1352)) v0) p1352 := by
            intro h
            obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy58 : c3 (node (node (node (node (node (node v2 v2) v2) p1352) (node (node (node v2 v2) v2) p1352)) (node (node (node v2 v2) v2) p1352)) v0) p1352 := c3_intro v2 p1352 v0
          rw [op_c3 hn56 hn57 hy58]
          show v0 = v0
          rfl
        · by_cases hm59 : c2 v1 (node v2 v3)
          · obtain ⟨p1379, p1380, p1381, ea59, eb59⟩ := c2_elim hm59
            have e59_0 : (node (node (node v2 v2) v2) p1380) = v1 := by grind
            subst e59_0
            have e59_1 : v2 = p1379 := by grind
            subst e59_1
            have e59_2 : v3 = p1381 := by grind
            subst e59_2
            rw [op_c2 hm55 hm59]
            show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1380) (node (node (node v2 v2) v2) p1380)) (node (node (node v2 v2) v2) p1380)) v0) p1380)
            have hn60 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1380) (node (node (node v2 v2) v2) p1380)) (node (node (node v2 v2) v2) p1380)) v0) p1380 := by
              intro h
              obtain ⟨p1399, p1400, p1401, p1402, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn61 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1380) (node (node (node v2 v2) v2) p1380)) (node (node (node v2 v2) v2) p1380)) v0) p1380 := by
              intro h
              obtain ⟨p1403, p1404, p1405, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy62 : c3 (node (node (node (node (node (node v2 v2) v2) p1380) (node (node (node v2 v2) v2) p1380)) (node (node (node v2 v2) v2) p1380)) v0) p1380 := c3_intro v2 p1380 v0
            rw [op_c3 hn60 hn61 hy62]
            show v0 = v0
            rfl
          · by_cases hm63 : c3 v1 (node v2 v3)
            · obtain ⟨p1409, p1410, p1411, ea63, eb63⟩ := c3_elim hm63
              have e63_0 : (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411) = v1 := by grind
              subst e63_0
              have e63_1 : (node v2 v3) = p1410 := by grind
              subst e63_1
              rw [op_c3 hm55 hm59 hm63]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) v0) p1411)
              have hn64 : ¬ c1 (node (node (node (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) v0) p1411 := by
                intro h
                obtain ⟨p1432, p1433, p1434, p1435, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn65 : ¬ c2 (node (node (node (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) v0) p1411 := by
                intro h
                obtain ⟨p1436, p1437, p1438, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy66 : c3 (node (node (node (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) (node (node (node (node (node (node p1409 p1409) p1409) (node v2 v3)) (node (node (node p1409 p1409) p1409) (node v2 v3))) (node (node (node p1409 p1409) p1409) (node v2 v3))) p1411)) v0) p1411 := c3_intro (node (node (node p1409 p1409) p1409) (node v2 v3)) p1411 v0
              rw [op_c3 hn64 hn65 hy66]
              show v0 = v0
              rfl
            · rw [op_free hm55 hm59 hm63]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 v3)))
              have hy67 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 v3)) := c1_intro v1 v0 v2 v3
              rw [op_c1 hy67]
              show v0 = v0
              rfl

end MDLab.TermModel.A26249c48e8

#print axioms MDLab.TermModel.A26249c48e8.law
