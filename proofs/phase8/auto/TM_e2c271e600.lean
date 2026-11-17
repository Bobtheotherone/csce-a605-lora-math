/-!
# A term model for  x = (((y*y)*x)*y)*((y*z)*w)  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ae2c271e600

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

/-- rule 1:  (node (node (node X0 X0) X1) X0) * (node (node X0 X2) X3)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (l (l (l a)))) ∧ b = (node (node (l (l (l a))) (r (l b))) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X1) X0) ∧ b = (node (node X0 X2) X3) :=
  ⟨(l (l (l a))), (r (l a)), (r (l b)), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X1) X0) (node (node X0 X2) X3) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) X2) (node (node X0 X0) X1)) * X1  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a)))))) (r (l a))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a)))))) ∧ b = (r (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) X2) (node (node X0 X0) X1)) ∧ b = X1 :=
  ⟨(l (l (l (l (l a))))), (r (l (l (l a)))), (r (l a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) X2) (node (node X0 X0) X1)) X1 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node X0 X0) X1) X0) (node (node (node X0 X0) X1) X0)) X2) (node (node (node X0 X0) X1) X0)) * (node X1 X3)  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (r (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (r (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (r (l a))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (r (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) ∧ b = (node (r (l (l (l (l a))))) (r b))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) X1) X0) (node (node (node X0 X0) X1) X0)) X2) (node (node (node X0 X0) X1) X0)) ∧ b = (node X1 X3) :=
  ⟨(l (l (l (l (l (l a)))))), (r (l (l (l (l a))))), (r (l a)), (r b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node (node (node X0 X0) X1) X0) (node (node (node X0 X0) X1) X0)) X2) (node (node (node X0 X0) X1) X0)) (node X1 X3) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) X3) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) * X2  ->  X3 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a))))))))) (r (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a)))))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a))))))))) (r (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a)))))))))) (l (l (l (l (l (l a)))))))) (r (l a))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a))))))))) (r (l (r (l (l (l (l a)))))))) (l (l (l (r (l (l (l (l a)))))))))) (l (l (l (l (l (l a)))))))) ∧ b = (r (l (r (l (l (l (l a)))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) X3) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) ∧ b = X2 :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (l (r (l (l (l (l a)))))))), (r (l (r (l (l (l (l a))))))), (r (l a)), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) X3) (node (node (node X0 X0) (node (node (node X1 X1) X2) X1)) X0)) X2 := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (r (l a)) else if c3 a b then (r (l a)) else if c4 a b then (r (l a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (r (l a)) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v0) v1) (op (op v1 v2) v3)) := by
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
    obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1011, p1012, p1013, p1014, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op (node v1 v1) v0) v1) (op (op v1 v2) v3))
  have hn5 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1015, p1016, p1017, p1018, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn7 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1022, p1023, p1024, p1025, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c4 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1026, p1027, p1028, p1029, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6 hn7 hn8]
  show v0 = (op (op (node (node v1 v1) v0) v1) (op (op v1 v2) v3))
  have hn9 : ¬ c1 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn10 : ¬ c2 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn11 : ¬ c3 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn12 : ¬ c4 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn9 hn10 hn11 hn12]
  show v0 = (op (node (node (node v1 v1) v0) v1) (op (op v1 v2) v3))
  by_cases hm13 : c1 v1 v2
  · obtain ⟨p1045, p1046, p1047, p1048, ea13, eb13⟩ := c1_elim hm13
    have e13_0 : (node (node (node p1045 p1045) p1046) p1045) = v1 := by grind
    subst e13_0
    have e13_1 : (node (node p1045 p1047) p1048) = v2 := by grind
    subst e13_1
    rw [op_c1 hm13]
    show v0 = (op (node (node (node (node (node (node p1045 p1045) p1046) p1045) (node (node (node p1045 p1045) p1046) p1045)) v0) (node (node (node p1045 p1045) p1046) p1045)) (op p1046 v3))
    by_cases hm14 : c1 p1046 v3
    · obtain ⟨p1053, p1054, p1055, p1056, ea14, eb14⟩ := c1_elim hm14
      have e14_0 : (node (node p1053 p1055) p1056) = v3 := by grind
      subst e14_0
      have e14_1 : (node (node (node p1053 p1053) p1054) p1053) = p1046 := by grind
      subst e14_1
      rw [op_c1 hm14]
      show v0 = (op (node (node (node (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) v0) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) p1054)
      have hn15 : ¬ c1 (node (node (node (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) v0) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) p1054 := by
        intro h
        obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node (node (node (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) v0) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) p1054 := by
        intro h
        obtain ⟨p1065, p1066, p1067, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c3 (node (node (node (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) v0) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) p1054 := by
        intro h
        obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy18 : c4 (node (node (node (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) v0) (node (node (node p1045 p1045) (node (node (node p1053 p1053) p1054) p1053)) p1045)) p1054 := c4_intro p1045 p1053 p1054 v0
      rw [op_c4 hn15 hn16 hn17 hy18]
      show v0 = v0
      rfl
    · by_cases hm19 : c2 p1046 v3
      · obtain ⟨p1076, p1077, p1078, ea19, eb19⟩ := c2_elim hm19
        have e19_0 : (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3)) = p1046 := by grind
        subst e19_0
        have e19_1 : v3 = p1077 := by grind
        subst e19_1
        rw [op_c2 hm14 hm19]
        show v0 = (op (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) p1078)
        have hn20 : ¬ c1 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) p1078 := by
          intro h
          obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn21 : ¬ c2 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) p1078 := by
          intro h
          obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn22 : ¬ c3 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) p1078 := by
          intro h
          obtain ⟨p1093, p1094, p1095, p1096, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy23 : c4 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node p1076 p1076) v3) (node (node p1076 p1076) v3)) p1078) (node (node p1076 p1076) v3))) p1045)) p1078 := c4_intro p1045 (node (node p1076 p1076) v3) p1078 v0
        rw [op_c4 hn20 hn21 hn22 hy23]
        show v0 = v0
        rfl
      · by_cases hm24 : c3 p1046 v3
        · obtain ⟨p1101, p1102, p1103, p1104, ea24, eb24⟩ := c3_elim hm24
          have e24_0 : (node p1102 p1104) = v3 := by grind
          subst e24_0
          have e24_1 : (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101)) = p1046 := by grind
          subst e24_1
          rw [op_c3 hm14 hm19 hm24]
          show v0 = (op (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) p1103)
          have hn25 : ¬ c1 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) p1103 := by
            intro h
            obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn26 : ¬ c2 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) p1103 := by
            intro h
            obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn27 : ¬ c3 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) p1103 := by
            intro h
            obtain ⟨p1123, p1124, p1125, p1126, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy28 : c4 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1101 p1101) p1102) p1101) (node (node (node p1101 p1101) p1102) p1101)) p1103) (node (node (node p1101 p1101) p1102) p1101))) p1045)) p1103 := c4_intro p1045 (node (node (node p1101 p1101) p1102) p1101) p1103 v0
          rw [op_c4 hn25 hn26 hn27 hy28]
          show v0 = v0
          rfl
        · by_cases hm29 : c4 p1046 v3
          · obtain ⟨p1131, p1132, p1133, p1134, ea29, eb29⟩ := c4_elim hm29
            have e29_0 : (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) = p1046 := by grind
            subst e29_0
            have e29_1 : v3 = p1133 := by grind
            subst e29_1
            rw [op_c4 hm14 hm19 hm24 hm29]
            show v0 = (op (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) p1134)
            have hn30 : ¬ c1 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) p1134 := by
              intro h
              obtain ⟨p1150, p1151, p1152, p1153, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn31 : ¬ c2 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) p1134 := by
              intro h
              obtain ⟨p1154, p1155, p1156, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn32 : ¬ c3 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) p1134 := by
              intro h
              obtain ⟨p1157, p1158, p1159, p1160, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy33 : c4 (node (node (node (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) v0) (node (node (node p1045 p1045) (node (node (node (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131)) p1134) (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131))) p1045)) p1134 := c4_intro p1045 (node (node (node p1131 p1131) (node (node (node p1132 p1132) v3) p1132)) p1131) p1134 v0
            rw [op_c4 hn30 hn31 hn32 hy33]
            show v0 = v0
            rfl
          · rw [op_free hm14 hm19 hm24 hm29]
            show v0 = (op (node (node (node (node (node (node p1045 p1045) p1046) p1045) (node (node (node p1045 p1045) p1046) p1045)) v0) (node (node (node p1045 p1045) p1046) p1045)) (node p1046 v3))
            have hn34 : ¬ c1 (node (node (node (node (node (node p1045 p1045) p1046) p1045) (node (node (node p1045 p1045) p1046) p1045)) v0) (node (node (node p1045 p1045) p1046) p1045)) (node p1046 v3) := by
              intro h
              obtain ⟨p1165, p1166, p1167, p1168, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn35 : ¬ c2 (node (node (node (node (node (node p1045 p1045) p1046) p1045) (node (node (node p1045 p1045) p1046) p1045)) v0) (node (node (node p1045 p1045) p1046) p1045)) (node p1046 v3) := by
              intro h
              obtain ⟨p1169, p1170, p1171, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy36 : c3 (node (node (node (node (node (node p1045 p1045) p1046) p1045) (node (node (node p1045 p1045) p1046) p1045)) v0) (node (node (node p1045 p1045) p1046) p1045)) (node p1046 v3) := c3_intro p1045 p1046 v0 v3
            rw [op_c3 hn34 hn35 hy36]
            show v0 = v0
            rfl
  · by_cases hm37 : c2 v1 v2
    · obtain ⟨p1176, p1177, p1178, ea37, eb37⟩ := c2_elim hm37
      have e37_0 : (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) = v1 := by grind
      subst e37_0
      have e37_1 : v2 = p1177 := by grind
      subst e37_1
      rw [op_c2 hm13 hm37]
      show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) (op p1178 v3))
      by_cases hm38 : c1 p1178 v3
      · obtain ⟨p1186, p1187, p1188, p1189, ea38, eb38⟩ := c1_elim hm38
        have e38_0 : (node (node p1186 p1188) p1189) = v3 := by grind
        subst e38_0
        have e38_1 : (node (node (node p1186 p1186) p1187) p1186) = p1178 := by grind
        subst e38_1
        rw [op_c1 hm38]
        show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) p1187)
        have hn39 : ¬ c1 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) p1187 := by
          intro h
          obtain ⟨p1198, p1199, p1200, p1201, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn40 : ¬ c2 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) p1187 := by
          intro h
          obtain ⟨p1202, p1203, p1204, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn41 : ¬ c3 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) p1187 := by
          intro h
          obtain ⟨p1205, p1206, p1207, p1208, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy42 : c4 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node p1186 p1186) p1187) p1186)) (node (node p1176 p1176) v2))) p1187 := c4_intro (node (node p1176 p1176) v2) p1186 p1187 v0
        rw [op_c4 hn39 hn40 hn41 hy42]
        show v0 = v0
        rfl
      · by_cases hm43 : c2 p1178 v3
        · obtain ⟨p1213, p1214, p1215, ea43, eb43⟩ := c2_elim hm43
          have e43_0 : (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3)) = p1178 := by grind
          subst e43_0
          have e43_1 : v3 = p1214 := by grind
          subst e43_1
          rw [op_c2 hm38 hm43]
          show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) p1215)
          have hn44 : ¬ c1 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) p1215 := by
            intro h
            obtain ⟨p1227, p1228, p1229, p1230, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn45 : ¬ c2 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) p1215 := by
            intro h
            obtain ⟨p1231, p1232, p1233, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn46 : ¬ c3 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) p1215 := by
            intro h
            obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy47 : c4 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node p1213 p1213) v3) (node (node p1213 p1213) v3)) p1215) (node (node p1213 p1213) v3))) (node (node p1176 p1176) v2))) p1215 := c4_intro (node (node p1176 p1176) v2) (node (node p1213 p1213) v3) p1215 v0
          rw [op_c4 hn44 hn45 hn46 hy47]
          show v0 = v0
          rfl
        · by_cases hm48 : c3 p1178 v3
          · obtain ⟨p1242, p1243, p1244, p1245, ea48, eb48⟩ := c3_elim hm48
            have e48_0 : (node p1243 p1245) = v3 := by grind
            subst e48_0
            have e48_1 : (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242)) = p1178 := by grind
            subst e48_1
            rw [op_c3 hm38 hm43 hm48]
            show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) p1244)
            have hn49 : ¬ c1 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) p1244 := by
              intro h
              obtain ⟨p1261, p1262, p1263, p1264, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn50 : ¬ c2 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) p1244 := by
              intro h
              obtain ⟨p1265, p1266, p1267, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn51 : ¬ c3 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) p1244 := by
              intro h
              obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy52 : c4 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1242 p1242) p1243) p1242) (node (node (node p1242 p1242) p1243) p1242)) p1244) (node (node (node p1242 p1242) p1243) p1242))) (node (node p1176 p1176) v2))) p1244 := c4_intro (node (node p1176 p1176) v2) (node (node (node p1242 p1242) p1243) p1242) p1244 v0
            rw [op_c4 hn49 hn50 hn51 hy52]
            show v0 = v0
            rfl
          · by_cases hm53 : c4 p1178 v3
            · obtain ⟨p1276, p1277, p1278, p1279, ea53, eb53⟩ := c4_elim hm53
              have e53_0 : (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) = p1178 := by grind
              subst e53_0
              have e53_1 : v3 = p1278 := by grind
              subst e53_1
              rw [op_c4 hm38 hm43 hm48 hm53]
              show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) p1279)
              have hn54 : ¬ c1 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) p1279 := by
                intro h
                obtain ⟨p1299, p1300, p1301, p1302, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn55 : ¬ c2 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) p1279 := by
                intro h
                obtain ⟨p1303, p1304, p1305, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn56 : ¬ c3 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) p1279 := by
                intro h
                obtain ⟨p1306, p1307, p1308, p1309, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy57 : c4 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) (node (node (node (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276)) p1279) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276))) (node (node p1176 p1176) v2))) p1279 := c4_intro (node (node p1176 p1176) v2) (node (node (node p1276 p1276) (node (node (node p1277 p1277) v3) p1277)) p1276) p1279 v0
              rw [op_c4 hn54 hn55 hn56 hy57]
              show v0 = v0
              rfl
            · rw [op_free hm38 hm43 hm48 hm53]
              show v0 = (op (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) (node p1178 v3))
              have hn58 : ¬ c1 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) (node p1178 v3) := by
                intro h
                obtain ⟨p1314, p1315, p1316, p1317, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn59 : ¬ c2 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) (node p1178 v3) := by
                intro h
                obtain ⟨p1318, p1319, p1320, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy60 : c3 (node (node (node (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2)) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) v0) (node (node (node (node (node p1176 p1176) v2) (node (node p1176 p1176) v2)) p1178) (node (node p1176 p1176) v2))) (node p1178 v3) := c3_intro (node (node p1176 p1176) v2) p1178 v0 v3
              rw [op_c3 hn58 hn59 hy60]
              show v0 = v0
              rfl
    · by_cases hm61 : c3 v1 v2
      · obtain ⟨p1325, p1326, p1327, p1328, ea61, eb61⟩ := c3_elim hm61
        have e61_0 : (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) = v1 := by grind
        subst e61_0
        have e61_1 : (node p1326 p1328) = v2 := by grind
        subst e61_1
        rw [op_c3 hm13 hm37 hm61]
        show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) (op p1327 v3))
        by_cases hm62 : c1 p1327 v3
        · obtain ⟨p1340, p1341, p1342, p1343, ea62, eb62⟩ := c1_elim hm62
          have e62_0 : (node (node p1340 p1342) p1343) = v3 := by grind
          subst e62_0
          have e62_1 : (node (node (node p1340 p1340) p1341) p1340) = p1327 := by grind
          subst e62_1
          rw [op_c1 hm62]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) p1341)
          have hn63 : ¬ c1 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) p1341 := by
            intro h
            obtain ⟨p1355, p1356, p1357, p1358, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn64 : ¬ c2 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) p1341 := by
            intro h
            obtain ⟨p1359, p1360, p1361, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn65 : ¬ c3 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) p1341 := by
            intro h
            obtain ⟨p1362, p1363, p1364, p1365, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy66 : c4 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node p1340 p1340) p1341) p1340)) (node (node (node p1325 p1325) p1326) p1325))) p1341 := c4_intro (node (node (node p1325 p1325) p1326) p1325) p1340 p1341 v0
          rw [op_c4 hn63 hn64 hn65 hy66]
          show v0 = v0
          rfl
        · by_cases hm67 : c2 p1327 v3
          · obtain ⟨p1370, p1371, p1372, ea67, eb67⟩ := c2_elim hm67
            have e67_0 : (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3)) = p1327 := by grind
            subst e67_0
            have e67_1 : v3 = p1371 := by grind
            subst e67_1
            rw [op_c2 hm62 hm67]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) p1372)
            have hn68 : ¬ c1 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) p1372 := by
              intro h
              obtain ⟨p1387, p1388, p1389, p1390, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn69 : ¬ c2 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) p1372 := by
              intro h
              obtain ⟨p1391, p1392, p1393, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn70 : ¬ c3 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) p1372 := by
              intro h
              obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy71 : c4 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node p1370 p1370) v3) (node (node p1370 p1370) v3)) p1372) (node (node p1370 p1370) v3))) (node (node (node p1325 p1325) p1326) p1325))) p1372 := c4_intro (node (node (node p1325 p1325) p1326) p1325) (node (node p1370 p1370) v3) p1372 v0
            rw [op_c4 hn68 hn69 hn70 hy71]
            show v0 = v0
            rfl
          · by_cases hm72 : c3 p1327 v3
            · obtain ⟨p1402, p1403, p1404, p1405, ea72, eb72⟩ := c3_elim hm72
              have e72_0 : (node p1403 p1405) = v3 := by grind
              subst e72_0
              have e72_1 : (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402)) = p1327 := by grind
              subst e72_1
              rw [op_c3 hm62 hm67 hm72]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) p1404)
              have hn73 : ¬ c1 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) p1404 := by
                intro h
                obtain ⟨p1424, p1425, p1426, p1427, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn74 : ¬ c2 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) p1404 := by
                intro h
                obtain ⟨p1428, p1429, p1430, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn75 : ¬ c3 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) p1404 := by
                intro h
                obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy76 : c4 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1402 p1402) p1403) p1402) (node (node (node p1402 p1402) p1403) p1402)) p1404) (node (node (node p1402 p1402) p1403) p1402))) (node (node (node p1325 p1325) p1326) p1325))) p1404 := c4_intro (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1402 p1402) p1403) p1402) p1404 v0
              rw [op_c4 hn73 hn74 hn75 hy76]
              show v0 = v0
              rfl
            · by_cases hm77 : c4 p1327 v3
              · obtain ⟨p1439, p1440, p1441, p1442, ea77, eb77⟩ := c4_elim hm77
                have e77_0 : (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) = p1327 := by grind
                subst e77_0
                have e77_1 : v3 = p1441 := by grind
                subst e77_1
                rw [op_c4 hm62 hm67 hm72 hm77]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) p1442)
                have hn78 : ¬ c1 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) p1442 := by
                  intro h
                  obtain ⟨p1465, p1466, p1467, p1468, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn79 : ¬ c2 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) p1442 := by
                  intro h
                  obtain ⟨p1469, p1470, p1471, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn80 : ¬ c3 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) p1442 := by
                  intro h
                  obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy81 : c4 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439)) p1442) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439))) (node (node (node p1325 p1325) p1326) p1325))) p1442 := c4_intro (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1439 p1439) (node (node (node p1440 p1440) v3) p1440)) p1439) p1442 v0
                rw [op_c4 hn78 hn79 hn80 hy81]
                show v0 = v0
                rfl
              · rw [op_free hm62 hm67 hm72 hm77]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) (node p1327 v3))
                have hn82 : ¬ c1 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) (node p1327 v3) := by
                  intro h
                  obtain ⟨p1480, p1481, p1482, p1483, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn83 : ¬ c2 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) (node p1327 v3) := by
                  intro h
                  obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy84 : c3 (node (node (node (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325)) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) v0) (node (node (node (node (node (node p1325 p1325) p1326) p1325) (node (node (node p1325 p1325) p1326) p1325)) p1327) (node (node (node p1325 p1325) p1326) p1325))) (node p1327 v3) := c3_intro (node (node (node p1325 p1325) p1326) p1325) p1327 v0 v3
                rw [op_c3 hn82 hn83 hy84]
                show v0 = v0
                rfl
      · by_cases hm85 : c4 v1 v2
        · obtain ⟨p1491, p1492, p1493, p1494, ea85, eb85⟩ := c4_elim hm85
          have e85_0 : (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) = v1 := by grind
          subst e85_0
          have e85_1 : v2 = p1493 := by grind
          subst e85_1
          rw [op_c4 hm13 hm37 hm61 hm85]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) (op p1494 v3))
          by_cases hm86 : c1 p1494 v3
          · obtain ⟨p1510, p1511, p1512, p1513, ea86, eb86⟩ := c1_elim hm86
            have e86_0 : (node (node p1510 p1512) p1513) = v3 := by grind
            subst e86_0
            have e86_1 : (node (node (node p1510 p1510) p1511) p1510) = p1494 := by grind
            subst e86_1
            rw [op_c1 hm86]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1511)
            have hn87 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1511 := by
              intro h
              obtain ⟨p1529, p1530, p1531, p1532, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn88 : ¬ c2 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1511 := by
              intro h
              obtain ⟨p1533, p1534, p1535, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn89 : ¬ c3 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1511 := by
              intro h
              obtain ⟨p1536, p1537, p1538, p1539, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy90 : c4 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node p1510 p1510) p1511) p1510)) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1511 := c4_intro (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) p1510 p1511 v0
            rw [op_c4 hn87 hn88 hn89 hy90]
            show v0 = v0
            rfl
          · by_cases hm91 : c2 p1494 v3
            · obtain ⟨p1544, p1545, p1546, ea91, eb91⟩ := c2_elim hm91
              have e91_0 : (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3)) = p1494 := by grind
              subst e91_0
              have e91_1 : v3 = p1545 := by grind
              subst e91_1
              rw [op_c2 hm86 hm91]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1546)
              have hn92 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1546 := by
                intro h
                obtain ⟨p1565, p1566, p1567, p1568, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn93 : ¬ c2 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1546 := by
                intro h
                obtain ⟨p1569, p1570, p1571, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn94 : ¬ c3 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1546 := by
                intro h
                obtain ⟨p1572, p1573, p1574, p1575, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy95 : c4 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node p1544 p1544) v3) (node (node p1544 p1544) v3)) p1546) (node (node p1544 p1544) v3))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1546 := c4_intro (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node p1544 p1544) v3) p1546 v0
              rw [op_c4 hn92 hn93 hn94 hy95]
              show v0 = v0
              rfl
            · by_cases hm96 : c3 p1494 v3
              · obtain ⟨p1580, p1581, p1582, p1583, ea96, eb96⟩ := c3_elim hm96
                have e96_0 : (node p1581 p1583) = v3 := by grind
                subst e96_0
                have e96_1 : (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580)) = p1494 := by grind
                subst e96_1
                rw [op_c3 hm86 hm91 hm96]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1582)
                have hn97 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1582 := by
                  intro h
                  obtain ⟨p1606, p1607, p1608, p1609, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn98 : ¬ c2 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1582 := by
                  intro h
                  obtain ⟨p1610, p1611, p1612, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn99 : ¬ c3 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1582 := by
                  intro h
                  obtain ⟨p1613, p1614, p1615, p1616, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy100 : c4 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1580 p1580) p1581) p1580) (node (node (node p1580 p1580) p1581) p1580)) p1582) (node (node (node p1580 p1580) p1581) p1580))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1582 := c4_intro (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1580 p1580) p1581) p1580) p1582 v0
                rw [op_c4 hn97 hn98 hn99 hy100]
                show v0 = v0
                rfl
              · by_cases hm101 : c4 p1494 v3
                · obtain ⟨p1621, p1622, p1623, p1624, ea101, eb101⟩ := c4_elim hm101
                  have e101_0 : (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) = p1494 := by grind
                  subst e101_0
                  have e101_1 : v3 = p1623 := by grind
                  subst e101_1
                  rw [op_c4 hm86 hm91 hm96 hm101]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1624)
                  have hn102 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1624 := by
                    intro h
                    obtain ⟨p1651, p1652, p1653, p1654, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn103 : ¬ c2 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1624 := by
                    intro h
                    obtain ⟨p1655, p1656, p1657, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn104 : ¬ c3 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1624 := by
                    intro h
                    obtain ⟨p1658, p1659, p1660, p1661, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy105 : c4 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621)) p1624) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621))) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) p1624 := c4_intro (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1621 p1621) (node (node (node p1622 p1622) v3) p1622)) p1621) p1624 v0
                  rw [op_c4 hn102 hn103 hn104 hy105]
                  show v0 = v0
                  rfl
                · rw [op_free hm86 hm91 hm96 hm101]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) (node p1494 v3))
                  have hn106 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) (node p1494 v3) := by
                    intro h
                    obtain ⟨p1666, p1667, p1668, p1669, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn107 : ¬ c2 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) (node p1494 v3) := by
                    intro h
                    obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy108 : c3 (node (node (node (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) v0) (node (node (node (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491)) p1494) (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491))) (node p1494 v3) := c3_intro (node (node (node p1491 p1491) (node (node (node p1492 p1492) v2) p1492)) p1491) p1494 v0 v3
                  rw [op_c3 hn106 hn107 hy108]
                  show v0 = v0
                  rfl
        · rw [op_free hm13 hm37 hm61 hm85]
          show v0 = (op (node (node (node v1 v1) v0) v1) (op (node v1 v2) v3))
          by_cases hm109 : c1 (node v1 v2) v3
          · obtain ⟨p1677, p1678, p1679, p1680, ea109, eb109⟩ := c1_elim hm109
            have e109_0 : (node (node v2 v2) p1678) = v1 := by grind
            subst e109_0
            have e109_1 : (node (node v2 p1679) p1680) = v3 := by grind
            subst e109_1
            have e109_2 : v2 = p1677 := by grind
            subst e109_2
            rw [op_c1 hm109]
            show v0 = (op (node (node (node (node (node v2 v2) p1678) (node (node v2 v2) p1678)) v0) (node (node v2 v2) p1678)) p1678)
            have hn110 : ¬ c1 (node (node (node (node (node v2 v2) p1678) (node (node v2 v2) p1678)) v0) (node (node v2 v2) p1678)) p1678 := by
              intro h
              obtain ⟨p1700, p1701, p1702, p1703, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy111 : c2 (node (node (node (node (node v2 v2) p1678) (node (node v2 v2) p1678)) v0) (node (node v2 v2) p1678)) p1678 := c2_intro v2 p1678 v0
            rw [op_c2 hn110 hy111]
            show v0 = v0
            rfl
          · by_cases hm112 : c2 (node v1 v2) v3
            · obtain ⟨p1707, p1708, p1709, ea112, eb112⟩ := c2_elim hm112
              have e112_0 : (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709) = v1 := by grind
              subst e112_0
              have e112_1 : (node (node p1707 p1707) v3) = v2 := by grind
              subst e112_1
              have e112_2 : v3 = p1708 := by grind
              subst e112_2
              rw [op_c2 hm109 hm112]
              show v0 = (op (node (node (node (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) v0) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) p1709)
              have hn113 : ¬ c1 (node (node (node (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) v0) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) p1709 := by
                intro h
                obtain ⟨p1732, p1733, p1734, p1735, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy114 : c2 (node (node (node (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) v0) (node (node (node (node p1707 p1707) v3) (node (node p1707 p1707) v3)) p1709)) p1709 := c2_intro (node (node p1707 p1707) v3) p1709 v0
              rw [op_c2 hn113 hy114]
              show v0 = v0
              rfl
            · by_cases hm115 : c3 (node v1 v2) v3
              · obtain ⟨p1739, p1740, p1741, p1742, ea115, eb115⟩ := c3_elim hm115
                have e115_0 : (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741) = v1 := by grind
                subst e115_0
                have e115_1 : (node (node (node p1739 p1739) p1740) p1739) = v2 := by grind
                subst e115_1
                have e115_2 : (node p1740 p1742) = v3 := by grind
                subst e115_2
                rw [op_c3 hm109 hm112 hm115]
                show v0 = (op (node (node (node (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) v0) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) p1741)
                have hn116 : ¬ c1 (node (node (node (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) v0) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) p1741 := by
                  intro h
                  obtain ⟨p1769, p1770, p1771, p1772, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy117 : c2 (node (node (node (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) v0) (node (node (node (node (node p1739 p1739) p1740) p1739) (node (node (node p1739 p1739) p1740) p1739)) p1741)) p1741 := c2_intro (node (node (node p1739 p1739) p1740) p1739) p1741 v0
                rw [op_c2 hn116 hy117]
                show v0 = v0
                rfl
              · by_cases hm118 : c4 (node v1 v2) v3
                · obtain ⟨p1776, p1777, p1778, p1779, ea118, eb118⟩ := c4_elim hm118
                  have e118_0 : (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779) = v1 := by grind
                  subst e118_0
                  have e118_1 : (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) = v2 := by grind
                  subst e118_1
                  have e118_2 : v3 = p1778 := by grind
                  subst e118_2
                  rw [op_c4 hm109 hm112 hm115 hm118]
                  show v0 = (op (node (node (node (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) v0) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) p1779)
                  have hn119 : ¬ c1 (node (node (node (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) v0) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) p1779 := by
                    intro h
                    obtain ⟨p1810, p1811, p1812, p1813, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy120 : c2 (node (node (node (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) v0) (node (node (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776)) p1779)) p1779 := c2_intro (node (node (node p1776 p1776) (node (node (node p1777 p1777) v3) p1777)) p1776) p1779 v0
                  rw [op_c2 hn119 hy120]
                  show v0 = v0
                  rfl
                · rw [op_free hm109 hm112 hm115 hm118]
                  show v0 = (op (node (node (node v1 v1) v0) v1) (node (node v1 v2) v3))
                  have hy121 : c1 (node (node (node v1 v1) v0) v1) (node (node v1 v2) v3) := c1_intro v1 v0 v2 v3
                  rw [op_c1 hy121]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Ae2c271e600

#print axioms MDLab.TermModel.Ae2c271e600.law
