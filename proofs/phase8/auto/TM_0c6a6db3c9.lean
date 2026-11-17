/-!
# A term model for  x = (y*y)*((x*(x*x))*(z*y))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A0c6a6db3c9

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

/-- rule 1:  (node X0 X0) * (node (node X1 (node X1 X1)) (node X2 X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (l a)) ∧ b = (node (node (l (l b)) (node (l (l b)) (l (l b)))) (node (l (r b)) (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X0) ∧ b = (node (node X1 (node X1 X1)) (node X2 X0)) :=
  ⟨(l a), (l (l b)), (l (r b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X0) (node (node X1 (node X1 X1)) (node X2 X0)) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node X0 X0)) (node X1 X2)) (node (node X0 (node X0 X0)) (node X1 X2))) * (node (node X3 (node X3 X3)) X0)  ->  X3 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (l (l a))) (l (l (l a))))) (node (l (r (l a))) (r (r (l a))))) (node (node (l (l (l a))) (node (l (l (l a))) (l (l (l a))))) (node (l (r (l a))) (r (r (l a)))))) ∧ b = (node (node (l (l b)) (node (l (l b)) (l (l b)))) (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node X0 X0)) (node X1 X2)) (node (node X0 (node X0 X0)) (node X1 X2))) ∧ b = (node (node X3 (node X3 X3)) X0) :=
  ⟨(l (l (l a))), (l (r (l a))), (r (r (l a))), (l (l b)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node X0 (node X0 X0)) (node X1 X2)) (node (node X0 (node X0 X0)) (node X1 X2))) (node (node X3 (node X3 X3)) X0) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 (node X0 X0)) X1) (node (node X0 (node X0 X0)) X1)) * (node (node X2 (node X2 X2)) X0)  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (l (l a))) (l (l (l a))))) (r (l a))) (node (node (l (l (l a))) (node (l (l (l a))) (l (l (l a))))) (r (l a)))) ∧ b = (node (node (l (l b)) (node (l (l b)) (l (l b)))) (l (l (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node X0 X0)) X1) (node (node X0 (node X0 X0)) X1)) ∧ b = (node (node X2 (node X2 X2)) X0) :=
  ⟨(l (l (l a))), (r (l a)), (l (l b)), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 (node X0 X0)) X1) (node (node X0 (node X0 X0)) X1)) (node (node X2 (node X2 X2)) X0) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l b)) else if c2 a b then (l (l b)) else if c3 a b then (l (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l b)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l b)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l b)) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v1) (op (op v0 (op v0 v0)) (op v2 v1))) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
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
  show v0 = (op (node v1 v1) (op (op v0 (op v0 v0)) (op v2 v1)))
  have hn4 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn5 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (node v1 v1) (op (op v0 (node v0 v0)) (op v2 v1)))
  have hn7 : ¬ c1 v0 (node v0 v0) := by
    intro h
    obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c2 v0 (node v0 v0) := by
    intro h
    obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn9 : ¬ c3 v0 (node v0 v0) := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn7 hn8 hn9]
  show v0 = (op (node v1 v1) (op (node v0 (node v0 v0)) (op v2 v1)))
  by_cases hm10 : c1 v2 v1
  · obtain ⟨p1030, p1031, p1032, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node p1031 (node p1031 p1031)) (node p1032 p1030)) = v1 := by grind
    subst e10_0
    have e10_1 : (node p1030 p1030) = v2 := by grind
    subst e10_1
    rw [op_c1 hm10]
    show v0 = (op (node (node (node p1031 (node p1031 p1031)) (node p1032 p1030)) (node (node p1031 (node p1031 p1031)) (node p1032 p1030))) (op (node v0 (node v0 v0)) p1031))
    have hn11 : ¬ c1 (node v0 (node v0 v0)) p1031 := by
      intro h
      obtain ⟨p1036, p1037, p1038, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn12 : ¬ c2 (node v0 (node v0 v0)) p1031 := by
      intro h
      obtain ⟨p1039, p1040, p1041, p1042, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn13 : ¬ c3 (node v0 (node v0 v0)) p1031 := by
      intro h
      obtain ⟨p1043, p1044, p1045, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn11 hn12 hn13]
    show v0 = (op (node (node (node p1031 (node p1031 p1031)) (node p1032 p1030)) (node (node p1031 (node p1031 p1031)) (node p1032 p1030))) (node (node v0 (node v0 v0)) p1031))
    have hn14 : ¬ c1 (node (node (node p1031 (node p1031 p1031)) (node p1032 p1030)) (node (node p1031 (node p1031 p1031)) (node p1032 p1030))) (node (node v0 (node v0 v0)) p1031) := by
      intro h
      obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy15 : c2 (node (node (node p1031 (node p1031 p1031)) (node p1032 p1030)) (node (node p1031 (node p1031 p1031)) (node p1032 p1030))) (node (node v0 (node v0 v0)) p1031) := c2_intro p1031 p1032 p1030 v0
    rw [op_c2 hn14 hy15]
    show v0 = v0
    rfl
  · by_cases hm16 : c2 v2 v1
    · obtain ⟨p1053, p1054, p1055, p1056, ea16, eb16⟩ := c2_elim hm16
      have e16_0 : (node (node p1056 (node p1056 p1056)) p1053) = v1 := by grind
      subst e16_0
      have e16_1 : (node (node (node p1053 (node p1053 p1053)) (node p1054 p1055)) (node (node p1053 (node p1053 p1053)) (node p1054 p1055))) = v2 := by grind
      subst e16_1
      rw [op_c2 hm10 hm16]
      show v0 = (op (node (node (node p1056 (node p1056 p1056)) p1053) (node (node p1056 (node p1056 p1056)) p1053)) (op (node v0 (node v0 v0)) p1056))
      have hn17 : ¬ c1 (node v0 (node v0 v0)) p1056 := by
        intro h
        obtain ⟨p1064, p1065, p1066, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c2 (node v0 (node v0 v0)) p1056 := by
        intro h
        obtain ⟨p1067, p1068, p1069, p1070, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn19 : ¬ c3 (node v0 (node v0 v0)) p1056 := by
        intro h
        obtain ⟨p1071, p1072, p1073, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn17 hn18 hn19]
      show v0 = (op (node (node (node p1056 (node p1056 p1056)) p1053) (node (node p1056 (node p1056 p1056)) p1053)) (node (node v0 (node v0 v0)) p1056))
      have hn20 : ¬ c1 (node (node (node p1056 (node p1056 p1056)) p1053) (node (node p1056 (node p1056 p1056)) p1053)) (node (node v0 (node v0 v0)) p1056) := by
        intro h
        obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      by_cases hm21 : c2 (node (node (node p1056 (node p1056 p1056)) p1053) (node (node p1056 (node p1056 p1056)) p1053)) (node (node v0 (node v0 v0)) p1056)
      · obtain ⟨p1077, p1078, p1079, p1080, ea21, eb21⟩ := c2_elim hm21
        have e21_0 : (node p1078 p1079) = p1053 := by grind
        subst e21_0
        have e21_1 : p1056 = p1077 := by grind
        subst e21_1
        have e21_2 : v0 = p1080 := by grind
        subst e21_2
        rw [op_c2 hn20 hm21]
        show v0 = v0
        rfl
      · have hy22 : c3 (node (node (node p1056 (node p1056 p1056)) p1053) (node (node p1056 (node p1056 p1056)) p1053)) (node (node v0 (node v0 v0)) p1056) := c3_intro p1056 p1053 v0
        rw [op_c3 hn20 hm21 hy22]
        show v0 = v0
        rfl
    · by_cases hm23 : c3 v2 v1
      · obtain ⟨p1091, p1092, p1093, ea23, eb23⟩ := c3_elim hm23
        have e23_0 : (node (node p1093 (node p1093 p1093)) p1091) = v1 := by grind
        subst e23_0
        have e23_1 : (node (node (node p1091 (node p1091 p1091)) p1092) (node (node p1091 (node p1091 p1091)) p1092)) = v2 := by grind
        subst e23_1
        rw [op_c3 hm10 hm16 hm23]
        show v0 = (op (node (node (node p1093 (node p1093 p1093)) p1091) (node (node p1093 (node p1093 p1093)) p1091)) (op (node v0 (node v0 v0)) p1093))
        have hn24 : ¬ c1 (node v0 (node v0 v0)) p1093 := by
          intro h
          obtain ⟨p1104, p1105, p1106, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn25 : ¬ c2 (node v0 (node v0 v0)) p1093 := by
          intro h
          obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn26 : ¬ c3 (node v0 (node v0 v0)) p1093 := by
          intro h
          obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn24 hn25 hn26]
        show v0 = (op (node (node (node p1093 (node p1093 p1093)) p1091) (node (node p1093 (node p1093 p1093)) p1091)) (node (node v0 (node v0 v0)) p1093))
        have hn27 : ¬ c1 (node (node (node p1093 (node p1093 p1093)) p1091) (node (node p1093 (node p1093 p1093)) p1091)) (node (node v0 (node v0 v0)) p1093) := by
          intro h
          obtain ⟨p1114, p1115, p1116, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        by_cases hm28 : c2 (node (node (node p1093 (node p1093 p1093)) p1091) (node (node p1093 (node p1093 p1093)) p1091)) (node (node v0 (node v0 v0)) p1093)
        · obtain ⟨p1117, p1118, p1119, p1120, ea28, eb28⟩ := c2_elim hm28
          have e28_0 : (node p1118 p1119) = p1091 := by grind
          subst e28_0
          have e28_1 : p1093 = p1117 := by grind
          subst e28_1
          have e28_2 : v0 = p1120 := by grind
          subst e28_2
          rw [op_c2 hn27 hm28]
          show v0 = v0
          rfl
        · have hy29 : c3 (node (node (node p1093 (node p1093 p1093)) p1091) (node (node p1093 (node p1093 p1093)) p1091)) (node (node v0 (node v0 v0)) p1093) := c3_intro p1093 p1091 v0
          rw [op_c3 hn27 hm28 hy29]
          show v0 = v0
          rfl
      · rw [op_free hm10 hm16 hm23]
        show v0 = (op (node v1 v1) (op (node v0 (node v0 v0)) (node v2 v1)))
        have hn30 : ¬ c1 (node v0 (node v0 v0)) (node v2 v1) := by
          intro h
          obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn31 : ¬ c2 (node v0 (node v0 v0)) (node v2 v1) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c3 (node v0 (node v0 v0)) (node v2 v1) := by
          intro h
          obtain ⟨p1142, p1143, p1144, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn30 hn31 hn32]
        show v0 = (op (node v1 v1) (node (node v0 (node v0 v0)) (node v2 v1)))
        have hy33 : c1 (node v1 v1) (node (node v0 (node v0 v0)) (node v2 v1)) := c1_intro v1 v0 v2
        rw [op_c1 hy33]
        show v0 = v0
        rfl

end MDLab.TermModel.A0c6a6db3c9

#print axioms MDLab.TermModel.A0c6a6db3c9.law
