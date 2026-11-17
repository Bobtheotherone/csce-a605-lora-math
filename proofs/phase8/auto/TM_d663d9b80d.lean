/-!
# A term model for  x = (((y*y)*x)*x)*((x*z)*w)  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ad663d9b80d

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

/-- rule 1:  (node (node (node X0 X0) X1) X1) * (node (node X1 X2) X3)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (r (l a))) ∧ b = (node (node (r (l a)) (r (l b))) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X1) X1) ∧ b = (node (node X1 X2) X3) :=
  ⟨(l (l (l a))), (r (l a)), (r (l b)), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X1) X1) (node (node X1 X2) X3) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X1 X1) X2)) * X2  ->  (node (node X1 X1) X2) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) ∧ b = (r (r (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X1 X1) X2)) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X1 X1) X2)) X2 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) (node (node (node X1 X1) X2) X2)) (node (node (node X1 X1) X2) X2)) * (node X2 X3)  ->  (node (node (node X1 X1) X2) X2) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (l (r (l a)))))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (l (r (l a)))))) ∧ b = (node (r (l (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) X2)) (node (node (node X1 X1) X2) X2)) ∧ b = (node X2 X3) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node X0 X0) (node (node (node X1 X1) X2) X2)) (node (node (node X1 X1) X2) X2)) (node X2 X3) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) * X3  ->  (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3)) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a))))))))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a))))))))) ∧ b = (r (l (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) ∧ b = X3 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (l (l (r (l (r (l a))))))), (r (l (r (l (r (l a)))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) (node (node (node X1 X1) (node (node (node X2 X2) X3) X3)) (node (node (node X2 X2) X3) X3))) X3 := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a)))) else if c3 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (l (r (l a))))) else if c4 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (l (r (l a))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v0) v0) (op (op v0 v2) v3)) := by
  by_cases hm1 : c1 v1 v1
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node (node p1000 p1000) (node p1000 p1000)) (node p1000 p1000)) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1000 p1000) = p1001 := by grind
    subst e1_1
    have e1_2 : (node p1000 p1000) = p1002 := by grind
    subst e1_2
    have e1_3 : (node p1000 p1000) = p1003 := by grind
    subst e1_3
    rw [op_c1 hm1]
    show v0 = (op (op (op (node p1000 p1000) v0) v0) (op (op v0 v2) v3))
    have hn2 : ¬ c1 (node p1000 p1000) v0 := by
      intro h
      obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn3 : ¬ c2 (node p1000 p1000) v0 := by
      intro h
      obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn4 : ¬ c3 (node p1000 p1000) v0 := by
      intro h
      obtain ⟨p1015, p1016, p1017, p1018, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn5 : ¬ c4 (node p1000 p1000) v0 := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn2 hn3 hn4 hn5]
    show v0 = (op (op (node (node p1000 p1000) v0) v0) (op (op v0 v2) v3))
    have hn6 : ¬ c1 (node (node p1000 p1000) v0) v0 := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn7 : ¬ c2 (node (node p1000 p1000) v0) v0 := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn8 : ¬ c3 (node (node p1000 p1000) v0) v0 := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c4 (node (node p1000 p1000) v0) v0 := by
      intro h
      obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (node (node (node p1000 p1000) v0) v0) (op (op v0 v2) v3))
    by_cases hm10 : c1 v0 v2
    · obtain ⟨p1038, p1039, p1040, p1041, ea10, eb10⟩ := c1_elim hm10
      have e10_0 : (node (node (node p1038 p1038) p1039) p1039) = v0 := by grind
      subst e10_0
      have e10_1 : (node (node p1039 p1040) p1041) = v2 := by grind
      subst e10_1
      rw [op_c1 hm10]
      show (node (node (node p1038 p1038) p1039) p1039) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) p1039) p1039)) (node (node (node p1038 p1038) p1039) p1039)) (op p1039 v3))
      by_cases hm11 : c1 p1039 v3
      · obtain ⟨p1046, p1047, p1048, p1049, ea11, eb11⟩ := c1_elim hm11
        have e11_0 : (node (node p1047 p1048) p1049) = v3 := by grind
        subst e11_0
        have e11_1 : (node (node (node p1046 p1046) p1047) p1047) = p1039 := by grind
        subst e11_1
        rw [op_c1 hm11]
        show (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047)) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) p1047)
        have hn12 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) p1047 := by
          intro h
          obtain ⟨p1054, p1055, p1056, p1057, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn13 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) p1047 := by
          intro h
          obtain ⟨p1058, p1059, p1060, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn14 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) p1047 := by
          intro h
          obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy15 : c4 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))) p1047 := c4_intro p1000 p1038 p1046 p1047
        rw [op_c4 hn12 hn13 hn14 hy15]
        show (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047)) = (node (node (node p1038 p1038) (node (node (node p1046 p1046) p1047) p1047)) (node (node (node p1046 p1046) p1047) p1047))
        rfl
      · by_cases hm16 : c2 p1039 v3
        · obtain ⟨p1069, p1070, p1071, ea16, eb16⟩ := c2_elim hm16
          have e16_0 : (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)) = p1039 := by grind
          subst e16_0
          have e16_1 : v3 = p1071 := by grind
          subst e16_1
          rw [op_c2 hm11 hm16]
          show (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node p1070 p1070) v3))
          have hn17 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node p1070 p1070) v3) := by
            intro h
            obtain ⟨p1079, p1080, p1081, p1082, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn18 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node p1070 p1070) v3) := by
            intro h
            obtain ⟨p1083, p1084, p1085, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn19 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node p1070 p1070) v3) := by
            intro h
            obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy20 : c4 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))) (node (node p1070 p1070) v3) := c4_intro p1000 p1038 p1069 (node (node p1070 p1070) v3)
          rw [op_c4 hn17 hn18 hn19 hy20]
          show (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) = (node (node (node p1038 p1038) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3))) (node (node (node p1069 p1069) (node (node p1070 p1070) v3)) (node (node p1070 p1070) v3)))
          rfl
        · by_cases hm21 : c3 p1039 v3
          · obtain ⟨p1094, p1095, p1096, p1097, ea21, eb21⟩ := c3_elim hm21
            have e21_0 : (node p1096 p1097) = v3 := by grind
            subst e21_0
            have e21_1 : (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)) = p1039 := by grind
            subst e21_1
            rw [op_c3 hm11 hm16 hm21]
            show (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1095 p1095) p1096) p1096))
            have hn22 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1095 p1095) p1096) p1096) := by
              intro h
              obtain ⟨p1109, p1110, p1111, p1112, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn23 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1095 p1095) p1096) p1096) := by
              intro h
              obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn24 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1095 p1095) p1096) p1096) := by
              intro h
              obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy25 : c4 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))) (node (node (node p1095 p1095) p1096) p1096) := c4_intro p1000 p1038 p1094 (node (node (node p1095 p1095) p1096) p1096)
            rw [op_c4 hn22 hn23 hn24 hy25]
            show (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) = (node (node (node p1038 p1038) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096))) (node (node (node p1094 p1094) (node (node (node p1095 p1095) p1096) p1096)) (node (node (node p1095 p1095) p1096) p1096)))
            rfl
          · by_cases hm26 : c4 p1039 v3
            · obtain ⟨p1124, p1125, p1126, p1127, ea26, eb26⟩ := c4_elim hm26
              have e26_0 : (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) = p1039 := by grind
              subst e26_0
              have e26_1 : v3 = p1127 := by grind
              subst e26_1
              rw [op_c4 hm11 hm16 hm21 hm26]
              show (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))
              have hn27 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)) := by
                intro h
                obtain ⟨p1143, p1144, p1145, p1146, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn28 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)) := by
                intro h
                obtain ⟨p1147, p1148, p1149, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn29 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)) := by
                intro h
                obtain ⟨p1150, p1151, p1152, p1153, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy30 : c4 (node (node (node p1000 p1000) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)) := c4_intro p1000 p1038 p1124 (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))
              rw [op_c4 hn27 hn28 hn29 hy30]
              show (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) = (node (node (node p1038 p1038) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3)))) (node (node (node p1124 p1124) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))) (node (node (node p1125 p1125) (node (node (node p1126 p1126) v3) v3)) (node (node (node p1126 p1126) v3) v3))))
              rfl
            · rw [op_free hm11 hm16 hm21 hm26]
              show (node (node (node p1038 p1038) p1039) p1039) = (op (node (node (node p1000 p1000) (node (node (node p1038 p1038) p1039) p1039)) (node (node (node p1038 p1038) p1039) p1039)) (node p1039 v3))
              have hn31 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1038 p1038) p1039) p1039)) (node (node (node p1038 p1038) p1039) p1039)) (node p1039 v3) := by
                intro h
                obtain ⟨p1158, p1159, p1160, p1161, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn32 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1038 p1038) p1039) p1039)) (node (node (node p1038 p1038) p1039) p1039)) (node p1039 v3) := by
                intro h
                obtain ⟨p1162, p1163, p1164, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy33 : c3 (node (node (node p1000 p1000) (node (node (node p1038 p1038) p1039) p1039)) (node (node (node p1038 p1038) p1039) p1039)) (node p1039 v3) := c3_intro p1000 p1038 p1039 v3
              rw [op_c3 hn31 hn32 hy33]
              show (node (node (node p1038 p1038) p1039) p1039) = (node (node (node p1038 p1038) p1039) p1039)
              rfl
    · by_cases hm34 : c2 v0 v2
      · obtain ⟨p1169, p1170, p1171, ea34, eb34⟩ := c2_elim hm34
        have e34_0 : (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2)) = v0 := by grind
        subst e34_0
        have e34_1 : v2 = p1171 := by grind
        subst e34_1
        rw [op_c2 hm10 hm34]
        show (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2)) = (op (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (op (node (node p1170 p1170) v2) v3))
        by_cases hm35 : c1 (node (node p1170 p1170) v2) v3
        · obtain ⟨p1179, p1180, p1181, p1182, ea35, eb35⟩ := c1_elim hm35
          have e35_0 : (node p1179 p1179) = v2 := by grind
          subst e35_0
          have e35_1 : (node (node (node p1179 p1179) p1181) p1182) = v3 := by grind
          subst e35_1
          have e35_2 : (node p1179 p1179) = p1170 := by grind
          subst e35_2
          have e35_3 : (node p1179 p1179) = p1180 := by grind
          subst e35_3
          rw [op_c1 hm35]
          show (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) = (op (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node p1179 p1179))
          have hn36 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node p1179 p1179) := by
            intro h
            obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn37 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node p1179 p1179) := by
            intro h
            obtain ⟨p1195, p1196, p1197, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn38 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node p1179 p1179) := by
            intro h
            obtain ⟨p1198, p1199, p1200, p1201, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy39 : c4 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))) (node p1179 p1179) := c4_intro p1000 p1169 p1179 (node p1179 p1179)
          rw [op_c4 hn36 hn37 hn38 hy39]
          show (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) = (node (node (node p1169 p1169) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179))) (node (node (node p1179 p1179) (node p1179 p1179)) (node p1179 p1179)))
          rfl
        · by_cases hm40 : c2 (node (node p1170 p1170) v2) v3
          · obtain ⟨p1206, p1207, p1208, ea40, eb40⟩ := c2_elim hm40
            have e40_0 : (node (node p1207 p1207) (node p1207 p1207)) = v2 := by grind
            subst e40_0
            have e40_1 : (node p1207 p1207) = v3 := by grind
            subst e40_1
            have e40_2 : (node (node p1207 p1207) (node p1207 p1207)) = p1170 := by grind
            subst e40_2
            have e40_3 : (node p1207 p1207) = p1206 := by grind
            subst e40_3
            have e40_4 : (node p1207 p1207) = p1208 := by grind
            subst e40_4
            rw [op_c2 hm35 hm40]
            show (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) = (op (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node p1207 p1207) (node p1207 p1207)))
            have hn41 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node p1207 p1207) (node p1207 p1207)) := by
              intro h
              obtain ⟨p1220, p1221, p1222, p1223, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn42 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node p1207 p1207) (node p1207 p1207)) := by
              intro h
              obtain ⟨p1224, p1225, p1226, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn43 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node p1207 p1207) (node p1207 p1207)) := by
              intro h
              obtain ⟨p1227, p1228, p1229, p1230, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy44 : c4 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))) (node (node p1207 p1207) (node p1207 p1207)) := c4_intro p1000 p1169 (node p1207 p1207) (node (node p1207 p1207) (node p1207 p1207))
            rw [op_c4 hn41 hn42 hn43 hy44]
            show (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) = (node (node (node p1169 p1169) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207)))) (node (node (node (node p1207 p1207) (node p1207 p1207)) (node (node p1207 p1207) (node p1207 p1207))) (node (node p1207 p1207) (node p1207 p1207))))
            rfl
          · have hn45 : ¬ c3 (node (node p1170 p1170) v2) v3 := by
              intro h
              obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn46 : ¬ c4 (node (node p1170 p1170) v2) v3 := by
              intro h
              obtain ⟨p1239, p1240, p1241, p1242, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hm35 hm40 hn45 hn46]
            show (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2)) = (op (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1170 p1170) v2) v3))
            have hn47 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1170 p1170) v2) v3) := by
              intro h
              obtain ⟨p1243, p1244, p1245, p1246, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn48 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1170 p1170) v2) v3) := by
              intro h
              obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy49 : c3 (node (node (node p1000 p1000) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))) (node (node (node p1170 p1170) v2) v3) := c3_intro p1000 p1169 (node (node p1170 p1170) v2) v3
            rw [op_c3 hn47 hn48 hy49]
            show (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2)) = (node (node (node p1169 p1169) (node (node p1170 p1170) v2)) (node (node p1170 p1170) v2))
            rfl
      · by_cases hm50 : c3 v0 v2
        · obtain ⟨p1254, p1255, p1256, p1257, ea50, eb50⟩ := c3_elim hm50
          have e50_0 : (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = v0 := by grind
          subst e50_0
          have e50_1 : (node p1256 p1257) = v2 := by grind
          subst e50_1
          rw [op_c3 hm10 hm34 hm50]
          show (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (op (node (node (node p1255 p1255) p1256) p1256) v3))
          by_cases hm51 : c1 (node (node (node p1255 p1255) p1256) p1256) v3
          · obtain ⟨p1269, p1270, p1271, p1272, ea51, eb51⟩ := c1_elim hm51
            have e51_0 : (node (node p1256 p1271) p1272) = v3 := by grind
            subst e51_0
            have e51_1 : p1255 = p1269 := by grind
            subst e51_1
            have e51_2 : p1256 = p1270 := by grind
            subst e51_2
            rw [op_c1 hm51]
            show (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) p1256)
            have hn52 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) p1256 := by
              intro h
              obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn53 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) p1256 := by
              intro h
              obtain ⟨p1288, p1289, p1290, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn54 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) p1256 := by
              intro h
              obtain ⟨p1291, p1292, p1293, p1294, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy55 : c4 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) p1256 := c4_intro p1000 p1254 p1255 p1256
            rw [op_c4 hn52 hn53 hn54 hy55]
            show (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))
            rfl
          · by_cases hm56 : c2 (node (node (node p1255 p1255) p1256) p1256) v3
            · obtain ⟨p1299, p1300, p1301, ea56, eb56⟩ := c2_elim hm56
              have e56_0 : (node (node p1300 p1300) v3) = p1256 := by grind
              subst e56_0
              have e56_1 : p1255 = p1299 := by grind
              subst e56_1
              have e56_2 : v3 = p1301 := by grind
              subst e56_2
              rw [op_c2 hm51 hm56]
              show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node p1300 p1300) v3))
              have hn57 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node p1300 p1300) v3) := by
                intro h
                obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn58 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node p1300 p1300) v3) := by
                intro h
                obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn59 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node p1300 p1300) v3) := by
                intro h
                obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy60 : c4 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))) (node (node p1300 p1300) v3) := c4_intro p1000 p1254 p1255 (node (node p1300 p1300) v3)
              rw [op_c4 hn57 hn58 hn59 hy60]
              show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) = (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3))) (node (node (node p1255 p1255) (node (node p1300 p1300) v3)) (node (node p1300 p1300) v3)))
              rfl
            · by_cases hm61 : c3 (node (node (node p1255 p1255) p1256) p1256) v3
              · obtain ⟨p1331, p1332, p1333, p1334, ea61, eb61⟩ := c3_elim hm61
                have e61_0 : (node p1333 p1334) = v3 := by grind
                subst e61_0
                have e61_1 : (node (node (node p1332 p1332) p1333) p1333) = p1256 := by grind
                subst e61_1
                have e61_2 : p1255 = p1331 := by grind
                subst e61_2
                rw [op_c3 hm51 hm56 hm61]
                show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1332 p1332) p1333) p1333))
                have hn62 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1332 p1332) p1333) p1333) := by
                  intro h
                  obtain ⟨p1353, p1354, p1355, p1356, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn63 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1332 p1332) p1333) p1333) := by
                  intro h
                  obtain ⟨p1357, p1358, p1359, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn64 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1332 p1332) p1333) p1333) := by
                  intro h
                  obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy65 : c4 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))) (node (node (node p1332 p1332) p1333) p1333) := c4_intro p1000 p1254 p1255 (node (node (node p1332 p1332) p1333) p1333)
                rw [op_c4 hn62 hn63 hn64 hy65]
                show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) = (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333))) (node (node (node p1255 p1255) (node (node (node p1332 p1332) p1333) p1333)) (node (node (node p1332 p1332) p1333) p1333)))
                rfl
              · by_cases hm66 : c4 (node (node (node p1255 p1255) p1256) p1256) v3
                · obtain ⟨p1368, p1369, p1370, p1371, ea66, eb66⟩ := c4_elim hm66
                  have e66_0 : (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)) = p1256 := by grind
                  subst e66_0
                  have e66_1 : p1255 = p1368 := by grind
                  subst e66_1
                  have e66_2 : v3 = p1371 := by grind
                  subst e66_2
                  rw [op_c4 hm51 hm56 hm61 hm66]
                  show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))
                  have hn67 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)) := by
                    intro h
                    obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn68 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)) := by
                    intro h
                    obtain ⟨p1398, p1399, p1400, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn69 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)) := by
                    intro h
                    obtain ⟨p1401, p1402, p1403, p1404, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy70 : c4 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)) := c4_intro p1000 p1254 p1255 (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))
                  rw [op_c4 hn67 hn68 hn69 hy70]
                  show (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) = (node (node (node p1254 p1254) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3)))) (node (node (node p1255 p1255) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))) (node (node (node p1369 p1369) (node (node (node p1370 p1370) v3) v3)) (node (node (node p1370 p1370) v3) v3))))
                  rfl
                · rw [op_free hm51 hm56 hm61 hm66]
                  show (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = (op (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node (node p1255 p1255) p1256) p1256) v3))
                  have hn71 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node (node p1255 p1255) p1256) p1256) v3) := by
                    intro h
                    obtain ⟨p1409, p1410, p1411, p1412, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn72 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node (node p1255 p1255) p1256) p1256) v3) := by
                    intro h
                    obtain ⟨p1413, p1414, p1415, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy73 : c3 (node (node (node p1000 p1000) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))) (node (node (node (node p1255 p1255) p1256) p1256) v3) := c3_intro p1000 p1254 (node (node (node p1255 p1255) p1256) p1256) v3
                  rw [op_c3 hn71 hn72 hy73]
                  show (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256)) = (node (node (node p1254 p1254) (node (node (node p1255 p1255) p1256) p1256)) (node (node (node p1255 p1255) p1256) p1256))
                  rfl
        · by_cases hm74 : c4 v0 v2
          · obtain ⟨p1420, p1421, p1422, p1423, ea74, eb74⟩ := c4_elim hm74
            have e74_0 : (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = v0 := by grind
            subst e74_0
            have e74_1 : v2 = p1423 := by grind
            subst e74_1
            rw [op_c4 hm10 hm34 hm50 hm74]
            show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (op (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3))
            by_cases hm75 : c1 (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3
            · obtain ⟨p1439, p1440, p1441, p1442, ea75, eb75⟩ := c1_elim hm75
              have e75_0 : (node (node (node (node (node p1422 p1422) v2) v2) p1441) p1442) = v3 := by grind
              subst e75_0
              have e75_1 : p1421 = p1439 := by grind
              subst e75_1
              have e75_2 : (node (node (node p1422 p1422) v2) v2) = p1440 := by grind
              subst e75_2
              rw [op_c1 hm75]
              show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2))
              have hn76 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                intro h
                obtain ⟨p1458, p1459, p1460, p1461, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn77 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                intro h
                obtain ⟨p1462, p1463, p1464, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn78 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                intro h
                obtain ⟨p1465, p1466, p1467, p1468, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy79 : c4 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := c4_intro p1000 p1420 p1421 (node (node (node p1422 p1422) v2) v2)
              rw [op_c4 hn76 hn77 hn78 hy79]
              show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))
              rfl
            · by_cases hm80 : c2 (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3
              · obtain ⟨p1473, p1474, p1475, ea80, eb80⟩ := c2_elim hm80
                have e80_0 : (node p1422 p1422) = v2 := by grind
                subst e80_0
                have e80_1 : (node p1422 p1422) = v3 := by grind
                subst e80_1
                have e80_2 : p1421 = p1473 := by grind
                subst e80_2
                have e80_3 : (node p1422 p1422) = p1474 := by grind
                subst e80_3
                have e80_4 : (node p1422 p1422) = p1475 := by grind
                subst e80_4
                rw [op_c2 hm75 hm80]
                show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))
                have hn81 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)) := by
                  intro h
                  obtain ⟨p1494, p1495, p1496, p1497, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn82 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)) := by
                  intro h
                  obtain ⟨p1498, p1499, p1500, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn83 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)) := by
                  intro h
                  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy84 : c4 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)) := c4_intro p1000 p1420 p1421 (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))
                rw [op_c4 hn81 hn82 hn83 hy84]
                show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) = (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))) (node (node (node p1422 p1422) (node p1422 p1422)) (node p1422 p1422))))
                rfl
              · by_cases hm85 : c3 (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3
                · obtain ⟨p1509, p1510, p1511, p1512, ea85, eb85⟩ := c3_elim hm85
                  have e85_0 : (node v2 p1512) = v3 := by grind
                  subst e85_0
                  have e85_1 : p1421 = p1509 := by grind
                  subst e85_1
                  have e85_2 : p1422 = p1510 := by grind
                  subst e85_2
                  have e85_3 : v2 = p1511 := by grind
                  subst e85_3
                  rw [op_c3 hm75 hm80 hm85]
                  show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2))
                  have hn86 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                    intro h
                    obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn87 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                    intro h
                    obtain ⟨p1539, p1540, p1541, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn88 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := by
                    intro h
                    obtain ⟨p1542, p1543, p1544, p1545, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy89 : c4 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1422 p1422) v2) v2) := c4_intro p1000 p1420 p1421 (node (node (node p1422 p1422) v2) v2)
                  rw [op_c4 hn86 hn87 hn88 hy89]
                  show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))
                  rfl
                · by_cases hm90 : c4 (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3
                  · obtain ⟨p1550, p1551, p1552, p1553, ea90, eb90⟩ := c4_elim hm90
                    have e90_0 : (node (node (node p1552 p1552) v3) v3) = v2 := by grind
                    subst e90_0
                    have e90_1 : p1421 = p1550 := by grind
                    subst e90_1
                    have e90_2 : p1422 = p1551 := by grind
                    subst e90_2
                    have e90_3 : v3 = p1553 := by grind
                    subst e90_3
                    rw [op_c4 hm75 hm80 hm85 hm90]
                    show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))
                    have hn91 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)) := by
                      intro h
                      obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn92 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)) := by
                      intro h
                      obtain ⟨p1584, p1585, p1586, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn93 : ¬ c3 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)) := by
                      intro h
                      obtain ⟨p1587, p1588, p1589, p1590, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy94 : c4 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)) := c4_intro p1000 p1420 p1421 (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))
                    rw [op_c4 hn91 hn92 hn93 hy94]
                    show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) = (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3)))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))) (node (node (node p1422 p1422) (node (node (node p1552 p1552) v3) v3)) (node (node (node p1552 p1552) v3) v3))))
                    rfl
                  · rw [op_free hm75 hm80 hm85 hm90]
                    show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (op (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3))
                    have hn95 : ¬ c1 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3) := by
                      intro h
                      obtain ⟨p1595, p1596, p1597, p1598, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn96 : ¬ c2 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3) := by
                      intro h
                      obtain ⟨p1599, p1600, p1601, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy97 : c3 (node (node (node p1000 p1000) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))) (node (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3) := c3_intro p1000 p1420 (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)) v3
                    rw [op_c3 hn95 hn96 hy97]
                    show (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) = (node (node (node p1420 p1420) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2))) (node (node (node p1421 p1421) (node (node (node p1422 p1422) v2) v2)) (node (node (node p1422 p1422) v2) v2)))
                    rfl
          · rw [op_free hm10 hm34 hm50 hm74]
            show v0 = (op (node (node (node p1000 p1000) v0) v0) (op (node v0 v2) v3))
            by_cases hm98 : c1 (node v0 v2) v3
            · obtain ⟨p1606, p1607, p1608, p1609, ea98, eb98⟩ := c1_elim hm98
              have e98_0 : (node (node p1606 p1606) v2) = v0 := by grind
              subst e98_0
              have e98_1 : (node (node v2 p1608) p1609) = v3 := by grind
              subst e98_1
              have e98_2 : v2 = p1607 := by grind
              subst e98_2
              rw [op_c1 hm98]
              show (node (node p1606 p1606) v2) = (op (node (node (node p1000 p1000) (node (node p1606 p1606) v2)) (node (node p1606 p1606) v2)) v2)
              have hn99 : ¬ c1 (node (node (node p1000 p1000) (node (node p1606 p1606) v2)) (node (node p1606 p1606) v2)) v2 := by
                intro h
                obtain ⟨p1629, p1630, p1631, p1632, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy100 : c2 (node (node (node p1000 p1000) (node (node p1606 p1606) v2)) (node (node p1606 p1606) v2)) v2 := c2_intro p1000 p1606 v2
              rw [op_c2 hn99 hy100]
              show (node (node p1606 p1606) v2) = (node (node p1606 p1606) v2)
              rfl
            · by_cases hm101 : c2 (node v0 v2) v3
              · obtain ⟨p1636, p1637, p1638, ea101, eb101⟩ := c2_elim hm101
                have e101_0 : (node (node p1636 p1636) (node (node p1637 p1637) v3)) = v0 := by grind
                subst e101_0
                have e101_1 : (node (node p1637 p1637) v3) = v2 := by grind
                subst e101_1
                have e101_2 : v3 = p1638 := by grind
                subst e101_2
                rw [op_c2 hm98 hm101]
                show (node (node p1636 p1636) (node (node p1637 p1637) v3)) = (op (node (node (node p1000 p1000) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1637 p1637) v3))
                have hn102 : ¬ c1 (node (node (node p1000 p1000) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1637 p1637) v3) := by
                  intro h
                  obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy103 : c2 (node (node (node p1000 p1000) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1636 p1636) (node (node p1637 p1637) v3))) (node (node p1637 p1637) v3) := c2_intro p1000 p1636 (node (node p1637 p1637) v3)
                rw [op_c2 hn102 hy103]
                show (node (node p1636 p1636) (node (node p1637 p1637) v3)) = (node (node p1636 p1636) (node (node p1637 p1637) v3))
                rfl
              · by_cases hm104 : c3 (node v0 v2) v3
                · obtain ⟨p1668, p1669, p1670, p1671, ea104, eb104⟩ := c3_elim hm104
                  have e104_0 : (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670)) = v0 := by grind
                  subst e104_0
                  have e104_1 : (node (node (node p1669 p1669) p1670) p1670) = v2 := by grind
                  subst e104_1
                  have e104_2 : (node p1670 p1671) = v3 := by grind
                  subst e104_2
                  rw [op_c3 hm98 hm101 hm104]
                  show (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670)) = (op (node (node (node p1000 p1000) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node (node p1669 p1669) p1670) p1670))
                  have hn105 : ¬ c1 (node (node (node p1000 p1000) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node (node p1669 p1669) p1670) p1670) := by
                    intro h
                    obtain ⟨p1698, p1699, p1700, p1701, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy106 : c2 (node (node (node p1000 p1000) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))) (node (node (node p1669 p1669) p1670) p1670) := c2_intro p1000 p1668 (node (node (node p1669 p1669) p1670) p1670)
                  rw [op_c2 hn105 hy106]
                  show (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670)) = (node (node p1668 p1668) (node (node (node p1669 p1669) p1670) p1670))
                  rfl
                · by_cases hm107 : c4 (node v0 v2) v3
                  · obtain ⟨p1705, p1706, p1707, p1708, ea107, eb107⟩ := c4_elim hm107
                    have e107_0 : (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3))) = v0 := by grind
                    subst e107_0
                    have e107_1 : (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)) = v2 := by grind
                    subst e107_1
                    have e107_2 : v3 = p1708 := by grind
                    subst e107_2
                    rw [op_c4 hm98 hm101 hm104 hm107]
                    show (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3))) = (op (node (node (node p1000 p1000) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))
                    have hn108 : ¬ c1 (node (node (node p1000 p1000) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)) := by
                      intro h
                      obtain ⟨p1739, p1740, p1741, p1742, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy109 : c2 (node (node (node p1000 p1000) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)) := c2_intro p1000 p1705 (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3))
                    rw [op_c2 hn108 hy109]
                    show (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3))) = (node (node p1705 p1705) (node (node (node p1706 p1706) (node (node (node p1707 p1707) v3) v3)) (node (node (node p1707 p1707) v3) v3)))
                    rfl
                  · rw [op_free hm98 hm101 hm104 hm107]
                    show v0 = (op (node (node (node p1000 p1000) v0) v0) (node (node v0 v2) v3))
                    have hy110 : c1 (node (node (node p1000 p1000) v0) v0) (node (node v0 v2) v3) := c1_intro p1000 v0 v2 v3
                    rw [op_c1 hy110]
                    show v0 = v0
                    rfl
  · have hn111 : ¬ c2 v1 v1 := by
      intro h
      obtain ⟨p1750, p1751, p1752, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn112 : ¬ c3 v1 v1 := by
      intro h
      obtain ⟨p1753, p1754, p1755, p1756, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn113 : ¬ c4 v1 v1 := by
      intro h
      obtain ⟨p1757, p1758, p1759, p1760, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hm1 hn111 hn112 hn113]
    show v0 = (op (op (op (node v1 v1) v0) v0) (op (op v0 v2) v3))
    have hn114 : ¬ c1 (node v1 v1) v0 := by
      intro h
      obtain ⟨p1761, p1762, p1763, p1764, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn115 : ¬ c2 (node v1 v1) v0 := by
      intro h
      obtain ⟨p1765, p1766, p1767, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn116 : ¬ c3 (node v1 v1) v0 := by
      intro h
      obtain ⟨p1768, p1769, p1770, p1771, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn117 : ¬ c4 (node v1 v1) v0 := by
      intro h
      obtain ⟨p1772, p1773, p1774, p1775, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn114 hn115 hn116 hn117]
    show v0 = (op (op (node (node v1 v1) v0) v0) (op (op v0 v2) v3))
    have hn118 : ¬ c1 (node (node v1 v1) v0) v0 := by
      intro h
      obtain ⟨p1776, p1777, p1778, p1779, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn119 : ¬ c2 (node (node v1 v1) v0) v0 := by
      intro h
      obtain ⟨p1780, p1781, p1782, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn120 : ¬ c3 (node (node v1 v1) v0) v0 := by
      intro h
      obtain ⟨p1783, p1784, p1785, p1786, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn121 : ¬ c4 (node (node v1 v1) v0) v0 := by
      intro h
      obtain ⟨p1787, p1788, p1789, p1790, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn118 hn119 hn120 hn121]
    show v0 = (op (node (node (node v1 v1) v0) v0) (op (op v0 v2) v3))
    by_cases hm122 : c1 v0 v2
    · obtain ⟨p1791, p1792, p1793, p1794, ea122, eb122⟩ := c1_elim hm122
      have e122_0 : (node (node (node p1791 p1791) p1792) p1792) = v0 := by grind
      subst e122_0
      have e122_1 : (node (node p1792 p1793) p1794) = v2 := by grind
      subst e122_1
      rw [op_c1 hm122]
      show (node (node (node p1791 p1791) p1792) p1792) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) p1792) p1792)) (node (node (node p1791 p1791) p1792) p1792)) (op p1792 v3))
      by_cases hm123 : c1 p1792 v3
      · obtain ⟨p1803, p1804, p1805, p1806, ea123, eb123⟩ := c1_elim hm123
        have e123_0 : (node (node p1804 p1805) p1806) = v3 := by grind
        subst e123_0
        have e123_1 : (node (node (node p1803 p1803) p1804) p1804) = p1792 := by grind
        subst e123_1
        rw [op_c1 hm123]
        show (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804)) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) p1804)
        have hn124 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) p1804 := by
          intro h
          obtain ⟨p1815, p1816, p1817, p1818, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn125 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) p1804 := by
          intro h
          obtain ⟨p1819, p1820, p1821, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn126 : ¬ c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) p1804 := by
          intro h
          obtain ⟨p1822, p1823, p1824, p1825, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy127 : c4 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))) p1804 := c4_intro v1 p1791 p1803 p1804
        rw [op_c4 hn124 hn125 hn126 hy127]
        show (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804)) = (node (node (node p1791 p1791) (node (node (node p1803 p1803) p1804) p1804)) (node (node (node p1803 p1803) p1804) p1804))
        rfl
      · by_cases hm128 : c2 p1792 v3
        · obtain ⟨p1830, p1831, p1832, ea128, eb128⟩ := c2_elim hm128
          have e128_0 : (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)) = p1792 := by grind
          subst e128_0
          have e128_1 : v3 = p1832 := by grind
          subst e128_1
          rw [op_c2 hm123 hm128]
          show (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node p1831 p1831) v3))
          have hn129 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node p1831 p1831) v3) := by
            intro h
            obtain ⟨p1844, p1845, p1846, p1847, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn130 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node p1831 p1831) v3) := by
            intro h
            obtain ⟨p1848, p1849, p1850, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn131 : ¬ c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node p1831 p1831) v3) := by
            intro h
            obtain ⟨p1851, p1852, p1853, p1854, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy132 : c4 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))) (node (node p1831 p1831) v3) := c4_intro v1 p1791 p1830 (node (node p1831 p1831) v3)
          rw [op_c4 hn129 hn130 hn131 hy132]
          show (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) = (node (node (node p1791 p1791) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3))) (node (node (node p1830 p1830) (node (node p1831 p1831) v3)) (node (node p1831 p1831) v3)))
          rfl
        · by_cases hm133 : c3 p1792 v3
          · obtain ⟨p1859, p1860, p1861, p1862, ea133, eb133⟩ := c3_elim hm133
            have e133_0 : (node p1861 p1862) = v3 := by grind
            subst e133_0
            have e133_1 : (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)) = p1792 := by grind
            subst e133_1
            rw [op_c3 hm123 hm128 hm133]
            show (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1860 p1860) p1861) p1861))
            have hn134 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1860 p1860) p1861) p1861) := by
              intro h
              obtain ⟨p1878, p1879, p1880, p1881, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn135 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1860 p1860) p1861) p1861) := by
              intro h
              obtain ⟨p1882, p1883, p1884, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn136 : ¬ c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1860 p1860) p1861) p1861) := by
              intro h
              obtain ⟨p1885, p1886, p1887, p1888, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy137 : c4 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))) (node (node (node p1860 p1860) p1861) p1861) := c4_intro v1 p1791 p1859 (node (node (node p1860 p1860) p1861) p1861)
            rw [op_c4 hn134 hn135 hn136 hy137]
            show (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) = (node (node (node p1791 p1791) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861))) (node (node (node p1859 p1859) (node (node (node p1860 p1860) p1861) p1861)) (node (node (node p1860 p1860) p1861) p1861)))
            rfl
          · by_cases hm138 : c4 p1792 v3
            · obtain ⟨p1893, p1894, p1895, p1896, ea138, eb138⟩ := c4_elim hm138
              have e138_0 : (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) = p1792 := by grind
              subst e138_0
              have e138_1 : v3 = p1896 := by grind
              subst e138_1
              rw [op_c4 hm123 hm128 hm133 hm138]
              show (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))
              have hn139 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)) := by
                intro h
                obtain ⟨p1916, p1917, p1918, p1919, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn140 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)) := by
                intro h
                obtain ⟨p1920, p1921, p1922, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn141 : ¬ c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)) := by
                intro h
                obtain ⟨p1923, p1924, p1925, p1926, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy142 : c4 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)) := c4_intro v1 p1791 p1893 (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))
              rw [op_c4 hn139 hn140 hn141 hy142]
              show (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) = (node (node (node p1791 p1791) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3)))) (node (node (node p1893 p1893) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))) (node (node (node p1894 p1894) (node (node (node p1895 p1895) v3) v3)) (node (node (node p1895 p1895) v3) v3))))
              rfl
            · rw [op_free hm123 hm128 hm133 hm138]
              show (node (node (node p1791 p1791) p1792) p1792) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) p1792) p1792)) (node (node (node p1791 p1791) p1792) p1792)) (node p1792 v3))
              have hn143 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) p1792) p1792)) (node (node (node p1791 p1791) p1792) p1792)) (node p1792 v3) := by
                intro h
                obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn144 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) p1792) p1792)) (node (node (node p1791 p1791) p1792) p1792)) (node p1792 v3) := by
                intro h
                obtain ⟨p1935, p1936, p1937, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy145 : c3 (node (node (node v1 v1) (node (node (node p1791 p1791) p1792) p1792)) (node (node (node p1791 p1791) p1792) p1792)) (node p1792 v3) := c3_intro v1 p1791 p1792 v3
              rw [op_c3 hn143 hn144 hy145]
              show (node (node (node p1791 p1791) p1792) p1792) = (node (node (node p1791 p1791) p1792) p1792)
              rfl
    · by_cases hm146 : c2 v0 v2
      · obtain ⟨p1942, p1943, p1944, ea146, eb146⟩ := c2_elim hm146
        have e146_0 : (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2)) = v0 := by grind
        subst e146_0
        have e146_1 : v2 = p1944 := by grind
        subst e146_1
        rw [op_c2 hm122 hm146]
        show (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2)) = (op (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (op (node (node p1943 p1943) v2) v3))
        by_cases hm147 : c1 (node (node p1943 p1943) v2) v3
        · obtain ⟨p1956, p1957, p1958, p1959, ea147, eb147⟩ := c1_elim hm147
          have e147_0 : (node p1956 p1956) = v2 := by grind
          subst e147_0
          have e147_1 : (node (node (node p1956 p1956) p1958) p1959) = v3 := by grind
          subst e147_1
          have e147_2 : (node p1956 p1956) = p1943 := by grind
          subst e147_2
          have e147_3 : (node p1956 p1956) = p1957 := by grind
          subst e147_3
          rw [op_c1 hm147]
          show (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) = (op (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node p1956 p1956))
          have hn148 : ¬ c1 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node p1956 p1956) := by
            intro h
            obtain ⟨p1972, p1973, p1974, p1975, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn149 : ¬ c2 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node p1956 p1956) := by
            intro h
            obtain ⟨p1976, p1977, p1978, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn150 : ¬ c3 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node p1956 p1956) := by
            intro h
            obtain ⟨p1979, p1980, p1981, p1982, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy151 : c4 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))) (node p1956 p1956) := c4_intro v1 p1942 p1956 (node p1956 p1956)
          rw [op_c4 hn148 hn149 hn150 hy151]
          show (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) = (node (node (node p1942 p1942) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956))) (node (node (node p1956 p1956) (node p1956 p1956)) (node p1956 p1956)))
          rfl
        · by_cases hm152 : c2 (node (node p1943 p1943) v2) v3
          · obtain ⟨p1987, p1988, p1989, ea152, eb152⟩ := c2_elim hm152
            have e152_0 : (node (node p1988 p1988) (node p1988 p1988)) = v2 := by grind
            subst e152_0
            have e152_1 : (node p1988 p1988) = v3 := by grind
            subst e152_1
            have e152_2 : (node (node p1988 p1988) (node p1988 p1988)) = p1943 := by grind
            subst e152_2
            have e152_3 : (node p1988 p1988) = p1987 := by grind
            subst e152_3
            have e152_4 : (node p1988 p1988) = p1989 := by grind
            subst e152_4
            rw [op_c2 hm147 hm152]
            show (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) = (op (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node p1988 p1988) (node p1988 p1988)))
            have hn153 : ¬ c1 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node p1988 p1988) (node p1988 p1988)) := by
              intro h
              obtain ⟨p2005, p2006, p2007, p2008, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn154 : ¬ c2 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node p1988 p1988) (node p1988 p1988)) := by
              intro h
              obtain ⟨p2009, p2010, p2011, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn155 : ¬ c3 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node p1988 p1988) (node p1988 p1988)) := by
              intro h
              obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy156 : c4 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))) (node (node p1988 p1988) (node p1988 p1988)) := c4_intro v1 p1942 (node p1988 p1988) (node (node p1988 p1988) (node p1988 p1988))
            rw [op_c4 hn153 hn154 hn155 hy156]
            show (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) = (node (node (node p1942 p1942) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988)))) (node (node (node (node p1988 p1988) (node p1988 p1988)) (node (node p1988 p1988) (node p1988 p1988))) (node (node p1988 p1988) (node p1988 p1988))))
            rfl
          · have hn157 : ¬ c3 (node (node p1943 p1943) v2) v3 := by
              intro h
              obtain ⟨p2020, p2021, p2022, p2023, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn158 : ¬ c4 (node (node p1943 p1943) v2) v3 := by
              intro h
              obtain ⟨p2024, p2025, p2026, p2027, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hm147 hm152 hn157 hn158]
            show (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2)) = (op (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1943 p1943) v2) v3))
            have hn159 : ¬ c1 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1943 p1943) v2) v3) := by
              intro h
              obtain ⟨p2028, p2029, p2030, p2031, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn160 : ¬ c2 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1943 p1943) v2) v3) := by
              intro h
              obtain ⟨p2032, p2033, p2034, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy161 : c3 (node (node (node v1 v1) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))) (node (node (node p1943 p1943) v2) v3) := c3_intro v1 p1942 (node (node p1943 p1943) v2) v3
            rw [op_c3 hn159 hn160 hy161]
            show (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2)) = (node (node (node p1942 p1942) (node (node p1943 p1943) v2)) (node (node p1943 p1943) v2))
            rfl
      · by_cases hm162 : c3 v0 v2
        · obtain ⟨p2039, p2040, p2041, p2042, ea162, eb162⟩ := c3_elim hm162
          have e162_0 : (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = v0 := by grind
          subst e162_0
          have e162_1 : (node p2041 p2042) = v2 := by grind
          subst e162_1
          rw [op_c3 hm122 hm146 hm162]
          show (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (op (node (node (node p2040 p2040) p2041) p2041) v3))
          by_cases hm163 : c1 (node (node (node p2040 p2040) p2041) p2041) v3
          · obtain ⟨p2058, p2059, p2060, p2061, ea163, eb163⟩ := c1_elim hm163
            have e163_0 : (node (node p2041 p2060) p2061) = v3 := by grind
            subst e163_0
            have e163_1 : p2040 = p2058 := by grind
            subst e163_1
            have e163_2 : p2041 = p2059 := by grind
            subst e163_2
            rw [op_c1 hm163]
            show (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) p2041)
            have hn164 : ¬ c1 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) p2041 := by
              intro h
              obtain ⟨p2077, p2078, p2079, p2080, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn165 : ¬ c2 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) p2041 := by
              intro h
              obtain ⟨p2081, p2082, p2083, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn166 : ¬ c3 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) p2041 := by
              intro h
              obtain ⟨p2084, p2085, p2086, p2087, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy167 : c4 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) p2041 := c4_intro v1 p2039 p2040 p2041
            rw [op_c4 hn164 hn165 hn166 hy167]
            show (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))
            rfl
          · by_cases hm168 : c2 (node (node (node p2040 p2040) p2041) p2041) v3
            · obtain ⟨p2092, p2093, p2094, ea168, eb168⟩ := c2_elim hm168
              have e168_0 : (node (node p2093 p2093) v3) = p2041 := by grind
              subst e168_0
              have e168_1 : p2040 = p2092 := by grind
              subst e168_1
              have e168_2 : v3 = p2094 := by grind
              subst e168_2
              rw [op_c2 hm163 hm168]
              show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node p2093 p2093) v3))
              have hn169 : ¬ c1 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node p2093 p2093) v3) := by
                intro h
                obtain ⟨p2113, p2114, p2115, p2116, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn170 : ¬ c2 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node p2093 p2093) v3) := by
                intro h
                obtain ⟨p2117, p2118, p2119, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn171 : ¬ c3 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node p2093 p2093) v3) := by
                intro h
                obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy172 : c4 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))) (node (node p2093 p2093) v3) := c4_intro v1 p2039 p2040 (node (node p2093 p2093) v3)
              rw [op_c4 hn169 hn170 hn171 hy172]
              show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) = (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3))) (node (node (node p2040 p2040) (node (node p2093 p2093) v3)) (node (node p2093 p2093) v3)))
              rfl
            · by_cases hm173 : c3 (node (node (node p2040 p2040) p2041) p2041) v3
              · obtain ⟨p2128, p2129, p2130, p2131, ea173, eb173⟩ := c3_elim hm173
                have e173_0 : (node p2130 p2131) = v3 := by grind
                subst e173_0
                have e173_1 : (node (node (node p2129 p2129) p2130) p2130) = p2041 := by grind
                subst e173_1
                have e173_2 : p2040 = p2128 := by grind
                subst e173_2
                rw [op_c3 hm163 hm168 hm173]
                show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2129 p2129) p2130) p2130))
                have hn174 : ¬ c1 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2129 p2129) p2130) p2130) := by
                  intro h
                  obtain ⟨p2154, p2155, p2156, p2157, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn175 : ¬ c2 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2129 p2129) p2130) p2130) := by
                  intro h
                  obtain ⟨p2158, p2159, p2160, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn176 : ¬ c3 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2129 p2129) p2130) p2130) := by
                  intro h
                  obtain ⟨p2161, p2162, p2163, p2164, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy177 : c4 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))) (node (node (node p2129 p2129) p2130) p2130) := c4_intro v1 p2039 p2040 (node (node (node p2129 p2129) p2130) p2130)
                rw [op_c4 hn174 hn175 hn176 hy177]
                show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) = (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130))) (node (node (node p2040 p2040) (node (node (node p2129 p2129) p2130) p2130)) (node (node (node p2129 p2129) p2130) p2130)))
                rfl
              · by_cases hm178 : c4 (node (node (node p2040 p2040) p2041) p2041) v3
                · obtain ⟨p2169, p2170, p2171, p2172, ea178, eb178⟩ := c4_elim hm178
                  have e178_0 : (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)) = p2041 := by grind
                  subst e178_0
                  have e178_1 : p2040 = p2169 := by grind
                  subst e178_1
                  have e178_2 : v3 = p2172 := by grind
                  subst e178_2
                  rw [op_c4 hm163 hm168 hm173 hm178]
                  show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))
                  have hn179 : ¬ c1 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)) := by
                    intro h
                    obtain ⟨p2199, p2200, p2201, p2202, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn180 : ¬ c2 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)) := by
                    intro h
                    obtain ⟨p2203, p2204, p2205, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn181 : ¬ c3 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)) := by
                    intro h
                    obtain ⟨p2206, p2207, p2208, p2209, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy182 : c4 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)) := c4_intro v1 p2039 p2040 (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))
                  rw [op_c4 hn179 hn180 hn181 hy182]
                  show (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) = (node (node (node p2039 p2039) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3)))) (node (node (node p2040 p2040) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))) (node (node (node p2170 p2170) (node (node (node p2171 p2171) v3) v3)) (node (node (node p2171 p2171) v3) v3))))
                  rfl
                · rw [op_free hm163 hm168 hm173 hm178]
                  show (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = (op (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node (node p2040 p2040) p2041) p2041) v3))
                  have hn183 : ¬ c1 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node (node p2040 p2040) p2041) p2041) v3) := by
                    intro h
                    obtain ⟨p2214, p2215, p2216, p2217, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn184 : ¬ c2 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node (node p2040 p2040) p2041) p2041) v3) := by
                    intro h
                    obtain ⟨p2218, p2219, p2220, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy185 : c3 (node (node (node v1 v1) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))) (node (node (node (node p2040 p2040) p2041) p2041) v3) := c3_intro v1 p2039 (node (node (node p2040 p2040) p2041) p2041) v3
                  rw [op_c3 hn183 hn184 hy185]
                  show (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041)) = (node (node (node p2039 p2039) (node (node (node p2040 p2040) p2041) p2041)) (node (node (node p2040 p2040) p2041) p2041))
                  rfl
        · by_cases hm186 : c4 v0 v2
          · obtain ⟨p2225, p2226, p2227, p2228, ea186, eb186⟩ := c4_elim hm186
            have e186_0 : (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = v0 := by grind
            subst e186_0
            have e186_1 : v2 = p2228 := by grind
            subst e186_1
            rw [op_c4 hm122 hm146 hm162 hm186]
            show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (op (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3))
            by_cases hm187 : c1 (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3
            · obtain ⟨p2248, p2249, p2250, p2251, ea187, eb187⟩ := c1_elim hm187
              have e187_0 : (node (node (node (node (node p2227 p2227) v2) v2) p2250) p2251) = v3 := by grind
              subst e187_0
              have e187_1 : p2226 = p2248 := by grind
              subst e187_1
              have e187_2 : (node (node (node p2227 p2227) v2) v2) = p2249 := by grind
              subst e187_2
              rw [op_c1 hm187]
              show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2))
              have hn188 : ¬ c1 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                intro h
                obtain ⟨p2271, p2272, p2273, p2274, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn189 : ¬ c2 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                intro h
                obtain ⟨p2275, p2276, p2277, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn190 : ¬ c3 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                intro h
                obtain ⟨p2278, p2279, p2280, p2281, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy191 : c4 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := c4_intro v1 p2225 p2226 (node (node (node p2227 p2227) v2) v2)
              rw [op_c4 hn188 hn189 hn190 hy191]
              show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))
              rfl
            · by_cases hm192 : c2 (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3
              · obtain ⟨p2286, p2287, p2288, ea192, eb192⟩ := c2_elim hm192
                have e192_0 : (node p2227 p2227) = v2 := by grind
                subst e192_0
                have e192_1 : (node p2227 p2227) = v3 := by grind
                subst e192_1
                have e192_2 : p2226 = p2286 := by grind
                subst e192_2
                have e192_3 : (node p2227 p2227) = p2287 := by grind
                subst e192_3
                have e192_4 : (node p2227 p2227) = p2288 := by grind
                subst e192_4
                rw [op_c2 hm187 hm192]
                show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))
                have hn193 : ¬ c1 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)) := by
                  intro h
                  obtain ⟨p2311, p2312, p2313, p2314, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn194 : ¬ c2 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)) := by
                  intro h
                  obtain ⟨p2315, p2316, p2317, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn195 : ¬ c3 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)) := by
                  intro h
                  obtain ⟨p2318, p2319, p2320, p2321, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy196 : c4 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)) := c4_intro v1 p2225 p2226 (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))
                rw [op_c4 hn193 hn194 hn195 hy196]
                show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) = (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))) (node (node (node p2227 p2227) (node p2227 p2227)) (node p2227 p2227))))
                rfl
              · by_cases hm197 : c3 (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3
                · obtain ⟨p2326, p2327, p2328, p2329, ea197, eb197⟩ := c3_elim hm197
                  have e197_0 : (node v2 p2329) = v3 := by grind
                  subst e197_0
                  have e197_1 : p2226 = p2326 := by grind
                  subst e197_1
                  have e197_2 : p2227 = p2327 := by grind
                  subst e197_2
                  have e197_3 : v2 = p2328 := by grind
                  subst e197_3
                  rw [op_c3 hm187 hm192 hm197]
                  show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2))
                  have hn198 : ¬ c1 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                    intro h
                    obtain ⟨p2356, p2357, p2358, p2359, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn199 : ¬ c2 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                    intro h
                    obtain ⟨p2360, p2361, p2362, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn200 : ¬ c3 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := by
                    intro h
                    obtain ⟨p2363, p2364, p2365, p2366, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy201 : c4 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2227 p2227) v2) v2) := c4_intro v1 p2225 p2226 (node (node (node p2227 p2227) v2) v2)
                  rw [op_c4 hn198 hn199 hn200 hy201]
                  show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))
                  rfl
                · by_cases hm202 : c4 (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3
                  · obtain ⟨p2371, p2372, p2373, p2374, ea202, eb202⟩ := c4_elim hm202
                    have e202_0 : (node (node (node p2373 p2373) v3) v3) = v2 := by grind
                    subst e202_0
                    have e202_1 : p2226 = p2371 := by grind
                    subst e202_1
                    have e202_2 : p2227 = p2372 := by grind
                    subst e202_2
                    have e202_3 : v3 = p2374 := by grind
                    subst e202_3
                    rw [op_c4 hm187 hm192 hm197 hm202]
                    show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))
                    have hn203 : ¬ c1 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)) := by
                      intro h
                      obtain ⟨p2405, p2406, p2407, p2408, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn204 : ¬ c2 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)) := by
                      intro h
                      obtain ⟨p2409, p2410, p2411, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn205 : ¬ c3 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)) := by
                      intro h
                      obtain ⟨p2412, p2413, p2414, p2415, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy206 : c4 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)) := c4_intro v1 p2225 p2226 (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))
                    rw [op_c4 hn203 hn204 hn205 hy206]
                    show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) = (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3)))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))) (node (node (node p2227 p2227) (node (node (node p2373 p2373) v3) v3)) (node (node (node p2373 p2373) v3) v3))))
                    rfl
                  · rw [op_free hm187 hm192 hm197 hm202]
                    show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (op (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3))
                    have hn207 : ¬ c1 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3) := by
                      intro h
                      obtain ⟨p2420, p2421, p2422, p2423, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn208 : ¬ c2 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3) := by
                      intro h
                      obtain ⟨p2424, p2425, p2426, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy209 : c3 (node (node (node v1 v1) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))) (node (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3) := c3_intro v1 p2225 (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)) v3
                    rw [op_c3 hn207 hn208 hy209]
                    show (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) = (node (node (node p2225 p2225) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2))) (node (node (node p2226 p2226) (node (node (node p2227 p2227) v2) v2)) (node (node (node p2227 p2227) v2) v2)))
                    rfl
          · rw [op_free hm122 hm146 hm162 hm186]
            show v0 = (op (node (node (node v1 v1) v0) v0) (op (node v0 v2) v3))
            by_cases hm210 : c1 (node v0 v2) v3
            · obtain ⟨p2431, p2432, p2433, p2434, ea210, eb210⟩ := c1_elim hm210
              have e210_0 : (node (node p2431 p2431) v2) = v0 := by grind
              subst e210_0
              have e210_1 : (node (node v2 p2433) p2434) = v3 := by grind
              subst e210_1
              have e210_2 : v2 = p2432 := by grind
              subst e210_2
              rw [op_c1 hm210]
              show (node (node p2431 p2431) v2) = (op (node (node (node v1 v1) (node (node p2431 p2431) v2)) (node (node p2431 p2431) v2)) v2)
              have hn211 : ¬ c1 (node (node (node v1 v1) (node (node p2431 p2431) v2)) (node (node p2431 p2431) v2)) v2 := by
                intro h
                obtain ⟨p2458, p2459, p2460, p2461, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy212 : c2 (node (node (node v1 v1) (node (node p2431 p2431) v2)) (node (node p2431 p2431) v2)) v2 := c2_intro v1 p2431 v2
              rw [op_c2 hn211 hy212]
              show (node (node p2431 p2431) v2) = (node (node p2431 p2431) v2)
              rfl
            · by_cases hm213 : c2 (node v0 v2) v3
              · obtain ⟨p2465, p2466, p2467, ea213, eb213⟩ := c2_elim hm213
                have e213_0 : (node (node p2465 p2465) (node (node p2466 p2466) v3)) = v0 := by grind
                subst e213_0
                have e213_1 : (node (node p2466 p2466) v3) = v2 := by grind
                subst e213_1
                have e213_2 : v3 = p2467 := by grind
                subst e213_2
                rw [op_c2 hm210 hm213]
                show (node (node p2465 p2465) (node (node p2466 p2466) v3)) = (op (node (node (node v1 v1) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2466 p2466) v3))
                have hn214 : ¬ c1 (node (node (node v1 v1) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2466 p2466) v3) := by
                  intro h
                  obtain ⟨p2494, p2495, p2496, p2497, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy215 : c2 (node (node (node v1 v1) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2465 p2465) (node (node p2466 p2466) v3))) (node (node p2466 p2466) v3) := c2_intro v1 p2465 (node (node p2466 p2466) v3)
                rw [op_c2 hn214 hy215]
                show (node (node p2465 p2465) (node (node p2466 p2466) v3)) = (node (node p2465 p2465) (node (node p2466 p2466) v3))
                rfl
              · by_cases hm216 : c3 (node v0 v2) v3
                · obtain ⟨p2501, p2502, p2503, p2504, ea216, eb216⟩ := c3_elim hm216
                  have e216_0 : (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503)) = v0 := by grind
                  subst e216_0
                  have e216_1 : (node (node (node p2502 p2502) p2503) p2503) = v2 := by grind
                  subst e216_1
                  have e216_2 : (node p2503 p2504) = v3 := by grind
                  subst e216_2
                  rw [op_c3 hm210 hm213 hm216]
                  show (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503)) = (op (node (node (node v1 v1) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node (node p2502 p2502) p2503) p2503))
                  have hn217 : ¬ c1 (node (node (node v1 v1) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node (node p2502 p2502) p2503) p2503) := by
                    intro h
                    obtain ⟨p2535, p2536, p2537, p2538, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy218 : c2 (node (node (node v1 v1) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))) (node (node (node p2502 p2502) p2503) p2503) := c2_intro v1 p2501 (node (node (node p2502 p2502) p2503) p2503)
                  rw [op_c2 hn217 hy218]
                  show (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503)) = (node (node p2501 p2501) (node (node (node p2502 p2502) p2503) p2503))
                  rfl
                · by_cases hm219 : c4 (node v0 v2) v3
                  · obtain ⟨p2542, p2543, p2544, p2545, ea219, eb219⟩ := c4_elim hm219
                    have e219_0 : (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3))) = v0 := by grind
                    subst e219_0
                    have e219_1 : (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)) = v2 := by grind
                    subst e219_1
                    have e219_2 : v3 = p2545 := by grind
                    subst e219_2
                    rw [op_c4 hm210 hm213 hm216 hm219]
                    show (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3))) = (op (node (node (node v1 v1) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))
                    have hn220 : ¬ c1 (node (node (node v1 v1) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)) := by
                      intro h
                      obtain ⟨p2580, p2581, p2582, p2583, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy221 : c2 (node (node (node v1 v1) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)) := c2_intro v1 p2542 (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3))
                    rw [op_c2 hn220 hy221]
                    show (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3))) = (node (node p2542 p2542) (node (node (node p2543 p2543) (node (node (node p2544 p2544) v3) v3)) (node (node (node p2544 p2544) v3) v3)))
                    rfl
                  · rw [op_free hm210 hm213 hm216 hm219]
                    show v0 = (op (node (node (node v1 v1) v0) v0) (node (node v0 v2) v3))
                    have hy222 : c1 (node (node (node v1 v1) v0) v0) (node (node v0 v2) v3) := c1_intro v1 v0 v2 v3
                    rw [op_c1 hy222]
                    show v0 = v0
                    rfl

end MDLab.TermModel.Ad663d9b80d

#print axioms MDLab.TermModel.Ad663d9b80d.law
