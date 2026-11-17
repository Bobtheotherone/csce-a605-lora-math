/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*(y*(w*w))))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A2e35307544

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 (node X0 (node X3 X3))))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (node (l (l (l a))) (node (l (r (r (r b)))) (l (r (r (r b))))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 (node X0 (node X3 X3)))) :=
  ⟨(l (l (l a))), (r a), (l (r b)), (l (r (r (r b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 (node X0 (node X3 X3)))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 (op v1 (op v3 v3))))) := by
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
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 (op v1 (op v3 v3)))))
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
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 (op v1 (op v3 v3)))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op v1 (op v3 v3)))))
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
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (op v1 (node v3 v3)))))
  have hn13 : ¬ c1 v1 (node v3 v3) := by
    intro h
    obtain ⟨p1040, p1041, p1042, p1043, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  by_cases hm14 : c2 v1 (node v3 v3)
  · obtain ⟨p1044, p1045, p1046, ea14, eb14⟩ := c2_elim hm14
    have e14_0 : (node (node (node v3 v3) v3) p1045) = v1 := by grind
    subst e14_0
    have e14_1 : v3 = p1044 := by grind
    subst e14_1
    have e14_2 : v3 = p1046 := by grind
    subst e14_2
    rw [op_c2 hn13 hm14]
    show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (op (node (node (node v3 v3) v3) p1045) (op v2 p1045)))
    by_cases hm15 : c1 v2 p1045
    · obtain ⟨p1050, p1051, p1052, p1053, ea15, eb15⟩ := c1_elim hm15
      have e15_0 : (node (node (node p1050 p1050) p1050) p1051) = v2 := by grind
      subst e15_0
      have e15_1 : (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) = p1045 := by grind
      subst e15_1
      rw [op_c1 hm15]
      show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (op (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051))
      by_cases hm16 : c1 (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051
      · obtain ⟨p1058, p1059, p1060, p1061, ea16, eb16⟩ := c1_elim hm16
        have e16_0 : (node v3 (node p1060 (node v3 (node p1061 p1061)))) = p1051 := by grind
        subst e16_0
        have e16_1 : v3 = p1058 := by grind
        subst e16_1
        have e16_2 : (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) = p1059 := by grind
        subst e16_2
        rw [op_c1 hm16]
        show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))
        have hn17 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
          intro h
          obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn18 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy19 : c3 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := c3_intro v3 (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) v0
        rw [op_c3 hn17 hn18 hy19]
        show v0 = v0
        rfl
      · by_cases hm20 : c2 (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051
        · obtain ⟨p1076, p1077, p1078, ea20, eb20⟩ := c2_elim hm20
          have e20_0 : (node v3 p1078) = p1051 := by grind
          subst e20_0
          have e20_1 : v3 = p1076 := by grind
          subst e20_1
          have e20_2 : (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) = p1077 := by grind
          subst e20_2
          rw [op_c2 hm16 hm20]
          show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))
          have hn21 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
            intro h
            obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn22 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
            intro h
            obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy23 : c3 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := c3_intro v3 (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) v0
          rw [op_c3 hn21 hn22 hy23]
          show v0 = v0
          rfl
        · by_cases hm24 : c3 (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051
          · obtain ⟨p1096, p1097, p1098, ea24, eb24⟩ := c3_elim hm24
            have e24_0 : (node (node (node p1096 p1096) p1096) p1051) = v3 := by grind
            subst e24_0
            have e24_1 : p1051 = p1097 := by grind
            subst e24_1
            have e24_2 : (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) = p1098 := by grind
            subst e24_2
            rw [op_c3 hm16 hm20 hm24]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))
            have hn25 : ¬ c1 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
              intro h
              obtain ⟨p1109, p1110, p1111, p1112, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn26 : ¬ c2 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := by
              intro h
              obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy27 : c3 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node (node (node (node p1096 p1096) p1096) p1051) (node (node (node p1096 p1096) p1096) p1051)) (node (node (node p1096 p1096) p1096) p1051)) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) := c3_intro (node (node (node p1096 p1096) p1096) p1051) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))) v0
            rw [op_c3 hn25 hn26 hy27]
            show v0 = v0
            rfl
          · rw [op_free hm16 hm20 hm24]
            show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051))
            by_cases hm28 : c1 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051)
            · obtain ⟨p1119, p1120, p1121, p1122, ea28, eb28⟩ := c1_elim hm28
              have e28_0 : (node p1121 (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node p1122 p1122))) = p1051 := by grind
              subst e28_0
              have e28_1 : (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) = p1119 := by grind
              subst e28_1
              have e28_2 : v0 = p1120 := by grind
              subst e28_2
              rw [op_c1 hm28]
              show v0 = v0
              rfl
            · have hy29 : c2 (node (node (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053)))))) v0) (node (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) p1051) := c2_intro (node (node (node v3 v3) v3) (node p1050 (node p1052 (node p1050 (node p1053 p1053))))) v0 p1051
              rw [op_c2 hm28 hy29]
              show v0 = v0
              rfl
    · by_cases hm30 : c2 v2 p1045
      · obtain ⟨p1140, p1141, p1142, ea30, eb30⟩ := c2_elim hm30
        have e30_0 : (node (node (node p1140 p1140) p1140) p1141) = v2 := by grind
        subst e30_0
        have e30_1 : (node p1140 p1142) = p1045 := by grind
        subst e30_1
        rw [op_c2 hm15 hm30]
        show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (op (node (node (node v3 v3) v3) (node p1140 p1142)) p1141))
        by_cases hm31 : c1 (node (node (node v3 v3) v3) (node p1140 p1142)) p1141
        · obtain ⟨p1150, p1151, p1152, p1153, ea31, eb31⟩ := c1_elim hm31
          have e31_0 : (node v3 (node p1152 (node v3 (node p1153 p1153)))) = p1141 := by grind
          subst e31_0
          have e31_1 : v3 = p1150 := by grind
          subst e31_1
          have e31_2 : (node p1140 p1142) = p1151 := by grind
          subst e31_2
          rw [op_c1 hm31]
          show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142))
          have hn32 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := by
            intro h
            obtain ⟨p1162, p1163, p1164, p1165, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn33 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := by
            intro h
            obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy34 : c3 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := c3_intro v3 (node p1140 p1142) v0
          rw [op_c3 hn32 hn33 hy34]
          show v0 = v0
          rfl
        · by_cases hm35 : c2 (node (node (node v3 v3) v3) (node p1140 p1142)) p1141
          · obtain ⟨p1172, p1173, p1174, ea35, eb35⟩ := c2_elim hm35
            have e35_0 : (node v3 p1174) = p1141 := by grind
            subst e35_0
            have e35_1 : v3 = p1172 := by grind
            subst e35_1
            have e35_2 : (node p1140 p1142) = p1173 := by grind
            subst e35_2
            rw [op_c2 hm31 hm35]
            show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142))
            have hn36 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := by
              intro h
              obtain ⟨p1186, p1187, p1188, p1189, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn37 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := by
              intro h
              obtain ⟨p1190, p1191, p1192, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy38 : c3 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node p1140 p1142) := c3_intro v3 (node p1140 p1142) v0
            rw [op_c3 hn36 hn37 hy38]
            show v0 = v0
            rfl
          · by_cases hm39 : c3 (node (node (node v3 v3) v3) (node p1140 p1142)) p1141
            · obtain ⟨p1196, p1197, p1198, ea39, eb39⟩ := c3_elim hm39
              have e39_0 : (node (node (node p1196 p1196) p1196) p1141) = v3 := by grind
              subst e39_0
              have e39_1 : p1141 = p1197 := by grind
              subst e39_1
              have e39_2 : (node p1140 p1142) = p1198 := by grind
              subst e39_2
              rw [op_c3 hm31 hm35 hm39]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) v0) (node p1140 p1142))
              have hn40 : ¬ c1 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) v0) (node p1140 p1142) := by
                intro h
                obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn41 : ¬ c2 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) v0) (node p1140 p1142) := by
                intro h
                obtain ⟨p1217, p1218, p1219, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy42 : c3 (node (node (node (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142)) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) (node (node (node (node (node (node p1196 p1196) p1196) p1141) (node (node (node p1196 p1196) p1196) p1141)) (node (node (node p1196 p1196) p1196) p1141)) (node p1140 p1142))) v0) (node p1140 p1142) := c3_intro (node (node (node p1196 p1196) p1196) p1141) (node p1140 p1142) v0
              rw [op_c3 hn40 hn41 hy42]
              show v0 = v0
              rfl
            · rw [op_free hm31 hm35 hm39]
              show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node (node (node (node v3 v3) v3) (node p1140 p1142)) p1141))
              by_cases hm43 : c1 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node (node (node (node v3 v3) v3) (node p1140 p1142)) p1141)
              · obtain ⟨p1223, p1224, p1225, p1226, ea43, eb43⟩ := c1_elim hm43
                have e43_0 : (node p1225 (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node p1226 p1226))) = p1141 := by grind
                subst e43_0
                have e43_1 : (node (node (node v3 v3) v3) (node p1140 p1142)) = p1223 := by grind
                subst e43_1
                have e43_2 : v0 = p1224 := by grind
                subst e43_2
                rw [op_c1 hm43]
                show v0 = v0
                rfl
              · have hy44 : c2 (node (node (node (node (node (node v3 v3) v3) (node p1140 p1142)) (node (node (node v3 v3) v3) (node p1140 p1142))) (node (node (node v3 v3) v3) (node p1140 p1142))) v0) (node (node (node (node v3 v3) v3) (node p1140 p1142)) p1141) := c2_intro (node (node (node v3 v3) v3) (node p1140 p1142)) v0 p1141
                rw [op_c2 hm43 hy44]
                show v0 = v0
                rfl
      · by_cases hm45 : c3 v2 p1045
        · obtain ⟨p1248, p1249, p1250, ea45, eb45⟩ := c3_elim hm45
          have e45_0 : (node (node (node (node (node (node p1248 p1248) p1248) p1045) (node (node (node p1248 p1248) p1248) p1045)) (node (node (node p1248 p1248) p1248) p1045)) p1250) = v2 := by grind
          subst e45_0
          have e45_1 : p1045 = p1249 := by grind
          subst e45_1
          rw [op_c3 hm15 hm30 hm45]
          show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (op (node (node (node v3 v3) v3) p1045) p1250))
          by_cases hm46 : c1 (node (node (node v3 v3) v3) p1045) p1250
          · obtain ⟨p1261, p1262, p1263, p1264, ea46, eb46⟩ := c1_elim hm46
            have e46_0 : (node v3 (node p1263 (node v3 (node p1264 p1264)))) = p1250 := by grind
            subst e46_0
            have e46_1 : v3 = p1261 := by grind
            subst e46_1
            have e46_2 : p1045 = p1262 := by grind
            subst e46_2
            rw [op_c1 hm46]
            show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045)
            have hn47 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
              intro h
              obtain ⟨p1276, p1277, p1278, p1279, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn48 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
              intro h
              obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy49 : c3 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := c3_intro v3 p1045 v0
            rw [op_c3 hn47 hn48 hy49]
            show v0 = v0
            rfl
          · by_cases hm50 : c2 (node (node (node v3 v3) v3) p1045) p1250
            · obtain ⟨p1286, p1287, p1288, ea50, eb50⟩ := c2_elim hm50
              have e50_0 : (node v3 p1288) = p1250 := by grind
              subst e50_0
              have e50_1 : v3 = p1286 := by grind
              subst e50_1
              have e50_2 : p1045 = p1287 := by grind
              subst e50_2
              rw [op_c2 hm46 hm50]
              show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045)
              have hn51 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
                intro h
                obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn52 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
                intro h
                obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy53 : c3 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := c3_intro v3 p1045 v0
              rw [op_c3 hn51 hn52 hy53]
              show v0 = v0
              rfl
            · by_cases hm54 : c3 (node (node (node v3 v3) v3) p1045) p1250
              · obtain ⟨p1313, p1314, p1315, ea54, eb54⟩ := c3_elim hm54
                have e54_0 : (node (node (node p1313 p1313) p1313) p1250) = v3 := by grind
                subst e54_0
                have e54_1 : p1250 = p1314 := by grind
                subst e54_1
                have e54_2 : p1045 = p1315 := by grind
                subst e54_2
                rw [op_c3 hm46 hm50 hm54]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) v0) p1045)
                have hn55 : ¬ c1 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) v0) p1045 := by
                  intro h
                  obtain ⟨p1333, p1334, p1335, p1336, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn56 : ¬ c2 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) v0) p1045 := by
                  intro h
                  obtain ⟨p1337, p1338, p1339, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy57 : c3 (node (node (node (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) (node (node (node (node (node (node p1313 p1313) p1313) p1250) (node (node (node p1313 p1313) p1313) p1250)) (node (node (node p1313 p1313) p1313) p1250)) p1045)) v0) p1045 := c3_intro (node (node (node p1313 p1313) p1313) p1250) p1045 v0
                rw [op_c3 hn55 hn56 hy57]
                show v0 = v0
                rfl
              · rw [op_free hm46 hm50 hm54]
                show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) p1250))
                by_cases hm58 : c1 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) p1250)
                · obtain ⟨p1343, p1344, p1345, p1346, ea58, eb58⟩ := c1_elim hm58
                  have e58_0 : (node p1345 (node (node (node (node v3 v3) v3) p1045) (node p1346 p1346))) = p1250 := by grind
                  subst e58_0
                  have e58_1 : (node (node (node v3 v3) v3) p1045) = p1343 := by grind
                  subst e58_1
                  have e58_2 : v0 = p1344 := by grind
                  subst e58_2
                  rw [op_c1 hm58]
                  show v0 = v0
                  rfl
                · have hy59 : c2 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) p1250) := c2_intro (node (node (node v3 v3) v3) p1045) v0 p1250
                  rw [op_c2 hm58 hy59]
                  show v0 = v0
                  rfl
        · rw [op_free hm15 hm30 hm45]
          show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (op (node (node (node v3 v3) v3) p1045) (node v2 p1045)))
          by_cases hm60 : c1 (node (node (node v3 v3) v3) p1045) (node v2 p1045)
          · obtain ⟨p1371, p1372, p1373, p1374, ea60, eb60⟩ := c1_elim hm60
            have e60_0 : v3 = v2 := by grind
            subst e60_0
            have e60_1 : (node p1373 (node v3 (node p1374 p1374))) = p1045 := by grind
            subst e60_1
            have e60_2 : v3 = p1371 := by grind
            subst e60_2
            have e60_3 : (node p1373 (node v3 (node p1374 p1374))) = p1372 := by grind
            subst e60_3
            rw [op_c1 hm60]
            show v0 = (op (node (node (node (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374)))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) v0) (node p1373 (node v3 (node p1374 p1374))))
            have hn61 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374)))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) v0) (node p1373 (node v3 (node p1374 p1374))) := by
              intro h
              obtain ⟨p1389, p1390, p1391, p1392, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn62 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374)))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) v0) (node p1373 (node v3 (node p1374 p1374))) := by
              intro h
              obtain ⟨p1393, p1394, p1395, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy63 : c3 (node (node (node (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374)))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) (node (node (node v3 v3) v3) (node p1373 (node v3 (node p1374 p1374))))) v0) (node p1373 (node v3 (node p1374 p1374))) := c3_intro v3 (node p1373 (node v3 (node p1374 p1374))) v0
            rw [op_c3 hn61 hn62 hy63]
            show v0 = v0
            rfl
          · by_cases hm64 : c2 (node (node (node v3 v3) v3) p1045) (node v2 p1045)
            · obtain ⟨p1399, p1400, p1401, ea64, eb64⟩ := c2_elim hm64
              have e64_0 : v3 = v2 := by grind
              subst e64_0
              have e64_1 : v3 = p1399 := by grind
              subst e64_1
              have e64_2 : p1045 = p1400 := by grind
              subst e64_2
              have e64_3 : p1045 = p1401 := by grind
              subst e64_3
              rw [op_c2 hm60 hm64]
              show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045)
              have hn65 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
                intro h
                obtain ⟨p1419, p1420, p1421, p1422, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn66 : ¬ c2 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := by
                intro h
                obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy67 : c3 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) p1045 := c3_intro v3 p1045 v0
              rw [op_c3 hn65 hn66 hy67]
              show v0 = v0
              rfl
            · by_cases hm68 : c3 (node (node (node v3 v3) v3) p1045) (node v2 p1045)
              · obtain ⟨p1429, p1430, p1431, ea68, eb68⟩ := c3_elim hm68
                have e68_0 : (node (node (node p1429 p1429) p1429) (node v2 p1045)) = v3 := by grind
                subst e68_0
                have e68_1 : (node v2 p1045) = p1430 := by grind
                subst e68_1
                have e68_2 : p1045 = p1431 := by grind
                subst e68_2
                rw [op_c3 hm60 hm64 hm68]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) v0) p1045)
                have hn69 : ¬ c1 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) v0) p1045 := by
                  intro h
                  obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn70 : ¬ c2 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) v0) p1045 := by
                  intro h
                  obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy71 : c3 (node (node (node (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) (node (node (node (node (node (node p1429 p1429) p1429) (node v2 p1045)) (node (node (node p1429 p1429) p1429) (node v2 p1045))) (node (node (node p1429 p1429) p1429) (node v2 p1045))) p1045)) v0) p1045 := c3_intro (node (node (node p1429 p1429) p1429) (node v2 p1045)) p1045 v0
                rw [op_c3 hn69 hn70 hy71]
                show v0 = v0
                rfl
              · rw [op_free hm60 hm64 hm68]
                show v0 = (op (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) (node v2 p1045)))
                have hn72 : ¬ c1 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) (node v2 p1045)) := by
                  intro h
                  obtain ⟨p1462, p1463, p1464, p1465, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy73 : c2 (node (node (node (node (node (node v3 v3) v3) p1045) (node (node (node v3 v3) v3) p1045)) (node (node (node v3 v3) v3) p1045)) v0) (node (node (node (node v3 v3) v3) p1045) (node v2 p1045)) := c2_intro (node (node (node v3 v3) v3) p1045) v0 (node v2 p1045)
                rw [op_c2 hn72 hy73]
                show v0 = v0
                rfl
  · by_cases hm74 : c3 v1 (node v3 v3)
    · obtain ⟨p1469, p1470, p1471, ea74, eb74⟩ := c3_elim hm74
      have e74_0 : (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) = v1 := by grind
      subst e74_0
      have e74_1 : (node v3 v3) = p1470 := by grind
      subst e74_1
      rw [op_c3 hn13 hm14 hm74]
      show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (op (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (op v2 p1471)))
      by_cases hm75 : c1 v2 p1471
      · obtain ⟨p1478, p1479, p1480, p1481, ea75, eb75⟩ := c1_elim hm75
        have e75_0 : (node (node (node p1478 p1478) p1478) p1479) = v2 := by grind
        subst e75_0
        have e75_1 : (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) = p1471 := by grind
        subst e75_1
        rw [op_c1 hm75]
        show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (op (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479))
        by_cases hm76 : c1 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479
        · obtain ⟨p1489, p1490, p1491, p1492, ea76, eb76⟩ := c1_elim hm76
          have e76_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1491 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1492 p1492)))) = p1479 := by grind
          subst e76_0
          have e76_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1489 := by grind
          subst e76_1
          have e76_2 : (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) = p1490 := by grind
          subst e76_2
          rw [op_c1 hm76]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))
          have hn77 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
            intro h
            obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn78 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
            intro h
            obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy79 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) v0
          rw [op_c3 hn77 hn78 hy79]
          show v0 = v0
          rfl
        · by_cases hm80 : c2 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479
          · obtain ⟨p1510, p1511, p1512, ea80, eb80⟩ := c2_elim hm80
            have e80_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) p1512) = p1479 := by grind
            subst e80_0
            have e80_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1510 := by grind
            subst e80_1
            have e80_2 : (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) = p1511 := by grind
            subst e80_2
            rw [op_c2 hm76 hm80]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))
            have hn81 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
              intro h
              obtain ⟨p1523, p1524, p1525, p1526, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn82 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
              intro h
              obtain ⟨p1527, p1528, p1529, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy83 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) v0
            rw [op_c3 hn81 hn82 hy83]
            show v0 = v0
            rfl
          · by_cases hm84 : c3 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479
            · obtain ⟨p1533, p1534, p1535, ea84, eb84⟩ := c3_elim hm84
              have e84_0 : (node v3 v3) = p1479 := by grind
              subst e84_0
              have e84_1 : p1469 = p1533 := by grind
              subst e84_1
              have e84_2 : (node v3 v3) = p1534 := by grind
              subst e84_2
              have e84_3 : (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) = p1535 := by grind
              subst e84_3
              rw [op_c3 hm76 hm80 hm84]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))
              have hn85 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
                intro h
                obtain ⟨p1549, p1550, p1551, p1552, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn86 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := by
                intro h
                obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy87 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))) v0
              rw [op_c3 hn85 hn86 hy87]
              show v0 = v0
              rfl
            · rw [op_free hm76 hm80 hm84]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479))
              by_cases hm88 : c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479)
              · obtain ⟨p1559, p1560, p1561, p1562, ea88, eb88⟩ := c1_elim hm88
                have e88_0 : (node p1561 (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node p1562 p1562))) = p1479 := by grind
                subst e88_0
                have e88_1 : (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) = p1559 := by grind
                subst e88_1
                have e88_2 : v0 = p1560 := by grind
                subst e88_2
                rw [op_c1 hm88]
                show v0 = v0
                rfl
              · have hy89 : c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481)))))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) p1479) := c2_intro (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1478 (node p1480 (node p1478 (node p1481 p1481))))) v0 p1479
                rw [op_c2 hm88 hy89]
                show v0 = v0
                rfl
      · by_cases hm90 : c2 v2 p1471
        · obtain ⟨p1583, p1584, p1585, ea90, eb90⟩ := c2_elim hm90
          have e90_0 : (node (node (node p1583 p1583) p1583) p1584) = v2 := by grind
          subst e90_0
          have e90_1 : (node p1583 p1585) = p1471 := by grind
          subst e90_1
          rw [op_c2 hm75 hm90]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (op (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584))
          by_cases hm91 : c1 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584
          · obtain ⟨p1596, p1597, p1598, p1599, ea91, eb91⟩ := c1_elim hm91
            have e91_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1598 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1599 p1599)))) = p1584 := by grind
            subst e91_0
            have e91_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1596 := by grind
            subst e91_1
            have e91_2 : (node p1583 p1585) = p1597 := by grind
            subst e91_2
            rw [op_c1 hm91]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585))
            have hn92 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
              intro h
              obtain ⟨p1611, p1612, p1613, p1614, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn93 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
              intro h
              obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy94 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1583 p1585) v0
            rw [op_c3 hn92 hn93 hy94]
            show v0 = v0
            rfl
          · by_cases hm95 : c2 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584
            · obtain ⟨p1621, p1622, p1623, ea95, eb95⟩ := c2_elim hm95
              have e95_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) p1623) = p1584 := by grind
              subst e95_0
              have e95_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1621 := by grind
              subst e95_1
              have e95_2 : (node p1583 p1585) = p1622 := by grind
              subst e95_2
              rw [op_c2 hm91 hm95]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585))
              have hn96 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
                intro h
                obtain ⟨p1638, p1639, p1640, p1641, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn97 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
                intro h
                obtain ⟨p1642, p1643, p1644, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy98 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1583 p1585) v0
              rw [op_c3 hn96 hn97 hy98]
              show v0 = v0
              rfl
            · by_cases hm99 : c3 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584
              · obtain ⟨p1648, p1649, p1650, ea99, eb99⟩ := c3_elim hm99
                have e99_0 : (node v3 v3) = p1584 := by grind
                subst e99_0
                have e99_1 : p1469 = p1648 := by grind
                subst e99_1
                have e99_2 : (node v3 v3) = p1649 := by grind
                subst e99_2
                have e99_3 : (node p1583 p1585) = p1650 := by grind
                subst e99_3
                rw [op_c3 hm91 hm95 hm99]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585))
                have hn100 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
                  intro h
                  obtain ⟨p1668, p1669, p1670, p1671, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn101 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := by
                  intro h
                  obtain ⟨p1672, p1673, p1674, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy102 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node p1583 p1585) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1583 p1585) v0
                rw [op_c3 hn100 hn101 hy102]
                show v0 = v0
                rfl
              · rw [op_free hm91 hm95 hm99]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584))
                by_cases hm103 : c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584)
                · obtain ⟨p1678, p1679, p1680, p1681, ea103, eb103⟩ := c1_elim hm103
                  have e103_0 : (node p1680 (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node p1681 p1681))) = p1584 := by grind
                  subst e103_0
                  have e103_1 : (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) = p1678 := by grind
                  subst e103_1
                  have e103_2 : v0 = p1679 := by grind
                  subst e103_2
                  rw [op_c1 hm103]
                  show v0 = v0
                  rfl
                · have hy104 : c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585))) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) p1584) := c2_intro (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1583 p1585)) v0 p1584
                  rw [op_c2 hm103 hy104]
                  show v0 = v0
                  rfl
        · by_cases hm105 : c3 v2 p1471
          · obtain ⟨p1706, p1707, p1708, ea105, eb105⟩ := c3_elim hm105
            have e105_0 : (node (node (node (node (node (node p1706 p1706) p1706) p1471) (node (node (node p1706 p1706) p1706) p1471)) (node (node (node p1706 p1706) p1706) p1471)) p1708) = v2 := by grind
            subst e105_0
            have e105_1 : p1471 = p1707 := by grind
            subst e105_1
            rw [op_c3 hm75 hm90 hm105]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (op (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708))
            by_cases hm106 : c1 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708
            · obtain ⟨p1722, p1723, p1724, p1725, ea106, eb106⟩ := c1_elim hm106
              have e106_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1724 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1725 p1725)))) = p1708 := by grind
              subst e106_0
              have e106_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1722 := by grind
              subst e106_1
              have e106_2 : p1471 = p1723 := by grind
              subst e106_2
              rw [op_c1 hm106]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471)
              have hn107 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                intro h
                obtain ⟨p1740, p1741, p1742, p1743, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn108 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                intro h
                obtain ⟨p1744, p1745, p1746, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy109 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) p1471 v0
              rw [op_c3 hn107 hn108 hy109]
              show v0 = v0
              rfl
            · by_cases hm110 : c2 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708
              · obtain ⟨p1750, p1751, p1752, ea110, eb110⟩ := c2_elim hm110
                have e110_0 : (node (node (node (node p1469 p1469) p1469) (node v3 v3)) p1752) = p1708 := by grind
                subst e110_0
                have e110_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1750 := by grind
                subst e110_1
                have e110_2 : p1471 = p1751 := by grind
                subst e110_2
                rw [op_c2 hm106 hm110]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471)
                have hn111 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                  intro h
                  obtain ⟨p1770, p1771, p1772, p1773, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn112 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                  intro h
                  obtain ⟨p1774, p1775, p1776, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy113 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) p1471 v0
                rw [op_c3 hn111 hn112 hy113]
                show v0 = v0
                rfl
              · by_cases hm114 : c3 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708
                · obtain ⟨p1780, p1781, p1782, ea114, eb114⟩ := c3_elim hm114
                  have e114_0 : (node v3 v3) = p1708 := by grind
                  subst e114_0
                  have e114_1 : p1469 = p1780 := by grind
                  subst e114_1
                  have e114_2 : (node v3 v3) = p1781 := by grind
                  subst e114_2
                  have e114_3 : p1471 = p1782 := by grind
                  subst e114_3
                  rw [op_c3 hm106 hm110 hm114]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471)
                  have hn115 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                    intro h
                    obtain ⟨p1803, p1804, p1805, p1806, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn116 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                    intro h
                    obtain ⟨p1807, p1808, p1809, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy117 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) p1471 v0
                  rw [op_c3 hn115 hn116 hy117]
                  show v0 = v0
                  rfl
                · rw [op_free hm106 hm110 hm114]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708))
                  by_cases hm118 : c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708)
                  · obtain ⟨p1813, p1814, p1815, p1816, ea118, eb118⟩ := c1_elim hm118
                    have e118_0 : (node p1815 (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node p1816 p1816))) = p1708 := by grind
                    subst e118_0
                    have e118_1 : (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) = p1813 := by grind
                    subst e118_1
                    have e118_2 : v0 = p1814 := by grind
                    subst e118_2
                    rw [op_c1 hm118]
                    show v0 = v0
                    rfl
                  · have hy119 : c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) p1708) := c2_intro (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) v0 p1708
                    rw [op_c2 hm118 hy119]
                    show v0 = v0
                    rfl
          · rw [op_free hm75 hm90 hm105]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (op (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)))
            by_cases hm120 : c1 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)
            · obtain ⟨p1844, p1845, p1846, p1847, ea120, eb120⟩ := c1_elim hm120
              have e120_0 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = v2 := by grind
              subst e120_0
              have e120_1 : (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) = p1471 := by grind
              subst e120_1
              have e120_2 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1844 := by grind
              subst e120_2
              have e120_3 : (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) = p1845 := by grind
              subst e120_3
              rw [op_c1 hm120]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847)))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) v0) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))
              have hn121 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847)))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) v0) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) := by
                intro h
                obtain ⟨p1865, p1866, p1867, p1868, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn122 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847)))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) v0) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) := by
                intro h
                obtain ⟨p1869, p1870, p1871, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy123 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847)))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))))) v0) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1846 (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node p1847 p1847))) v0
              rw [op_c3 hn121 hn122 hy123]
              show v0 = v0
              rfl
            · by_cases hm124 : c2 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)
              · obtain ⟨p1875, p1876, p1877, ea124, eb124⟩ := c2_elim hm124
                have e124_0 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = v2 := by grind
                subst e124_0
                have e124_1 : (node (node (node p1469 p1469) p1469) (node v3 v3)) = p1875 := by grind
                subst e124_1
                have e124_2 : p1471 = p1876 := by grind
                subst e124_2
                have e124_3 : p1471 = p1877 := by grind
                subst e124_3
                rw [op_c2 hm120 hm124]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471)
                have hn125 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                  intro h
                  obtain ⟨p1898, p1899, p1900, p1901, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn126 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := by
                  intro h
                  obtain ⟨p1902, p1903, p1904, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy127 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) p1471 := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) p1471 v0
                rw [op_c3 hn125 hn126 hy127]
                show v0 = v0
                rfl
              · by_cases hm128 : c3 (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)
                · obtain ⟨p1908, p1909, p1910, ea128, eb128⟩ := c3_elim hm128
                  have e128_0 : v3 = v2 := by grind
                  subst e128_0
                  have e128_1 : v3 = p1471 := by grind
                  subst e128_1
                  have e128_2 : p1469 = p1908 := by grind
                  subst e128_2
                  have e128_3 : (node v3 v3) = p1909 := by grind
                  subst e128_3
                  have e128_4 : v3 = p1910 := by grind
                  subst e128_4
                  rw [op_c3 hm120 hm124 hm128]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) v0) v3)
                  have hn129 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) v0) v3 := by
                    intro h
                    obtain ⟨p1934, p1935, p1936, p1937, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn130 : ¬ c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) v0) v3 := by
                    intro h
                    obtain ⟨p1938, p1939, p1940, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy131 : c3 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) v3)) v0) v3 := c3_intro (node (node (node p1469 p1469) p1469) (node v3 v3)) v3 v0
                  rw [op_c3 hn129 hn130 hy131]
                  show v0 = v0
                  rfl
                · rw [op_free hm120 hm124 hm128]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)))
                  have hn132 : ¬ c1 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)) := by
                    intro h
                    obtain ⟨p1944, p1945, p1946, p1947, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy133 : c2 (node (node (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471)) v0) (node (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) (node v2 p1471)) := c2_intro (node (node (node (node (node (node p1469 p1469) p1469) (node v3 v3)) (node (node (node p1469 p1469) p1469) (node v3 v3))) (node (node (node p1469 p1469) p1469) (node v3 v3))) p1471) v0 (node v2 p1471)
                  rw [op_c2 hn132 hy133]
                  show v0 = v0
                  rfl
    · rw [op_free hn13 hm14 hm74]
      show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 (node v1 (node v3 v3)))))
      by_cases hm134 : c1 v2 (node v1 (node v3 v3))
      · obtain ⟨p1951, p1952, p1953, p1954, ea134, eb134⟩ := c1_elim hm134
        have e134_0 : (node (node (node v1 v1) v1) p1952) = v2 := by grind
        subst e134_0
        have e134_1 : (node v1 (node p1954 p1954)) = v3 := by grind
        subst e134_1
        have e134_2 : v1 = p1951 := by grind
        subst e134_2
        have e134_3 : (node v1 (node p1954 p1954)) = p1953 := by grind
        subst e134_3
        rw [op_c1 hm134]
        show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1952))
        by_cases hm135 : c1 v1 p1952
        · obtain ⟨p1965, p1966, p1967, p1968, ea135, eb135⟩ := c1_elim hm135
          have e135_0 : (node (node (node p1965 p1965) p1965) p1966) = v1 := by grind
          subst e135_0
          have e135_1 : (node p1965 (node p1967 (node p1965 (node p1968 p1968)))) = p1952 := by grind
          subst e135_1
          rw [op_c1 hm135]
          show v0 = (op (node (node (node (node (node (node p1965 p1965) p1965) p1966) (node (node (node p1965 p1965) p1965) p1966)) (node (node (node p1965 p1965) p1965) p1966)) v0) p1966)
          have hn136 : ¬ c1 (node (node (node (node (node (node p1965 p1965) p1965) p1966) (node (node (node p1965 p1965) p1965) p1966)) (node (node (node p1965 p1965) p1965) p1966)) v0) p1966 := by
            intro h
            obtain ⟨p1979, p1980, p1981, p1982, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn137 : ¬ c2 (node (node (node (node (node (node p1965 p1965) p1965) p1966) (node (node (node p1965 p1965) p1965) p1966)) (node (node (node p1965 p1965) p1965) p1966)) v0) p1966 := by
            intro h
            obtain ⟨p1983, p1984, p1985, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy138 : c3 (node (node (node (node (node (node p1965 p1965) p1965) p1966) (node (node (node p1965 p1965) p1965) p1966)) (node (node (node p1965 p1965) p1965) p1966)) v0) p1966 := c3_intro p1965 p1966 v0
          rw [op_c3 hn136 hn137 hy138]
          show v0 = v0
          rfl
        · by_cases hm139 : c2 v1 p1952
          · obtain ⟨p1989, p1990, p1991, ea139, eb139⟩ := c2_elim hm139
            have e139_0 : (node (node (node p1989 p1989) p1989) p1990) = v1 := by grind
            subst e139_0
            have e139_1 : (node p1989 p1991) = p1952 := by grind
            subst e139_1
            rw [op_c2 hm135 hm139]
            show v0 = (op (node (node (node (node (node (node p1989 p1989) p1989) p1990) (node (node (node p1989 p1989) p1989) p1990)) (node (node (node p1989 p1989) p1989) p1990)) v0) p1990)
            have hn140 : ¬ c1 (node (node (node (node (node (node p1989 p1989) p1989) p1990) (node (node (node p1989 p1989) p1989) p1990)) (node (node (node p1989 p1989) p1989) p1990)) v0) p1990 := by
              intro h
              obtain ⟨p2005, p2006, p2007, p2008, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn141 : ¬ c2 (node (node (node (node (node (node p1989 p1989) p1989) p1990) (node (node (node p1989 p1989) p1989) p1990)) (node (node (node p1989 p1989) p1989) p1990)) v0) p1990 := by
              intro h
              obtain ⟨p2009, p2010, p2011, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy142 : c3 (node (node (node (node (node (node p1989 p1989) p1989) p1990) (node (node (node p1989 p1989) p1989) p1990)) (node (node (node p1989 p1989) p1989) p1990)) v0) p1990 := c3_intro p1989 p1990 v0
            rw [op_c3 hn140 hn141 hy142]
            show v0 = v0
            rfl
          · by_cases hm143 : c3 v1 p1952
            · obtain ⟨p2015, p2016, p2017, ea143, eb143⟩ := c3_elim hm143
              have e143_0 : (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017) = v1 := by grind
              subst e143_0
              have e143_1 : p1952 = p2016 := by grind
              subst e143_1
              rw [op_c3 hm135 hm139 hm143]
              show v0 = (op (node (node (node (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) v0) p2017)
              have hn144 : ¬ c1 (node (node (node (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) v0) p2017 := by
                intro h
                obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn145 : ¬ c2 (node (node (node (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) v0) p2017 := by
                intro h
                obtain ⟨p2038, p2039, p2040, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy146 : c3 (node (node (node (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) (node (node (node (node (node (node p2015 p2015) p2015) p1952) (node (node (node p2015 p2015) p2015) p1952)) (node (node (node p2015 p2015) p2015) p1952)) p2017)) v0) p2017 := c3_intro (node (node (node p2015 p2015) p2015) p1952) p2017 v0
              rw [op_c3 hn144 hn145 hy146]
              show v0 = v0
              rfl
            · rw [op_free hm135 hm139 hm143]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1952))
              by_cases hm147 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1952)
              · obtain ⟨p2044, p2045, p2046, p2047, ea147, eb147⟩ := c1_elim hm147
                have e147_0 : (node p2046 (node v1 (node p2047 p2047))) = p1952 := by grind
                subst e147_0
                have e147_1 : v1 = p2044 := by grind
                subst e147_1
                have e147_2 : v0 = p2045 := by grind
                subst e147_2
                rw [op_c1 hm147]
                show v0 = v0
                rfl
              · have hy148 : c2 (node (node (node v1 v1) v1) v0) (node v1 p1952) := c2_intro v1 v0 p1952
                rw [op_c2 hm147 hy148]
                show v0 = v0
                rfl
      · by_cases hm149 : c2 v2 (node v1 (node v3 v3))
        · obtain ⟨p2071, p2072, p2073, ea149, eb149⟩ := c2_elim hm149
          have e149_0 : (node (node (node v1 v1) v1) p2072) = v2 := by grind
          subst e149_0
          have e149_1 : v1 = p2071 := by grind
          subst e149_1
          have e149_2 : (node v3 v3) = p2073 := by grind
          subst e149_2
          rw [op_c2 hm134 hm149]
          show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p2072))
          by_cases hm150 : c1 v1 p2072
          · obtain ⟨p2087, p2088, p2089, p2090, ea150, eb150⟩ := c1_elim hm150
            have e150_0 : (node (node (node p2087 p2087) p2087) p2088) = v1 := by grind
            subst e150_0
            have e150_1 : (node p2087 (node p2089 (node p2087 (node p2090 p2090)))) = p2072 := by grind
            subst e150_1
            rw [op_c1 hm150]
            show v0 = (op (node (node (node (node (node (node p2087 p2087) p2087) p2088) (node (node (node p2087 p2087) p2087) p2088)) (node (node (node p2087 p2087) p2087) p2088)) v0) p2088)
            have hn151 : ¬ c1 (node (node (node (node (node (node p2087 p2087) p2087) p2088) (node (node (node p2087 p2087) p2087) p2088)) (node (node (node p2087 p2087) p2087) p2088)) v0) p2088 := by
              intro h
              obtain ⟨p2105, p2106, p2107, p2108, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn152 : ¬ c2 (node (node (node (node (node (node p2087 p2087) p2087) p2088) (node (node (node p2087 p2087) p2087) p2088)) (node (node (node p2087 p2087) p2087) p2088)) v0) p2088 := by
              intro h
              obtain ⟨p2109, p2110, p2111, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy153 : c3 (node (node (node (node (node (node p2087 p2087) p2087) p2088) (node (node (node p2087 p2087) p2087) p2088)) (node (node (node p2087 p2087) p2087) p2088)) v0) p2088 := c3_intro p2087 p2088 v0
            rw [op_c3 hn151 hn152 hy153]
            show v0 = v0
            rfl
          · by_cases hm154 : c2 v1 p2072
            · obtain ⟨p2115, p2116, p2117, ea154, eb154⟩ := c2_elim hm154
              have e154_0 : (node (node (node p2115 p2115) p2115) p2116) = v1 := by grind
              subst e154_0
              have e154_1 : (node p2115 p2117) = p2072 := by grind
              subst e154_1
              rw [op_c2 hm150 hm154]
              show v0 = (op (node (node (node (node (node (node p2115 p2115) p2115) p2116) (node (node (node p2115 p2115) p2115) p2116)) (node (node (node p2115 p2115) p2115) p2116)) v0) p2116)
              have hn155 : ¬ c1 (node (node (node (node (node (node p2115 p2115) p2115) p2116) (node (node (node p2115 p2115) p2115) p2116)) (node (node (node p2115 p2115) p2115) p2116)) v0) p2116 := by
                intro h
                obtain ⟨p2135, p2136, p2137, p2138, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn156 : ¬ c2 (node (node (node (node (node (node p2115 p2115) p2115) p2116) (node (node (node p2115 p2115) p2115) p2116)) (node (node (node p2115 p2115) p2115) p2116)) v0) p2116 := by
                intro h
                obtain ⟨p2139, p2140, p2141, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy157 : c3 (node (node (node (node (node (node p2115 p2115) p2115) p2116) (node (node (node p2115 p2115) p2115) p2116)) (node (node (node p2115 p2115) p2115) p2116)) v0) p2116 := c3_intro p2115 p2116 v0
              rw [op_c3 hn155 hn156 hy157]
              show v0 = v0
              rfl
            · by_cases hm158 : c3 v1 p2072
              · obtain ⟨p2145, p2146, p2147, ea158, eb158⟩ := c3_elim hm158
                have e158_0 : (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147) = v1 := by grind
                subst e158_0
                have e158_1 : p2072 = p2146 := by grind
                subst e158_1
                rw [op_c3 hm150 hm154 hm158]
                show v0 = (op (node (node (node (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) v0) p2147)
                have hn159 : ¬ c1 (node (node (node (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) v0) p2147 := by
                  intro h
                  obtain ⟨p2168, p2169, p2170, p2171, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn160 : ¬ c2 (node (node (node (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) v0) p2147 := by
                  intro h
                  obtain ⟨p2172, p2173, p2174, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy161 : c3 (node (node (node (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) (node (node (node (node (node (node p2145 p2145) p2145) p2072) (node (node (node p2145 p2145) p2145) p2072)) (node (node (node p2145 p2145) p2145) p2072)) p2147)) v0) p2147 := c3_intro (node (node (node p2145 p2145) p2145) p2072) p2147 v0
                rw [op_c3 hn159 hn160 hy161]
                show v0 = v0
                rfl
              · rw [op_free hm150 hm154 hm158]
                show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p2072))
                by_cases hm162 : c1 (node (node (node v1 v1) v1) v0) (node v1 p2072)
                · obtain ⟨p2178, p2179, p2180, p2181, ea162, eb162⟩ := c1_elim hm162
                  have e162_0 : (node p2180 (node v1 (node p2181 p2181))) = p2072 := by grind
                  subst e162_0
                  have e162_1 : v1 = p2178 := by grind
                  subst e162_1
                  have e162_2 : v0 = p2179 := by grind
                  subst e162_2
                  rw [op_c1 hm162]
                  show v0 = v0
                  rfl
                · have hy163 : c2 (node (node (node v1 v1) v1) v0) (node v1 p2072) := c2_intro v1 v0 p2072
                  rw [op_c2 hm162 hy163]
                  show v0 = v0
                  rfl
        · by_cases hm164 : c3 v2 (node v1 (node v3 v3))
          · obtain ⟨p2209, p2210, p2211, ea164, eb164⟩ := c3_elim hm164
            have e164_0 : (node (node (node (node (node (node p2209 p2209) p2209) (node v1 (node v3 v3))) (node (node (node p2209 p2209) p2209) (node v1 (node v3 v3)))) (node (node (node p2209 p2209) p2209) (node v1 (node v3 v3)))) p2211) = v2 := by grind
            subst e164_0
            have e164_1 : (node v1 (node v3 v3)) = p2210 := by grind
            subst e164_1
            rw [op_c3 hm134 hm149 hm164]
            show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p2211))
            by_cases hm165 : c1 v1 p2211
            · obtain ⟨p2228, p2229, p2230, p2231, ea165, eb165⟩ := c1_elim hm165
              have e165_0 : (node (node (node p2228 p2228) p2228) p2229) = v1 := by grind
              subst e165_0
              have e165_1 : (node p2228 (node p2230 (node p2228 (node p2231 p2231)))) = p2211 := by grind
              subst e165_1
              rw [op_c1 hm165]
              show v0 = (op (node (node (node (node (node (node p2228 p2228) p2228) p2229) (node (node (node p2228 p2228) p2228) p2229)) (node (node (node p2228 p2228) p2228) p2229)) v0) p2229)
              have hn166 : ¬ c1 (node (node (node (node (node (node p2228 p2228) p2228) p2229) (node (node (node p2228 p2228) p2228) p2229)) (node (node (node p2228 p2228) p2228) p2229)) v0) p2229 := by
                intro h
                obtain ⟨p2249, p2250, p2251, p2252, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn167 : ¬ c2 (node (node (node (node (node (node p2228 p2228) p2228) p2229) (node (node (node p2228 p2228) p2228) p2229)) (node (node (node p2228 p2228) p2228) p2229)) v0) p2229 := by
                intro h
                obtain ⟨p2253, p2254, p2255, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy168 : c3 (node (node (node (node (node (node p2228 p2228) p2228) p2229) (node (node (node p2228 p2228) p2228) p2229)) (node (node (node p2228 p2228) p2228) p2229)) v0) p2229 := c3_intro p2228 p2229 v0
              rw [op_c3 hn166 hn167 hy168]
              show v0 = v0
              rfl
            · by_cases hm169 : c2 v1 p2211
              · obtain ⟨p2259, p2260, p2261, ea169, eb169⟩ := c2_elim hm169
                have e169_0 : (node (node (node p2259 p2259) p2259) p2260) = v1 := by grind
                subst e169_0
                have e169_1 : (node p2259 p2261) = p2211 := by grind
                subst e169_1
                rw [op_c2 hm165 hm169]
                show v0 = (op (node (node (node (node (node (node p2259 p2259) p2259) p2260) (node (node (node p2259 p2259) p2259) p2260)) (node (node (node p2259 p2259) p2259) p2260)) v0) p2260)
                have hn170 : ¬ c1 (node (node (node (node (node (node p2259 p2259) p2259) p2260) (node (node (node p2259 p2259) p2259) p2260)) (node (node (node p2259 p2259) p2259) p2260)) v0) p2260 := by
                  intro h
                  obtain ⟨p2282, p2283, p2284, p2285, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn171 : ¬ c2 (node (node (node (node (node (node p2259 p2259) p2259) p2260) (node (node (node p2259 p2259) p2259) p2260)) (node (node (node p2259 p2259) p2259) p2260)) v0) p2260 := by
                  intro h
                  obtain ⟨p2286, p2287, p2288, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy172 : c3 (node (node (node (node (node (node p2259 p2259) p2259) p2260) (node (node (node p2259 p2259) p2259) p2260)) (node (node (node p2259 p2259) p2259) p2260)) v0) p2260 := c3_intro p2259 p2260 v0
                rw [op_c3 hn170 hn171 hy172]
                show v0 = v0
                rfl
              · by_cases hm173 : c3 v1 p2211
                · obtain ⟨p2292, p2293, p2294, ea173, eb173⟩ := c3_elim hm173
                  have e173_0 : (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294) = v1 := by grind
                  subst e173_0
                  have e173_1 : p2211 = p2293 := by grind
                  subst e173_1
                  rw [op_c3 hm165 hm169 hm173]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) v0) p2294)
                  have hn174 : ¬ c1 (node (node (node (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) v0) p2294 := by
                    intro h
                    obtain ⟨p2318, p2319, p2320, p2321, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn175 : ¬ c2 (node (node (node (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) v0) p2294 := by
                    intro h
                    obtain ⟨p2322, p2323, p2324, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy176 : c3 (node (node (node (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) (node (node (node (node (node (node p2292 p2292) p2292) p2211) (node (node (node p2292 p2292) p2292) p2211)) (node (node (node p2292 p2292) p2292) p2211)) p2294)) v0) p2294 := c3_intro (node (node (node p2292 p2292) p2292) p2211) p2294 v0
                  rw [op_c3 hn174 hn175 hy176]
                  show v0 = v0
                  rfl
                · rw [op_free hm165 hm169 hm173]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p2211))
                  by_cases hm177 : c1 (node (node (node v1 v1) v1) v0) (node v1 p2211)
                  · obtain ⟨p2328, p2329, p2330, p2331, ea177, eb177⟩ := c1_elim hm177
                    have e177_0 : (node p2330 (node v1 (node p2331 p2331))) = p2211 := by grind
                    subst e177_0
                    have e177_1 : v1 = p2328 := by grind
                    subst e177_1
                    have e177_2 : v0 = p2329 := by grind
                    subst e177_2
                    rw [op_c1 hm177]
                    show v0 = v0
                    rfl
                  · have hy178 : c2 (node (node (node v1 v1) v1) v0) (node v1 p2211) := c2_intro v1 v0 p2211
                    rw [op_c2 hm177 hy178]
                    show v0 = v0
                    rfl
          · rw [op_free hm134 hm149 hm164]
            show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 (node v1 (node v3 v3)))))
            have hn179 : ¬ c1 v1 (node v2 (node v1 (node v3 v3))) := by
              intro h
              obtain ⟨p2362, p2363, p2364, p2365, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node p2365 p2365) p2363 (node p2365 p2365)
              grind [sz]
            by_cases hm180 : c2 v1 (node v2 (node v1 (node v3 v3)))
            · obtain ⟨p2369, p2370, p2371, ea180, eb180⟩ := c2_elim hm180
              have e180_0 : (node (node (node v2 v2) v2) p2370) = v1 := by grind
              subst e180_0
              have e180_1 : v2 = p2369 := by grind
              subst e180_1
              have e180_2 : (node (node (node (node v2 v2) v2) p2370) (node v3 v3)) = p2371 := by grind
              subst e180_2
              rw [op_c2 hn179 hm180]
              show v0 = (op (node (node (node (node (node (node v2 v2) v2) p2370) (node (node (node v2 v2) v2) p2370)) (node (node (node v2 v2) v2) p2370)) v0) p2370)
              have hn181 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p2370) (node (node (node v2 v2) v2) p2370)) (node (node (node v2 v2) v2) p2370)) v0) p2370 := by
                intro h
                obtain ⟨p2391, p2392, p2393, p2394, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn182 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p2370) (node (node (node v2 v2) v2) p2370)) (node (node (node v2 v2) v2) p2370)) v0) p2370 := by
                intro h
                obtain ⟨p2395, p2396, p2397, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy183 : c3 (node (node (node (node (node (node v2 v2) v2) p2370) (node (node (node v2 v2) v2) p2370)) (node (node (node v2 v2) v2) p2370)) v0) p2370 := c3_intro v2 p2370 v0
              rw [op_c3 hn181 hn182 hy183]
              show v0 = v0
              rfl
            · have hn184 : ¬ c3 v1 (node v2 (node v1 (node v3 v3))) := by
                intro h
                obtain ⟨p2401, p2402, p2403, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn179 hm180 hn184]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node v1 (node v3 v3)))))
              have hy185 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 (node v1 (node v3 v3)))) := c1_intro v1 v0 v2 v3
              rw [op_c1 hy185]
              show v0 = v0
              rfl

end MDLab.TermModel.A2e35307544

#print axioms MDLab.TermModel.A2e35307544.law
