/-!
# A term model for  x = ((y*(z*y))*(w*y))*(x*(y*(y*y)))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aabb4b50e70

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

/-- rule 1:  (node (node X0 (node X1 X0)) (node X2 X0)) * (node X3 (node X0 (node X0 X0)))  ->  X3 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (l a)))) (node (l (r a)) (l (l a)))) ∧ b = (node (l b) (node (l (l a)) (node (l (l a)) (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node X1 X0)) (node X2 X0)) ∧ b = (node X3 (node X0 (node X0 X0))) :=
  ⟨(l (l a)), (l (r (l a))), (l (r a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node X0 (node X1 X0)) (node X2 X0)) (node X3 (node X0 (node X0 X0))) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node X1 (node X1 X1))) X0) (node X2 (node X0 (node X1 (node X1 X1))))) * (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1))))))  ->  X3 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (l (l (l a)))) (node (l (r a)) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))))) ∧ b = (node (l b) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node X1 (node X1 X1))) X0) (node X2 (node X0 (node X1 (node X1 X1))))) ∧ b = (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (l (r a)), (l b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node X0 (node X1 (node X1 X1))) X0) (node X2 (node X0 (node X1 (node X1 X1))))) (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 (node X1 (node X1 X1))) X0) X0) * (node X2 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1))))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (l (l (l a)))) (l (l (l a)))) ∧ b = (node (l b) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node X1 (node X1 X1))) X0) X0) ∧ b = (node X2 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (l b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 (node X1 (node X1 X1))) X0) X0) (node X2 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 (node X1 (node X1 X1))) (node X2 (node X0 (node X1 (node X1 X1))))) X0) * (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1))))))  ->  X3 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (r (l a))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))))) (l (l (l a)))) ∧ b = (node (l b) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))) (node (l (l (l a))) (node (l (r (l (l a)))) (node (l (r (l (l a)))) (l (r (l (l a))))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node X1 (node X1 X1))) (node X2 (node X0 (node X1 (node X1 X1))))) X0) ∧ b = (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), (l (r (l a))), (l b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node X0 (node X1 (node X1 X1))) (node X2 (node X0 (node X1 (node X1 X1))))) X0) (node X3 (node (node X0 (node X1 (node X1 X1))) (node (node X0 (node X1 (node X1 X1))) (node X0 (node X1 (node X1 X1)))))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else if c3 a b then (l b) else if c4 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op v2 v1)) (op v3 v1)) (op v0 (op v1 (op v1 v1)))) := by
  by_cases hm1 : c1 v2 v1
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1003 (node p1000 (node p1000 p1000))) = v1 := by grind
    subst e1_0
    have e1_1 : (node (node p1000 (node p1001 p1000)) (node p1002 p1000)) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op (op (node p1003 (node p1000 (node p1000 p1000))) p1003) (op v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
    have hn2 : ¬ c1 (node p1003 (node p1000 (node p1000 p1000))) p1003 := by
      intro h
      obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn3 : ¬ c2 (node p1003 (node p1000 (node p1000 p1000))) p1003 := by
      intro h
      obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn4 : ¬ c3 (node p1003 (node p1000 (node p1000 p1000))) p1003 := by
      intro h
      obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn5 : ¬ c4 (node p1003 (node p1000 (node p1000 p1000))) p1003 := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn2 hn3 hn4 hn5]
    show v0 = (op (op (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (op v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
    by_cases hm6 : c1 v3 (node p1003 (node p1000 (node p1000 p1000)))
    · obtain ⟨p1023, p1024, p1025, p1026, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node p1000 (node p1024 p1000)) (node p1025 p1000)) = v3 := by grind
      subst e6_0
      have e6_1 : p1000 = p1023 := by grind
      subst e6_1
      have e6_2 : p1003 = p1026 := by grind
      subst e6_2
      rw [op_c1 hm6]
      show v0 = (op (op (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
      have hn7 : ¬ c1 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003 := by
        intro h
        obtain ⟨p1031, p1032, p1033, p1034, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn8 : ¬ c2 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003 := by
        intro h
        obtain ⟨p1035, p1036, p1037, p1038, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn9 : ¬ c3 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003 := by
        intro h
        obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn10 : ¬ c4 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003 := by
        intro h
        obtain ⟨p1042, p1043, p1044, p1045, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
      have hn11 : ¬ c1 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn12 : ¬ c2 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
        intro h
        obtain ⟨p1050, p1051, p1052, p1053, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn13 : ¬ c3 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c4 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, p1060, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
      have hn15 : ¬ c1 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
        intro h
        obtain ⟨p1061, p1062, p1063, p1064, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
        intro h
        obtain ⟨p1065, p1066, p1067, p1068, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c3 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c4 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn15 hn16 hn17 hn18]
      show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (op v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
      have hn19 : ¬ c1 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn20 : ¬ c2 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
        intro h
        obtain ⟨p1080, p1081, p1082, p1083, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn21 : ¬ c3 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
        intro h
        obtain ⟨p1084, p1085, p1086, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn22 : ¬ c4 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
        intro h
        obtain ⟨p1087, p1088, p1089, p1090, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn19 hn20 hn21 hn22]
      show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
      have hn23 : ¬ c1 (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))) := by
        intro h
        obtain ⟨p1091, p1092, p1093, p1094, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn24 : ¬ c2 (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))) := by
        intro h
        obtain ⟨p1095, p1096, p1097, p1098, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy25 : c3 (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) p1003) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))) := c3_intro p1003 p1000 v0
      rw [op_c3 hn23 hn24 hy25]
      show v0 = v0
      rfl
    · by_cases hm26 : c2 v3 (node p1003 (node p1000 (node p1000 p1000)))
      · obtain ⟨p1102, p1103, p1104, p1105, ea26, eb26⟩ := c2_elim hm26
        have e26_0 : (node (node (node p1102 (node p1103 (node p1103 p1103))) p1102) (node p1104 (node p1102 (node p1103 (node p1103 p1103))))) = v3 := by grind
        subst e26_0
        have e26_1 : (node p1102 (node p1103 (node p1103 p1103))) = p1000 := by grind
        subst e26_1
        have e26_2 : p1003 = p1105 := by grind
        subst e26_2
        rw [op_c2 hm6 hm26]
        show v0 = (op (op (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (op (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))))
        have hn27 : ¬ c1 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003 := by
          intro h
          obtain ⟨p1114, p1115, p1116, p1117, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn28 : ¬ c2 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003 := by
          intro h
          obtain ⟨p1118, p1119, p1120, p1121, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn29 : ¬ c3 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003 := by
          intro h
          obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn30 : ¬ c4 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003 := by
          intro h
          obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn27 hn28 hn29 hn30]
        show v0 = (op (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (op (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))))
        have hn31 : ¬ c1 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) := by
          intro h
          obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c2 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) := by
          intro h
          obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn33 : ¬ c3 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) := by
          intro h
          obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn34 : ¬ c4 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) := by
          intro h
          obtain ⟨p1140, p1141, p1142, p1143, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn31 hn32 hn33 hn34]
        show v0 = (op (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))))
        have hn35 : ¬ c1 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))) := by
          intro h
          obtain ⟨p1144, p1145, p1146, p1147, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn36 : ¬ c2 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))) := by
          intro h
          obtain ⟨p1148, p1149, p1150, p1151, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn37 : ¬ c3 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))) := by
          intro h
          obtain ⟨p1152, p1153, p1154, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn38 : ¬ c4 (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))) := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn35 hn36 hn37 hn38]
        show v0 = (op (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (op v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))))
        have hn39 : ¬ c1 v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))))) := by
          intro h
          obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn40 : ¬ c2 v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))))) := by
          intro h
          obtain ⟨p1163, p1164, p1165, p1166, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn41 : ¬ c3 v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))))) := by
          intro h
          obtain ⟨p1167, p1168, p1169, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn42 : ¬ c4 v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))))) := by
          intro h
          obtain ⟨p1170, p1171, p1172, p1173, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn39 hn40 hn41 hn42]
        show v0 = (op (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))))
        have hn43 : ¬ c1 (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))) := by
          intro h
          obtain ⟨p1174, p1175, p1176, p1177, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn44 : ¬ c2 (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))) := by
          intro h
          obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy45 : c3 (node (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103)))))) (node p1003 (node (node p1102 (node p1103 (node p1103 p1103))) (node (node p1102 (node p1103 (node p1103 p1103))) (node p1102 (node p1103 (node p1103 p1103))))))))) := c3_intro p1003 (node p1102 (node p1103 (node p1103 p1103))) v0
        rw [op_c3 hn43 hn44 hy45]
        show v0 = v0
        rfl
      · by_cases hm46 : c3 v3 (node p1003 (node p1000 (node p1000 p1000)))
        · obtain ⟨p1185, p1186, p1187, ea46, eb46⟩ := c3_elim hm46
          have e46_0 : (node (node (node p1185 (node p1186 (node p1186 p1186))) p1185) p1185) = v3 := by grind
          subst e46_0
          have e46_1 : (node p1185 (node p1186 (node p1186 p1186))) = p1000 := by grind
          subst e46_1
          have e46_2 : p1003 = p1187 := by grind
          subst e46_2
          rw [op_c3 hm6 hm26 hm46]
          show v0 = (op (op (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (op (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))))
          have hn47 : ¬ c1 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003 := by
            intro h
            obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn48 : ¬ c2 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003 := by
            intro h
            obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn49 : ¬ c3 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003 := by
            intro h
            obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn50 : ¬ c4 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003 := by
            intro h
            obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn47 hn48 hn49 hn50]
          show v0 = (op (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (op (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))))
          have hn51 : ¬ c1 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) := by
            intro h
            obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn52 : ¬ c2 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) := by
            intro h
            obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn53 : ¬ c3 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) := by
            intro h
            obtain ⟨p1222, p1223, p1224, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn54 : ¬ c4 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) := by
            intro h
            obtain ⟨p1225, p1226, p1227, p1228, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn51 hn52 hn53 hn54]
          show v0 = (op (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))))
          have hn55 : ¬ c1 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))) := by
            intro h
            obtain ⟨p1229, p1230, p1231, p1232, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn56 : ¬ c2 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))) := by
            intro h
            obtain ⟨p1233, p1234, p1235, p1236, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn57 : ¬ c3 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))) := by
            intro h
            obtain ⟨p1237, p1238, p1239, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn58 : ¬ c4 (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))) := by
            intro h
            obtain ⟨p1240, p1241, p1242, p1243, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn55 hn56 hn57 hn58]
          show v0 = (op (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (op v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))))
          have hn59 : ¬ c1 v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))))) := by
            intro h
            obtain ⟨p1244, p1245, p1246, p1247, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn60 : ¬ c2 v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))))) := by
            intro h
            obtain ⟨p1248, p1249, p1250, p1251, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn61 : ¬ c3 v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))))) := by
            intro h
            obtain ⟨p1252, p1253, p1254, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn62 : ¬ c4 v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))))) := by
            intro h
            obtain ⟨p1255, p1256, p1257, p1258, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn59 hn60 hn61 hn62]
          show v0 = (op (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))))
          have hn63 : ¬ c1 (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))) := by
            intro h
            obtain ⟨p1259, p1260, p1261, p1262, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn64 : ¬ c2 (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))) := by
            intro h
            obtain ⟨p1263, p1264, p1265, p1266, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy65 : c3 (node (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186)))))) (node p1003 (node (node p1185 (node p1186 (node p1186 p1186))) (node (node p1185 (node p1186 (node p1186 p1186))) (node p1185 (node p1186 (node p1186 p1186))))))))) := c3_intro p1003 (node p1185 (node p1186 (node p1186 p1186))) v0
          rw [op_c3 hn63 hn64 hy65]
          show v0 = v0
          rfl
        · by_cases hm66 : c4 v3 (node p1003 (node p1000 (node p1000 p1000)))
          · obtain ⟨p1270, p1271, p1272, p1273, ea66, eb66⟩ := c4_elim hm66
            have e66_0 : (node (node (node p1270 (node p1271 (node p1271 p1271))) (node p1272 (node p1270 (node p1271 (node p1271 p1271))))) p1270) = v3 := by grind
            subst e66_0
            have e66_1 : (node p1270 (node p1271 (node p1271 p1271))) = p1000 := by grind
            subst e66_1
            have e66_2 : p1003 = p1273 := by grind
            subst e66_2
            rw [op_c4 hm6 hm26 hm46 hm66]
            show v0 = (op (op (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (op (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))))
            have hn67 : ¬ c1 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003 := by
              intro h
              obtain ⟨p1289, p1290, p1291, p1292, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn68 : ¬ c2 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003 := by
              intro h
              obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn69 : ¬ c3 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003 := by
              intro h
              obtain ⟨p1297, p1298, p1299, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn70 : ¬ c4 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003 := by
              intro h
              obtain ⟨p1300, p1301, p1302, p1303, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn67 hn68 hn69 hn70]
            show v0 = (op (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (op (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))))
            have hn71 : ¬ c1 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) := by
              intro h
              obtain ⟨p1304, p1305, p1306, p1307, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn72 : ¬ c2 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) := by
              intro h
              obtain ⟨p1308, p1309, p1310, p1311, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn73 : ¬ c3 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) := by
              intro h
              obtain ⟨p1312, p1313, p1314, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn74 : ¬ c4 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) := by
              intro h
              obtain ⟨p1315, p1316, p1317, p1318, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn71 hn72 hn73 hn74]
            show v0 = (op (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (op v0 (op (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))))
            have hn75 : ¬ c1 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))) := by
              intro h
              obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn76 : ¬ c2 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))) := by
              intro h
              obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn77 : ¬ c3 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))) := by
              intro h
              obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn78 : ¬ c4 (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))) := by
              intro h
              obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn75 hn76 hn77 hn78]
            show v0 = (op (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (op v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))))
            have hn79 : ¬ c1 v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))))) := by
              intro h
              obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn80 : ¬ c2 v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))))) := by
              intro h
              obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn81 : ¬ c3 v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))))) := by
              intro h
              obtain ⟨p1342, p1343, p1344, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn82 : ¬ c4 v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))))) := by
              intro h
              obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn79 hn80 hn81 hn82]
            show v0 = (op (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))))
            have hn83 : ¬ c1 (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))) := by
              intro h
              obtain ⟨p1349, p1350, p1351, p1352, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn84 : ¬ c2 (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))) := by
              intro h
              obtain ⟨p1353, p1354, p1355, p1356, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy85 : c3 (node (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) p1003) p1003) (node v0 (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271)))))) (node p1003 (node (node p1270 (node p1271 (node p1271 p1271))) (node (node p1270 (node p1271 (node p1271 p1271))) (node p1270 (node p1271 (node p1271 p1271))))))))) := c3_intro p1003 (node p1270 (node p1271 (node p1271 p1271))) v0
            rw [op_c3 hn83 hn84 hy85]
            show v0 = v0
            rfl
          · rw [op_free hm6 hm26 hm46 hm66]
            show v0 = (op (op (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
            have hn86 : ¬ c1 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn87 : ¬ c2 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1364, p1365, p1366, p1367, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn88 : ¬ c3 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1368, p1369, p1370, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn89 : ¬ c4 (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn86 hn87 hn88 hn89]
            show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (op (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
            have hn90 : ¬ c1 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
              intro h
              obtain ⟨p1375, p1376, p1377, p1378, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn91 : ¬ c2 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
              intro h
              obtain ⟨p1379, p1380, p1381, p1382, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn92 : ¬ c3 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
              intro h
              obtain ⟨p1383, p1384, p1385, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn93 : ¬ c4 (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))) := by
              intro h
              obtain ⟨p1386, p1387, p1388, p1389, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn90 hn91 hn92 hn93]
            show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (op (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
            have hn94 : ¬ c1 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1390, p1391, p1392, p1393, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn95 : ¬ c2 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn96 : ¬ c3 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1398, p1399, p1400, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn97 : ¬ c4 (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))) := by
              intro h
              obtain ⟨p1401, p1402, p1403, p1404, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn94 hn95 hn96 hn97]
            show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (op v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
            have hn98 : ¬ c1 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
              intro h
              obtain ⟨p1405, p1406, p1407, p1408, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn99 : ¬ c2 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
              intro h
              obtain ⟨p1409, p1410, p1411, p1412, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn100 : ¬ c3 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
              intro h
              obtain ⟨p1413, p1414, p1415, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn101 : ¬ c4 v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000))))) := by
              intro h
              obtain ⟨p1416, p1417, p1418, p1419, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn98 hn99 hn100 hn101]
            show v0 = (op (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))))
            have hn102 : ¬ c1 (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))) := by
              intro h
              obtain ⟨p1420, p1421, p1422, p1423, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy103 : c2 (node (node (node p1003 (node p1000 (node p1000 p1000))) p1003) (node v3 (node p1003 (node p1000 (node p1000 p1000))))) (node v0 (node (node p1003 (node p1000 (node p1000 p1000))) (node (node p1003 (node p1000 (node p1000 p1000))) (node p1003 (node p1000 (node p1000 p1000)))))) := c2_intro p1003 p1000 v3 v0
            rw [op_c2 hn102 hy103]
            show v0 = v0
            rfl
  · by_cases hm104 : c2 v2 v1
    · obtain ⟨p1428, p1429, p1430, p1431, ea104, eb104⟩ := c2_elim hm104
      have e104_0 : (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) = v1 := by grind
      subst e104_0
      have e104_1 : (node (node (node p1428 (node p1429 (node p1429 p1429))) p1428) (node p1430 (node p1428 (node p1429 (node p1429 p1429))))) = v2 := by grind
      subst e104_1
      rw [op_c2 hm1 hm104]
      show v0 = (op (op (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (op v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
      have hn105 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431 := by
        intro h
        obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn106 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431 := by
        intro h
        obtain ⟨p1444, p1445, p1446, p1447, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn107 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431 := by
        intro h
        obtain ⟨p1448, p1449, p1450, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn108 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431 := by
        intro h
        obtain ⟨p1451, p1452, p1453, p1454, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn105 hn106 hn107 hn108]
      show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (op v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
      by_cases hm109 : c1 v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))
      · obtain ⟨p1455, p1456, p1457, p1458, ea109, eb109⟩ := c1_elim hm109
        have e109_0 : (node (node (node p1428 (node p1429 (node p1429 p1429))) (node p1456 (node p1428 (node p1429 (node p1429 p1429))))) (node p1457 (node p1428 (node p1429 (node p1429 p1429))))) = v3 := by grind
        subst e109_0
        have e109_1 : (node p1428 (node p1429 (node p1429 p1429))) = p1455 := by grind
        subst e109_1
        have e109_2 : p1431 = p1458 := by grind
        subst e109_2
        rw [op_c1 hm109]
        show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
        have hn110 : ¬ c1 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
          intro h
          obtain ⟨p1467, p1468, p1469, p1470, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn111 : ¬ c2 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
          intro h
          obtain ⟨p1471, p1472, p1473, p1474, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn112 : ¬ c3 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
          intro h
          obtain ⟨p1475, p1476, p1477, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn113 : ¬ c4 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
          intro h
          obtain ⟨p1478, p1479, p1480, p1481, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn110 hn111 hn112 hn113]
        show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
        have hn114 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
          intro h
          obtain ⟨p1482, p1483, p1484, p1485, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn115 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
          intro h
          obtain ⟨p1486, p1487, p1488, p1489, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn116 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
          intro h
          obtain ⟨p1490, p1491, p1492, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn117 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
          intro h
          obtain ⟨p1493, p1494, p1495, p1496, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn114 hn115 hn116 hn117]
        show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
        have hn118 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
          intro h
          obtain ⟨p1497, p1498, p1499, p1500, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn119 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
          intro h
          obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn120 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
          intro h
          obtain ⟨p1505, p1506, p1507, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn121 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
          intro h
          obtain ⟨p1508, p1509, p1510, p1511, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn118 hn119 hn120 hn121]
        show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
        have hn122 : ¬ c1 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
          intro h
          obtain ⟨p1512, p1513, p1514, p1515, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn123 : ¬ c2 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
          intro h
          obtain ⟨p1516, p1517, p1518, p1519, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn124 : ¬ c3 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
          intro h
          obtain ⟨p1520, p1521, p1522, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn125 : ¬ c4 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
          intro h
          obtain ⟨p1523, p1524, p1525, p1526, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn122 hn123 hn124 hn125]
        show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
        have hn126 : ¬ c1 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
          intro h
          obtain ⟨p1527, p1528, p1529, p1530, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn127 : ¬ c2 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
          intro h
          obtain ⟨p1531, p1532, p1533, p1534, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy128 : c3 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := c3_intro p1431 (node p1428 (node p1429 (node p1429 p1429))) v0
        rw [op_c3 hn126 hn127 hy128]
        show v0 = v0
        rfl
      · by_cases hm129 : c2 v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))
        · obtain ⟨p1538, p1539, p1540, p1541, ea129, eb129⟩ := c2_elim hm129
          have e129_0 : (node (node (node p1428 (node p1429 (node p1429 p1429))) p1428) (node p1540 (node p1428 (node p1429 (node p1429 p1429))))) = v3 := by grind
          subst e129_0
          have e129_1 : p1428 = p1538 := by grind
          subst e129_1
          have e129_2 : p1429 = p1539 := by grind
          subst e129_2
          have e129_3 : p1431 = p1541 := by grind
          subst e129_3
          rw [op_c2 hm109 hm129]
          show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
          have hn130 : ¬ c1 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
            intro h
            obtain ⟨p1554, p1555, p1556, p1557, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn131 : ¬ c2 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
            intro h
            obtain ⟨p1558, p1559, p1560, p1561, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn132 : ¬ c3 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
            intro h
            obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn133 : ¬ c4 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
            intro h
            obtain ⟨p1565, p1566, p1567, p1568, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn130 hn131 hn132 hn133]
          show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
          have hn134 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
            intro h
            obtain ⟨p1569, p1570, p1571, p1572, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn135 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
            intro h
            obtain ⟨p1573, p1574, p1575, p1576, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn136 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
            intro h
            obtain ⟨p1577, p1578, p1579, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn137 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
            intro h
            obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn134 hn135 hn136 hn137]
          show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
          have hn138 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
            intro h
            obtain ⟨p1584, p1585, p1586, p1587, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn139 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
            intro h
            obtain ⟨p1588, p1589, p1590, p1591, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn140 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
            intro h
            obtain ⟨p1592, p1593, p1594, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn141 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
            intro h
            obtain ⟨p1595, p1596, p1597, p1598, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn138 hn139 hn140 hn141]
          show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
          have hn142 : ¬ c1 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
            intro h
            obtain ⟨p1599, p1600, p1601, p1602, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn143 : ¬ c2 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
            intro h
            obtain ⟨p1603, p1604, p1605, p1606, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn144 : ¬ c3 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
            intro h
            obtain ⟨p1607, p1608, p1609, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn145 : ¬ c4 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
            intro h
            obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn142 hn143 hn144 hn145]
          show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
          have hn146 : ¬ c1 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
            intro h
            obtain ⟨p1614, p1615, p1616, p1617, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn147 : ¬ c2 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy148 : c3 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := c3_intro p1431 (node p1428 (node p1429 (node p1429 p1429))) v0
          rw [op_c3 hn146 hn147 hy148]
          show v0 = v0
          rfl
        · by_cases hm149 : c3 v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))
          · obtain ⟨p1625, p1626, p1627, ea149, eb149⟩ := c3_elim hm149
            have e149_0 : (node (node (node p1428 (node p1429 (node p1429 p1429))) p1428) p1428) = v3 := by grind
            subst e149_0
            have e149_1 : p1428 = p1625 := by grind
            subst e149_1
            have e149_2 : p1429 = p1626 := by grind
            subst e149_2
            have e149_3 : p1431 = p1627 := by grind
            subst e149_3
            rw [op_c3 hm109 hm129 hm149]
            show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
            have hn150 : ¬ c1 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
              intro h
              obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn151 : ¬ c2 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
              intro h
              obtain ⟨p1647, p1648, p1649, p1650, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn152 : ¬ c3 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
              intro h
              obtain ⟨p1651, p1652, p1653, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn153 : ¬ c4 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
              intro h
              obtain ⟨p1654, p1655, p1656, p1657, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn150 hn151 hn152 hn153]
            show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
            have hn154 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
              intro h
              obtain ⟨p1658, p1659, p1660, p1661, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn155 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
              intro h
              obtain ⟨p1662, p1663, p1664, p1665, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn156 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
              intro h
              obtain ⟨p1666, p1667, p1668, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn157 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
              intro h
              obtain ⟨p1669, p1670, p1671, p1672, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn154 hn155 hn156 hn157]
            show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
            have hn158 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
              intro h
              obtain ⟨p1673, p1674, p1675, p1676, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn159 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
              intro h
              obtain ⟨p1677, p1678, p1679, p1680, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn160 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
              intro h
              obtain ⟨p1681, p1682, p1683, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn161 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
              intro h
              obtain ⟨p1684, p1685, p1686, p1687, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn158 hn159 hn160 hn161]
            show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
            have hn162 : ¬ c1 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
              intro h
              obtain ⟨p1688, p1689, p1690, p1691, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn163 : ¬ c2 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
              intro h
              obtain ⟨p1692, p1693, p1694, p1695, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn164 : ¬ c3 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
              intro h
              obtain ⟨p1696, p1697, p1698, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn165 : ¬ c4 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
              intro h
              obtain ⟨p1699, p1700, p1701, p1702, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn162 hn163 hn164 hn165]
            show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
            have hn166 : ¬ c1 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
              intro h
              obtain ⟨p1703, p1704, p1705, p1706, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn167 : ¬ c2 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
              intro h
              obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy168 : c3 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := c3_intro p1431 (node p1428 (node p1429 (node p1429 p1429))) v0
            rw [op_c3 hn166 hn167 hy168]
            show v0 = v0
            rfl
          · by_cases hm169 : c4 v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))
            · obtain ⟨p1714, p1715, p1716, p1717, ea169, eb169⟩ := c4_elim hm169
              have e169_0 : (node (node (node p1428 (node p1429 (node p1429 p1429))) (node p1716 (node p1428 (node p1429 (node p1429 p1429))))) p1428) = v3 := by grind
              subst e169_0
              have e169_1 : p1428 = p1714 := by grind
              subst e169_1
              have e169_2 : p1429 = p1715 := by grind
              subst e169_2
              have e169_3 : p1431 = p1717 := by grind
              subst e169_3
              rw [op_c4 hm109 hm129 hm149 hm169]
              show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn170 : ¬ c1 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
                intro h
                obtain ⟨p1737, p1738, p1739, p1740, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn171 : ¬ c2 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
                intro h
                obtain ⟨p1741, p1742, p1743, p1744, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn172 : ¬ c3 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
                intro h
                obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn173 : ¬ c4 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431 := by
                intro h
                obtain ⟨p1748, p1749, p1750, p1751, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn170 hn171 hn172 hn173]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn174 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1752, p1753, p1754, p1755, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn175 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1756, p1757, p1758, p1759, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn176 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn177 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn174 hn175 hn176 hn177]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn178 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1767, p1768, p1769, p1770, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn179 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1771, p1772, p1773, p1774, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn180 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1775, p1776, p1777, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn181 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1778, p1779, p1780, p1781, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn178 hn179 hn180 hn181]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (op v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn182 : ¬ c1 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1782, p1783, p1784, p1785, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn183 : ¬ c2 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1786, p1787, p1788, p1789, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn184 : ¬ c3 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1790, p1791, p1792, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn185 : ¬ c4 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn182 hn183 hn184 hn185]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn186 : ¬ c1 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
                intro h
                obtain ⟨p1797, p1798, p1799, p1800, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn187 : ¬ c2 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
                intro h
                obtain ⟨p1801, p1802, p1803, p1804, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy188 : c3 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) p1431) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := c3_intro p1431 (node p1428 (node p1429 (node p1429 p1429))) v0
              rw [op_c3 hn186 hn187 hy188]
              show v0 = v0
              rfl
            · rw [op_free hm109 hm129 hm149 hm169]
              show v0 = (op (op (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn189 : ¬ c1 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1808, p1809, p1810, p1811, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn190 : ¬ c2 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1812, p1813, p1814, p1815, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn191 : ¬ c3 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1816, p1817, p1818, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn192 : ¬ c4 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1819, p1820, p1821, p1822, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn189 hn190 hn191 hn192]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn193 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1823, p1824, p1825, p1826, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn194 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1827, p1828, p1829, p1830, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn195 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn196 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) := by
                intro h
                obtain ⟨p1834, p1835, p1836, p1837, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn193 hn194 hn195 hn196]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (op (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn197 : ¬ c1 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1838, p1839, p1840, p1841, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn198 : ¬ c2 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1842, p1843, p1844, p1845, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn199 : ¬ c3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1846, p1847, p1848, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn200 : ¬ c4 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))) := by
                intro h
                obtain ⟨p1849, p1850, p1851, p1852, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn197 hn198 hn199 hn200]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (op v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn201 : ¬ c1 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1853, p1854, p1855, p1856, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn202 : ¬ c2 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1857, p1858, p1859, p1860, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn203 : ¬ c3 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1861, p1862, p1863, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn204 : ¬ c4 v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) := by
                intro h
                obtain ⟨p1864, p1865, p1866, p1867, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn201 hn202 hn203 hn204]
              show v0 = (op (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))))
              have hn205 : ¬ c1 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := by
                intro h
                obtain ⟨p1868, p1869, p1870, p1871, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy206 : c2 (node (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) p1431) (node v3 (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))))) (node v0 (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429)))))) (node p1431 (node (node p1428 (node p1429 (node p1429 p1429))) (node (node p1428 (node p1429 (node p1429 p1429))) (node p1428 (node p1429 (node p1429 p1429))))))))) := c2_intro p1431 (node p1428 (node p1429 (node p1429 p1429))) v3 v0
              rw [op_c2 hn205 hy206]
              show v0 = v0
              rfl
    · by_cases hm207 : c3 v2 v1
      · obtain ⟨p1876, p1877, p1878, ea207, eb207⟩ := c3_elim hm207
        have e207_0 : (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) = v1 := by grind
        subst e207_0
        have e207_1 : (node (node (node p1876 (node p1877 (node p1877 p1877))) p1876) p1876) = v2 := by grind
        subst e207_1
        rw [op_c3 hm1 hm104 hm207]
        show v0 = (op (op (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (op v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
        have hn208 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878 := by
          intro h
          obtain ⟨p1890, p1891, p1892, p1893, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn209 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878 := by
          intro h
          obtain ⟨p1894, p1895, p1896, p1897, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn210 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878 := by
          intro h
          obtain ⟨p1898, p1899, p1900, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn211 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878 := by
          intro h
          obtain ⟨p1901, p1902, p1903, p1904, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn208 hn209 hn210 hn211]
        show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (op v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
        by_cases hm212 : c1 v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))
        · obtain ⟨p1905, p1906, p1907, p1908, ea212, eb212⟩ := c1_elim hm212
          have e212_0 : (node (node (node p1876 (node p1877 (node p1877 p1877))) (node p1906 (node p1876 (node p1877 (node p1877 p1877))))) (node p1907 (node p1876 (node p1877 (node p1877 p1877))))) = v3 := by grind
          subst e212_0
          have e212_1 : (node p1876 (node p1877 (node p1877 p1877))) = p1905 := by grind
          subst e212_1
          have e212_2 : p1878 = p1908 := by grind
          subst e212_2
          rw [op_c1 hm212]
          show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
          have hn213 : ¬ c1 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
            intro h
            obtain ⟨p1921, p1922, p1923, p1924, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn214 : ¬ c2 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
            intro h
            obtain ⟨p1925, p1926, p1927, p1928, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn215 : ¬ c3 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
            intro h
            obtain ⟨p1929, p1930, p1931, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn216 : ¬ c4 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
            intro h
            obtain ⟨p1932, p1933, p1934, p1935, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn213 hn214 hn215 hn216]
          show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
          have hn217 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
            intro h
            obtain ⟨p1936, p1937, p1938, p1939, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn218 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
            intro h
            obtain ⟨p1940, p1941, p1942, p1943, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn219 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
            intro h
            obtain ⟨p1944, p1945, p1946, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn220 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
            intro h
            obtain ⟨p1947, p1948, p1949, p1950, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn217 hn218 hn219 hn220]
          show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
          have hn221 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
            intro h
            obtain ⟨p1951, p1952, p1953, p1954, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn222 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
            intro h
            obtain ⟨p1955, p1956, p1957, p1958, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn223 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
            intro h
            obtain ⟨p1959, p1960, p1961, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn224 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
            intro h
            obtain ⟨p1962, p1963, p1964, p1965, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn221 hn222 hn223 hn224]
          show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
          have hn225 : ¬ c1 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
            intro h
            obtain ⟨p1966, p1967, p1968, p1969, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn226 : ¬ c2 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
            intro h
            obtain ⟨p1970, p1971, p1972, p1973, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn227 : ¬ c3 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
            intro h
            obtain ⟨p1974, p1975, p1976, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn228 : ¬ c4 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
            intro h
            obtain ⟨p1977, p1978, p1979, p1980, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn225 hn226 hn227 hn228]
          show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
          have hn229 : ¬ c1 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
            intro h
            obtain ⟨p1981, p1982, p1983, p1984, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn230 : ¬ c2 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
            intro h
            obtain ⟨p1985, p1986, p1987, p1988, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy231 : c3 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := c3_intro p1878 (node p1876 (node p1877 (node p1877 p1877))) v0
          rw [op_c3 hn229 hn230 hy231]
          show v0 = v0
          rfl
        · by_cases hm232 : c2 v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))
          · obtain ⟨p1992, p1993, p1994, p1995, ea232, eb232⟩ := c2_elim hm232
            have e232_0 : (node (node (node p1876 (node p1877 (node p1877 p1877))) p1876) (node p1994 (node p1876 (node p1877 (node p1877 p1877))))) = v3 := by grind
            subst e232_0
            have e232_1 : p1876 = p1992 := by grind
            subst e232_1
            have e232_2 : p1877 = p1993 := by grind
            subst e232_2
            have e232_3 : p1878 = p1995 := by grind
            subst e232_3
            rw [op_c2 hm212 hm232]
            show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
            have hn233 : ¬ c1 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
              intro h
              obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn234 : ¬ c2 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
              intro h
              obtain ⟨p2016, p2017, p2018, p2019, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn235 : ¬ c3 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
              intro h
              obtain ⟨p2020, p2021, p2022, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn236 : ¬ c4 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
              intro h
              obtain ⟨p2023, p2024, p2025, p2026, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn233 hn234 hn235 hn236]
            show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
            have hn237 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
              intro h
              obtain ⟨p2027, p2028, p2029, p2030, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn238 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
              intro h
              obtain ⟨p2031, p2032, p2033, p2034, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn239 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
              intro h
              obtain ⟨p2035, p2036, p2037, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn240 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
              intro h
              obtain ⟨p2038, p2039, p2040, p2041, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn237 hn238 hn239 hn240]
            show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
            have hn241 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
              intro h
              obtain ⟨p2042, p2043, p2044, p2045, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn242 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
              intro h
              obtain ⟨p2046, p2047, p2048, p2049, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn243 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
              intro h
              obtain ⟨p2050, p2051, p2052, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn244 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
              intro h
              obtain ⟨p2053, p2054, p2055, p2056, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn241 hn242 hn243 hn244]
            show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
            have hn245 : ¬ c1 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
              intro h
              obtain ⟨p2057, p2058, p2059, p2060, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn246 : ¬ c2 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
              intro h
              obtain ⟨p2061, p2062, p2063, p2064, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn247 : ¬ c3 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
              intro h
              obtain ⟨p2065, p2066, p2067, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn248 : ¬ c4 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
              intro h
              obtain ⟨p2068, p2069, p2070, p2071, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn245 hn246 hn247 hn248]
            show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
            have hn249 : ¬ c1 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
              intro h
              obtain ⟨p2072, p2073, p2074, p2075, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn250 : ¬ c2 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
              intro h
              obtain ⟨p2076, p2077, p2078, p2079, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy251 : c3 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := c3_intro p1878 (node p1876 (node p1877 (node p1877 p1877))) v0
            rw [op_c3 hn249 hn250 hy251]
            show v0 = v0
            rfl
          · by_cases hm252 : c3 v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))
            · obtain ⟨p2083, p2084, p2085, ea252, eb252⟩ := c3_elim hm252
              have e252_0 : (node (node (node p1876 (node p1877 (node p1877 p1877))) p1876) p1876) = v3 := by grind
              subst e252_0
              have e252_1 : p1876 = p2083 := by grind
              subst e252_1
              have e252_2 : p1877 = p2084 := by grind
              subst e252_2
              have e252_3 : p1878 = p2085 := by grind
              subst e252_3
              rw [op_c3 hm212 hm232 hm252]
              show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
              have hn253 : ¬ c1 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                intro h
                obtain ⟨p2105, p2106, p2107, p2108, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn254 : ¬ c2 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                intro h
                obtain ⟨p2109, p2110, p2111, p2112, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn255 : ¬ c3 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                intro h
                obtain ⟨p2113, p2114, p2115, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn256 : ¬ c4 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                intro h
                obtain ⟨p2116, p2117, p2118, p2119, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn253 hn254 hn255 hn256]
              show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
              have hn257 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                intro h
                obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn258 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                intro h
                obtain ⟨p2124, p2125, p2126, p2127, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn259 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                intro h
                obtain ⟨p2128, p2129, p2130, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn260 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                intro h
                obtain ⟨p2131, p2132, p2133, p2134, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn257 hn258 hn259 hn260]
              show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
              have hn261 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                intro h
                obtain ⟨p2135, p2136, p2137, p2138, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn262 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                intro h
                obtain ⟨p2139, p2140, p2141, p2142, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn263 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                intro h
                obtain ⟨p2143, p2144, p2145, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn264 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                intro h
                obtain ⟨p2146, p2147, p2148, p2149, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn261 hn262 hn263 hn264]
              show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
              have hn265 : ¬ c1 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                intro h
                obtain ⟨p2150, p2151, p2152, p2153, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn266 : ¬ c2 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                intro h
                obtain ⟨p2154, p2155, p2156, p2157, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn267 : ¬ c3 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                intro h
                obtain ⟨p2158, p2159, p2160, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn268 : ¬ c4 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                intro h
                obtain ⟨p2161, p2162, p2163, p2164, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn265 hn266 hn267 hn268]
              show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
              have hn269 : ¬ c1 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
                intro h
                obtain ⟨p2165, p2166, p2167, p2168, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn270 : ¬ c2 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
                intro h
                obtain ⟨p2169, p2170, p2171, p2172, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy271 : c3 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := c3_intro p1878 (node p1876 (node p1877 (node p1877 p1877))) v0
              rw [op_c3 hn269 hn270 hy271]
              show v0 = v0
              rfl
            · by_cases hm272 : c4 v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))
              · obtain ⟨p2176, p2177, p2178, p2179, ea272, eb272⟩ := c4_elim hm272
                have e272_0 : (node (node (node p1876 (node p1877 (node p1877 p1877))) (node p2178 (node p1876 (node p1877 (node p1877 p1877))))) p1876) = v3 := by grind
                subst e272_0
                have e272_1 : p1876 = p2176 := by grind
                subst e272_1
                have e272_2 : p1877 = p2177 := by grind
                subst e272_2
                have e272_3 : p1878 = p2179 := by grind
                subst e272_3
                rw [op_c4 hm212 hm232 hm252 hm272]
                show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn273 : ¬ c1 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                  intro h
                  obtain ⟨p2203, p2204, p2205, p2206, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn274 : ¬ c2 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                  intro h
                  obtain ⟨p2207, p2208, p2209, p2210, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn275 : ¬ c3 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                  intro h
                  obtain ⟨p2211, p2212, p2213, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn276 : ¬ c4 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878 := by
                  intro h
                  obtain ⟨p2214, p2215, p2216, p2217, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn273 hn274 hn275 hn276]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn277 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2218, p2219, p2220, p2221, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn278 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2222, p2223, p2224, p2225, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn279 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2226, p2227, p2228, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn280 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2229, p2230, p2231, p2232, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn277 hn278 hn279 hn280]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn281 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2233, p2234, p2235, p2236, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn282 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2237, p2238, p2239, p2240, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn283 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2241, p2242, p2243, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn284 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2244, p2245, p2246, p2247, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn281 hn282 hn283 hn284]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (op v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn285 : ¬ c1 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2248, p2249, p2250, p2251, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn286 : ¬ c2 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2252, p2253, p2254, p2255, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn287 : ¬ c3 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2256, p2257, p2258, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn288 : ¬ c4 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2259, p2260, p2261, p2262, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn285 hn286 hn287 hn288]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn289 : ¬ c1 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
                  intro h
                  obtain ⟨p2263, p2264, p2265, p2266, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn290 : ¬ c2 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
                  intro h
                  obtain ⟨p2267, p2268, p2269, p2270, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy291 : c3 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) p1878) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := c3_intro p1878 (node p1876 (node p1877 (node p1877 p1877))) v0
                rw [op_c3 hn289 hn290 hy291]
                show v0 = v0
                rfl
              · rw [op_free hm212 hm232 hm252 hm272]
                show v0 = (op (op (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn292 : ¬ c1 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2274, p2275, p2276, p2277, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn293 : ¬ c2 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2278, p2279, p2280, p2281, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn294 : ¬ c3 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2282, p2283, p2284, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn295 : ¬ c4 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2285, p2286, p2287, p2288, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn292 hn293 hn294 hn295]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn296 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2289, p2290, p2291, p2292, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn297 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2293, p2294, p2295, p2296, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn298 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2297, p2298, p2299, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn299 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) := by
                  intro h
                  obtain ⟨p2300, p2301, p2302, p2303, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn296 hn297 hn298 hn299]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (op (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn300 : ¬ c1 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2304, p2305, p2306, p2307, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn301 : ¬ c2 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2308, p2309, p2310, p2311, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn302 : ¬ c3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2312, p2313, p2314, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn303 : ¬ c4 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))) := by
                  intro h
                  obtain ⟨p2315, p2316, p2317, p2318, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn300 hn301 hn302 hn303]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (op v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn304 : ¬ c1 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2319, p2320, p2321, p2322, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn305 : ¬ c2 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2323, p2324, p2325, p2326, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn306 : ¬ c3 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2327, p2328, p2329, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn307 : ¬ c4 v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) := by
                  intro h
                  obtain ⟨p2330, p2331, p2332, p2333, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn304 hn305 hn306 hn307]
                show v0 = (op (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))))
                have hn308 : ¬ c1 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := by
                  intro h
                  obtain ⟨p2334, p2335, p2336, p2337, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy309 : c2 (node (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) p1878) (node v3 (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))))) (node v0 (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877)))))) (node p1878 (node (node p1876 (node p1877 (node p1877 p1877))) (node (node p1876 (node p1877 (node p1877 p1877))) (node p1876 (node p1877 (node p1877 p1877))))))))) := c2_intro p1878 (node p1876 (node p1877 (node p1877 p1877))) v3 v0
                rw [op_c2 hn308 hy309]
                show v0 = v0
                rfl
      · by_cases hm310 : c4 v2 v1
        · obtain ⟨p2342, p2343, p2344, p2345, ea310, eb310⟩ := c4_elim hm310
          have e310_0 : (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) = v1 := by grind
          subst e310_0
          have e310_1 : (node (node (node p2342 (node p2343 (node p2343 p2343))) (node p2344 (node p2342 (node p2343 (node p2343 p2343))))) p2342) = v2 := by grind
          subst e310_1
          rw [op_c4 hm1 hm104 hm207 hm310]
          show v0 = (op (op (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (op v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
          have hn311 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345 := by
            intro h
            obtain ⟨p2361, p2362, p2363, p2364, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn312 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345 := by
            intro h
            obtain ⟨p2365, p2366, p2367, p2368, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn313 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345 := by
            intro h
            obtain ⟨p2369, p2370, p2371, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn314 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345 := by
            intro h
            obtain ⟨p2372, p2373, p2374, p2375, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn311 hn312 hn313 hn314]
          show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (op v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
          by_cases hm315 : c1 v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))
          · obtain ⟨p2376, p2377, p2378, p2379, ea315, eb315⟩ := c1_elim hm315
            have e315_0 : (node (node (node p2342 (node p2343 (node p2343 p2343))) (node p2377 (node p2342 (node p2343 (node p2343 p2343))))) (node p2378 (node p2342 (node p2343 (node p2343 p2343))))) = v3 := by grind
            subst e315_0
            have e315_1 : (node p2342 (node p2343 (node p2343 p2343))) = p2376 := by grind
            subst e315_1
            have e315_2 : p2345 = p2379 := by grind
            subst e315_2
            rw [op_c1 hm315]
            show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
            have hn316 : ¬ c1 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
              intro h
              obtain ⟨p2395, p2396, p2397, p2398, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn317 : ¬ c2 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
              intro h
              obtain ⟨p2399, p2400, p2401, p2402, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn318 : ¬ c3 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
              intro h
              obtain ⟨p2403, p2404, p2405, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn319 : ¬ c4 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
              intro h
              obtain ⟨p2406, p2407, p2408, p2409, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn316 hn317 hn318 hn319]
            show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
            have hn320 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
              intro h
              obtain ⟨p2410, p2411, p2412, p2413, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn321 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
              intro h
              obtain ⟨p2414, p2415, p2416, p2417, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn322 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
              intro h
              obtain ⟨p2418, p2419, p2420, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn323 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
              intro h
              obtain ⟨p2421, p2422, p2423, p2424, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn320 hn321 hn322 hn323]
            show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
            have hn324 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
              intro h
              obtain ⟨p2425, p2426, p2427, p2428, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn325 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
              intro h
              obtain ⟨p2429, p2430, p2431, p2432, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn326 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
              intro h
              obtain ⟨p2433, p2434, p2435, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn327 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
              intro h
              obtain ⟨p2436, p2437, p2438, p2439, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn324 hn325 hn326 hn327]
            show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
            have hn328 : ¬ c1 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
              intro h
              obtain ⟨p2440, p2441, p2442, p2443, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn329 : ¬ c2 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
              intro h
              obtain ⟨p2444, p2445, p2446, p2447, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn330 : ¬ c3 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
              intro h
              obtain ⟨p2448, p2449, p2450, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn331 : ¬ c4 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
              intro h
              obtain ⟨p2451, p2452, p2453, p2454, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn328 hn329 hn330 hn331]
            show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
            have hn332 : ¬ c1 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
              intro h
              obtain ⟨p2455, p2456, p2457, p2458, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn333 : ¬ c2 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
              intro h
              obtain ⟨p2459, p2460, p2461, p2462, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy334 : c3 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := c3_intro p2345 (node p2342 (node p2343 (node p2343 p2343))) v0
            rw [op_c3 hn332 hn333 hy334]
            show v0 = v0
            rfl
          · by_cases hm335 : c2 v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))
            · obtain ⟨p2466, p2467, p2468, p2469, ea335, eb335⟩ := c2_elim hm335
              have e335_0 : (node (node (node p2342 (node p2343 (node p2343 p2343))) p2342) (node p2468 (node p2342 (node p2343 (node p2343 p2343))))) = v3 := by grind
              subst e335_0
              have e335_1 : p2342 = p2466 := by grind
              subst e335_1
              have e335_2 : p2343 = p2467 := by grind
              subst e335_2
              have e335_3 : p2345 = p2469 := by grind
              subst e335_3
              rw [op_c2 hm315 hm335]
              show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
              have hn336 : ¬ c1 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                intro h
                obtain ⟨p2489, p2490, p2491, p2492, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn337 : ¬ c2 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                intro h
                obtain ⟨p2493, p2494, p2495, p2496, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn338 : ¬ c3 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                intro h
                obtain ⟨p2497, p2498, p2499, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn339 : ¬ c4 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                intro h
                obtain ⟨p2500, p2501, p2502, p2503, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn336 hn337 hn338 hn339]
              show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
              have hn340 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                intro h
                obtain ⟨p2504, p2505, p2506, p2507, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn341 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                intro h
                obtain ⟨p2508, p2509, p2510, p2511, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn342 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                intro h
                obtain ⟨p2512, p2513, p2514, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn343 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                intro h
                obtain ⟨p2515, p2516, p2517, p2518, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn340 hn341 hn342 hn343]
              show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
              have hn344 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                intro h
                obtain ⟨p2519, p2520, p2521, p2522, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn345 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                intro h
                obtain ⟨p2523, p2524, p2525, p2526, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn346 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                intro h
                obtain ⟨p2527, p2528, p2529, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn347 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                intro h
                obtain ⟨p2530, p2531, p2532, p2533, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn344 hn345 hn346 hn347]
              show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
              have hn348 : ¬ c1 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                intro h
                obtain ⟨p2534, p2535, p2536, p2537, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn349 : ¬ c2 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                intro h
                obtain ⟨p2538, p2539, p2540, p2541, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn350 : ¬ c3 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                intro h
                obtain ⟨p2542, p2543, p2544, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn351 : ¬ c4 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                intro h
                obtain ⟨p2545, p2546, p2547, p2548, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn348 hn349 hn350 hn351]
              show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
              have hn352 : ¬ c1 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                intro h
                obtain ⟨p2549, p2550, p2551, p2552, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn353 : ¬ c2 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                intro h
                obtain ⟨p2553, p2554, p2555, p2556, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy354 : c3 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := c3_intro p2345 (node p2342 (node p2343 (node p2343 p2343))) v0
              rw [op_c3 hn352 hn353 hy354]
              show v0 = v0
              rfl
            · by_cases hm355 : c3 v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))
              · obtain ⟨p2560, p2561, p2562, ea355, eb355⟩ := c3_elim hm355
                have e355_0 : (node (node (node p2342 (node p2343 (node p2343 p2343))) p2342) p2342) = v3 := by grind
                subst e355_0
                have e355_1 : p2342 = p2560 := by grind
                subst e355_1
                have e355_2 : p2343 = p2561 := by grind
                subst e355_2
                have e355_3 : p2345 = p2562 := by grind
                subst e355_3
                rw [op_c3 hm315 hm335 hm355]
                show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                have hn356 : ¬ c1 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                  intro h
                  obtain ⟨p2585, p2586, p2587, p2588, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn357 : ¬ c2 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                  intro h
                  obtain ⟨p2589, p2590, p2591, p2592, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn358 : ¬ c3 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                  intro h
                  obtain ⟨p2593, p2594, p2595, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn359 : ¬ c4 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                  intro h
                  obtain ⟨p2596, p2597, p2598, p2599, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn356 hn357 hn358 hn359]
                show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                have hn360 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                  intro h
                  obtain ⟨p2600, p2601, p2602, p2603, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn361 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                  intro h
                  obtain ⟨p2604, p2605, p2606, p2607, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn362 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                  intro h
                  obtain ⟨p2608, p2609, p2610, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn363 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                  intro h
                  obtain ⟨p2611, p2612, p2613, p2614, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn360 hn361 hn362 hn363]
                show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                have hn364 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                  intro h
                  obtain ⟨p2615, p2616, p2617, p2618, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn365 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                  intro h
                  obtain ⟨p2619, p2620, p2621, p2622, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn366 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                  intro h
                  obtain ⟨p2623, p2624, p2625, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn367 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                  intro h
                  obtain ⟨p2626, p2627, p2628, p2629, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn364 hn365 hn366 hn367]
                show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                have hn368 : ¬ c1 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                  intro h
                  obtain ⟨p2630, p2631, p2632, p2633, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn369 : ¬ c2 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                  intro h
                  obtain ⟨p2634, p2635, p2636, p2637, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn370 : ¬ c3 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                  intro h
                  obtain ⟨p2638, p2639, p2640, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn371 : ¬ c4 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                  intro h
                  obtain ⟨p2641, p2642, p2643, p2644, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn368 hn369 hn370 hn371]
                show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                have hn372 : ¬ c1 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                  intro h
                  obtain ⟨p2645, p2646, p2647, p2648, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn373 : ¬ c2 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                  intro h
                  obtain ⟨p2649, p2650, p2651, p2652, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy374 : c3 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := c3_intro p2345 (node p2342 (node p2343 (node p2343 p2343))) v0
                rw [op_c3 hn372 hn373 hy374]
                show v0 = v0
                rfl
              · by_cases hm375 : c4 v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))
                · obtain ⟨p2656, p2657, p2658, p2659, ea375, eb375⟩ := c4_elim hm375
                  have e375_0 : (node (node (node p2342 (node p2343 (node p2343 p2343))) (node p2658 (node p2342 (node p2343 (node p2343 p2343))))) p2342) = v3 := by grind
                  subst e375_0
                  have e375_1 : p2342 = p2656 := by grind
                  subst e375_1
                  have e375_2 : p2343 = p2657 := by grind
                  subst e375_2
                  have e375_3 : p2345 = p2659 := by grind
                  subst e375_3
                  rw [op_c4 hm315 hm335 hm355 hm375]
                  show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn376 : ¬ c1 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                    intro h
                    obtain ⟨p2686, p2687, p2688, p2689, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn377 : ¬ c2 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                    intro h
                    obtain ⟨p2690, p2691, p2692, p2693, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn378 : ¬ c3 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                    intro h
                    obtain ⟨p2694, p2695, p2696, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn379 : ¬ c4 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345 := by
                    intro h
                    obtain ⟨p2697, p2698, p2699, p2700, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn376 hn377 hn378 hn379]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn380 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2701, p2702, p2703, p2704, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn381 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2705, p2706, p2707, p2708, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn382 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2709, p2710, p2711, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn383 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2712, p2713, p2714, p2715, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn380 hn381 hn382 hn383]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn384 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2716, p2717, p2718, p2719, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn385 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2720, p2721, p2722, p2723, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn386 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2724, p2725, p2726, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn387 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2727, p2728, p2729, p2730, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn384 hn385 hn386 hn387]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (op v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn388 : ¬ c1 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2731, p2732, p2733, p2734, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn389 : ¬ c2 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2735, p2736, p2737, p2738, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn390 : ¬ c3 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2739, p2740, p2741, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn391 : ¬ c4 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2742, p2743, p2744, p2745, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn388 hn389 hn390 hn391]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn392 : ¬ c1 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                    intro h
                    obtain ⟨p2746, p2747, p2748, p2749, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn393 : ¬ c2 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                    intro h
                    obtain ⟨p2750, p2751, p2752, p2753, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy394 : c3 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) p2345) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := c3_intro p2345 (node p2342 (node p2343 (node p2343 p2343))) v0
                  rw [op_c3 hn392 hn393 hy394]
                  show v0 = v0
                  rfl
                · rw [op_free hm315 hm335 hm355 hm375]
                  show v0 = (op (op (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn395 : ¬ c1 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2757, p2758, p2759, p2760, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn396 : ¬ c2 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2761, p2762, p2763, p2764, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn397 : ¬ c3 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2765, p2766, p2767, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn398 : ¬ c4 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2768, p2769, p2770, p2771, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn395 hn396 hn397 hn398]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn399 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2772, p2773, p2774, p2775, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn400 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2776, p2777, p2778, p2779, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn401 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2780, p2781, p2782, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn402 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) := by
                    intro h
                    obtain ⟨p2783, p2784, p2785, p2786, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn399 hn400 hn401 hn402]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (op (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn403 : ¬ c1 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2787, p2788, p2789, p2790, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn404 : ¬ c2 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2791, p2792, p2793, p2794, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn405 : ¬ c3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2795, p2796, p2797, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn406 : ¬ c4 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))) := by
                    intro h
                    obtain ⟨p2798, p2799, p2800, p2801, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn403 hn404 hn405 hn406]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (op v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn407 : ¬ c1 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2802, p2803, p2804, p2805, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn408 : ¬ c2 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2806, p2807, p2808, p2809, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn409 : ¬ c3 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2810, p2811, p2812, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn410 : ¬ c4 v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) := by
                    intro h
                    obtain ⟨p2813, p2814, p2815, p2816, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn407 hn408 hn409 hn410]
                  show v0 = (op (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))))
                  have hn411 : ¬ c1 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := by
                    intro h
                    obtain ⟨p2817, p2818, p2819, p2820, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy412 : c2 (node (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) p2345) (node v3 (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))))) (node v0 (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343)))))) (node p2345 (node (node p2342 (node p2343 (node p2343 p2343))) (node (node p2342 (node p2343 (node p2343 p2343))) (node p2342 (node p2343 (node p2343 p2343))))))))) := c2_intro p2345 (node p2342 (node p2343 (node p2343 p2343))) v3 v0
                  rw [op_c2 hn411 hy412]
                  show v0 = v0
                  rfl
        · rw [op_free hm1 hm104 hm207 hm310]
          show v0 = (op (op (op v1 (node v2 v1)) (op v3 v1)) (op v0 (op v1 (op v1 v1))))
          have hn413 : ¬ c1 v1 (node v2 v1) := by
            intro h
            obtain ⟨p2825, p2826, p2827, p2828, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn414 : ¬ c2 v1 (node v2 v1) := by
            intro h
            obtain ⟨p2829, p2830, p2831, p2832, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn415 : ¬ c3 v1 (node v2 v1) := by
            intro h
            obtain ⟨p2833, p2834, p2835, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn416 : ¬ c4 v1 (node v2 v1) := by
            intro h
            obtain ⟨p2836, p2837, p2838, p2839, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn413 hn414 hn415 hn416]
          show v0 = (op (op (node v1 (node v2 v1)) (op v3 v1)) (op v0 (op v1 (op v1 v1))))
          by_cases hm417 : c1 v3 v1
          · obtain ⟨p2840, p2841, p2842, p2843, ea417, eb417⟩ := c1_elim hm417
            have e417_0 : (node p2843 (node p2840 (node p2840 p2840))) = v1 := by grind
            subst e417_0
            have e417_1 : (node (node p2840 (node p2841 p2840)) (node p2842 p2840)) = v3 := by grind
            subst e417_1
            rw [op_c1 hm417]
            show v0 = (op (op (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (op v0 (op (node p2843 (node p2840 (node p2840 p2840))) (op (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))))
            have hn418 : ¬ c1 (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843 := by
              intro h
              obtain ⟨p2863, p2864, p2865, p2866, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn419 : ¬ c2 (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843 := by
              intro h
              obtain ⟨p2867, p2868, p2869, p2870, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn420 : ¬ c3 (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843 := by
              intro h
              obtain ⟨p2871, p2872, p2873, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn421 : ¬ c4 (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843 := by
              intro h
              obtain ⟨p2874, p2875, p2876, p2877, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn418 hn419 hn420 hn421]
            show v0 = (op (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (op v0 (op (node p2843 (node p2840 (node p2840 p2840))) (op (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))))
            have hn422 : ¬ c1 (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))) := by
              intro h
              obtain ⟨p2878, p2879, p2880, p2881, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn423 : ¬ c2 (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))) := by
              intro h
              obtain ⟨p2882, p2883, p2884, p2885, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn424 : ¬ c3 (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))) := by
              intro h
              obtain ⟨p2886, p2887, p2888, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn425 : ¬ c4 (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))) := by
              intro h
              obtain ⟨p2889, p2890, p2891, p2892, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn422 hn423 hn424 hn425]
            show v0 = (op (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (op v0 (op (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))))
            have hn426 : ¬ c1 (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))) := by
              intro h
              obtain ⟨p2893, p2894, p2895, p2896, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn427 : ¬ c2 (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))) := by
              intro h
              obtain ⟨p2897, p2898, p2899, p2900, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn428 : ¬ c3 (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))) := by
              intro h
              obtain ⟨p2901, p2902, p2903, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn429 : ¬ c4 (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))) := by
              intro h
              obtain ⟨p2904, p2905, p2906, p2907, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn426 hn427 hn428 hn429]
            show v0 = (op (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (op v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))))
            have hn430 : ¬ c1 v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))))) := by
              intro h
              obtain ⟨p2908, p2909, p2910, p2911, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn431 : ¬ c2 v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))))) := by
              intro h
              obtain ⟨p2912, p2913, p2914, p2915, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn432 : ¬ c3 v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))))) := by
              intro h
              obtain ⟨p2916, p2917, p2918, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn433 : ¬ c4 v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840))))) := by
              intro h
              obtain ⟨p2919, p2920, p2921, p2922, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn430 hn431 hn432 hn433]
            show v0 = (op (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (node v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))))
            have hn434 : ¬ c1 (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (node v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))) := by
              intro h
              obtain ⟨p2923, p2924, p2925, p2926, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn435 : ¬ c2 (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (node v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))) := by
              intro h
              obtain ⟨p2927, p2928, p2929, p2930, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn436 : ¬ c3 (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (node v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))) := by
              intro h
              obtain ⟨p2931, p2932, p2933, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy437 : c4 (node (node (node p2843 (node p2840 (node p2840 p2840))) (node v2 (node p2843 (node p2840 (node p2840 p2840))))) p2843) (node v0 (node (node p2843 (node p2840 (node p2840 p2840))) (node (node p2843 (node p2840 (node p2840 p2840))) (node p2843 (node p2840 (node p2840 p2840)))))) := c4_intro p2843 p2840 v2 v0
            rw [op_c4 hn434 hn435 hn436 hy437]
            show v0 = v0
            rfl
          · by_cases hm438 : c2 v3 v1
            · obtain ⟨p2938, p2939, p2940, p2941, ea438, eb438⟩ := c2_elim hm438
              have e438_0 : (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) = v1 := by grind
              subst e438_0
              have e438_1 : (node (node (node p2938 (node p2939 (node p2939 p2939))) p2938) (node p2940 (node p2938 (node p2939 (node p2939 p2939))))) = v3 := by grind
              subst e438_1
              rw [op_c2 hm417 hm438]
              show v0 = (op (op (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (op v0 (op (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (op (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))))
              have hn439 : ¬ c1 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941 := by
                intro h
                obtain ⟨p2965, p2966, p2967, p2968, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn440 : ¬ c2 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941 := by
                intro h
                obtain ⟨p2969, p2970, p2971, p2972, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn441 : ¬ c3 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941 := by
                intro h
                obtain ⟨p2973, p2974, p2975, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn442 : ¬ c4 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941 := by
                intro h
                obtain ⟨p2976, p2977, p2978, p2979, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn439 hn440 hn441 hn442]
              show v0 = (op (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (op v0 (op (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (op (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))))
              have hn443 : ¬ c1 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) := by
                intro h
                obtain ⟨p2980, p2981, p2982, p2983, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn444 : ¬ c2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) := by
                intro h
                obtain ⟨p2984, p2985, p2986, p2987, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn445 : ¬ c3 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) := by
                intro h
                obtain ⟨p2988, p2989, p2990, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn446 : ¬ c4 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) := by
                intro h
                obtain ⟨p2991, p2992, p2993, p2994, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn443 hn444 hn445 hn446]
              show v0 = (op (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (op v0 (op (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))))
              have hn447 : ¬ c1 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))) := by
                intro h
                obtain ⟨p2995, p2996, p2997, p2998, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn448 : ¬ c2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))) := by
                intro h
                obtain ⟨p2999, p3000, p3001, p3002, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn449 : ¬ c3 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))) := by
                intro h
                obtain ⟨p3003, p3004, p3005, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn450 : ¬ c4 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))) := by
                intro h
                obtain ⟨p3006, p3007, p3008, p3009, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn447 hn448 hn449 hn450]
              show v0 = (op (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (op v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))))
              have hn451 : ¬ c1 v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) := by
                intro h
                obtain ⟨p3010, p3011, p3012, p3013, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn452 : ¬ c2 v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) := by
                intro h
                obtain ⟨p3014, p3015, p3016, p3017, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn453 : ¬ c3 v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) := by
                intro h
                obtain ⟨p3018, p3019, p3020, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn454 : ¬ c4 v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) := by
                intro h
                obtain ⟨p3021, p3022, p3023, p3024, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn451 hn452 hn453 hn454]
              show v0 = (op (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (node v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))))
              have hn455 : ¬ c1 (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (node v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))) := by
                intro h
                obtain ⟨p3025, p3026, p3027, p3028, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn456 : ¬ c2 (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (node v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))) := by
                intro h
                obtain ⟨p3029, p3030, p3031, p3032, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn457 : ¬ c3 (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (node v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))) := by
                intro h
                obtain ⟨p3033, p3034, p3035, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy458 : c4 (node (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node v2 (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))))) p2941) (node v0 (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939)))))) (node p2941 (node (node p2938 (node p2939 (node p2939 p2939))) (node (node p2938 (node p2939 (node p2939 p2939))) (node p2938 (node p2939 (node p2939 p2939))))))))) := c4_intro p2941 (node p2938 (node p2939 (node p2939 p2939))) v2 v0
              rw [op_c4 hn455 hn456 hn457 hy458]
              show v0 = v0
              rfl
            · by_cases hm459 : c3 v3 v1
              · obtain ⟨p3040, p3041, p3042, ea459, eb459⟩ := c3_elim hm459
                have e459_0 : (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) = v1 := by grind
                subst e459_0
                have e459_1 : (node (node (node p3040 (node p3041 (node p3041 p3041))) p3040) p3040) = v3 := by grind
                subst e459_1
                rw [op_c3 hm417 hm438 hm459]
                show v0 = (op (op (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (op v0 (op (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (op (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))))
                have hn460 : ¬ c1 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042 := by
                  intro h
                  obtain ⟨p3069, p3070, p3071, p3072, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn461 : ¬ c2 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042 := by
                  intro h
                  obtain ⟨p3073, p3074, p3075, p3076, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn462 : ¬ c3 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042 := by
                  intro h
                  obtain ⟨p3077, p3078, p3079, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn463 : ¬ c4 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042 := by
                  intro h
                  obtain ⟨p3080, p3081, p3082, p3083, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn460 hn461 hn462 hn463]
                show v0 = (op (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (op v0 (op (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (op (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))))
                have hn464 : ¬ c1 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) := by
                  intro h
                  obtain ⟨p3084, p3085, p3086, p3087, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn465 : ¬ c2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) := by
                  intro h
                  obtain ⟨p3088, p3089, p3090, p3091, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn466 : ¬ c3 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) := by
                  intro h
                  obtain ⟨p3092, p3093, p3094, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn467 : ¬ c4 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) := by
                  intro h
                  obtain ⟨p3095, p3096, p3097, p3098, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn464 hn465 hn466 hn467]
                show v0 = (op (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (op v0 (op (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))))
                have hn468 : ¬ c1 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))) := by
                  intro h
                  obtain ⟨p3099, p3100, p3101, p3102, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn469 : ¬ c2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))) := by
                  intro h
                  obtain ⟨p3103, p3104, p3105, p3106, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn470 : ¬ c3 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))) := by
                  intro h
                  obtain ⟨p3107, p3108, p3109, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn471 : ¬ c4 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))) := by
                  intro h
                  obtain ⟨p3110, p3111, p3112, p3113, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn468 hn469 hn470 hn471]
                show v0 = (op (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (op v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))))
                have hn472 : ¬ c1 v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) := by
                  intro h
                  obtain ⟨p3114, p3115, p3116, p3117, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn473 : ¬ c2 v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) := by
                  intro h
                  obtain ⟨p3118, p3119, p3120, p3121, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn474 : ¬ c3 v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) := by
                  intro h
                  obtain ⟨p3122, p3123, p3124, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn475 : ¬ c4 v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) := by
                  intro h
                  obtain ⟨p3125, p3126, p3127, p3128, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn472 hn473 hn474 hn475]
                show v0 = (op (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (node v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))))
                have hn476 : ¬ c1 (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (node v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))) := by
                  intro h
                  obtain ⟨p3129, p3130, p3131, p3132, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn477 : ¬ c2 (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (node v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))) := by
                  intro h
                  obtain ⟨p3133, p3134, p3135, p3136, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn478 : ¬ c3 (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (node v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))) := by
                  intro h
                  obtain ⟨p3137, p3138, p3139, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy479 : c4 (node (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node v2 (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))))) p3042) (node v0 (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041)))))) (node p3042 (node (node p3040 (node p3041 (node p3041 p3041))) (node (node p3040 (node p3041 (node p3041 p3041))) (node p3040 (node p3041 (node p3041 p3041))))))))) := c4_intro p3042 (node p3040 (node p3041 (node p3041 p3041))) v2 v0
                rw [op_c4 hn476 hn477 hn478 hy479]
                show v0 = v0
                rfl
              · by_cases hm480 : c4 v3 v1
                · obtain ⟨p3144, p3145, p3146, p3147, ea480, eb480⟩ := c4_elim hm480
                  have e480_0 : (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) = v1 := by grind
                  subst e480_0
                  have e480_1 : (node (node (node p3144 (node p3145 (node p3145 p3145))) (node p3146 (node p3144 (node p3145 (node p3145 p3145))))) p3144) = v3 := by grind
                  subst e480_1
                  rw [op_c4 hm417 hm438 hm459 hm480]
                  show v0 = (op (op (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (op v0 (op (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (op (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))))
                  have hn481 : ¬ c1 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147 := by
                    intro h
                    obtain ⟨p3178, p3179, p3180, p3181, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn482 : ¬ c2 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147 := by
                    intro h
                    obtain ⟨p3182, p3183, p3184, p3185, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn483 : ¬ c3 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147 := by
                    intro h
                    obtain ⟨p3186, p3187, p3188, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn484 : ¬ c4 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147 := by
                    intro h
                    obtain ⟨p3189, p3190, p3191, p3192, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn481 hn482 hn483 hn484]
                  show v0 = (op (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (op v0 (op (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (op (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))))
                  have hn485 : ¬ c1 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) := by
                    intro h
                    obtain ⟨p3193, p3194, p3195, p3196, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn486 : ¬ c2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) := by
                    intro h
                    obtain ⟨p3197, p3198, p3199, p3200, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn487 : ¬ c3 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) := by
                    intro h
                    obtain ⟨p3201, p3202, p3203, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn488 : ¬ c4 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) := by
                    intro h
                    obtain ⟨p3204, p3205, p3206, p3207, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn485 hn486 hn487 hn488]
                  show v0 = (op (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (op v0 (op (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))))
                  have hn489 : ¬ c1 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))) := by
                    intro h
                    obtain ⟨p3208, p3209, p3210, p3211, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn490 : ¬ c2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))) := by
                    intro h
                    obtain ⟨p3212, p3213, p3214, p3215, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn491 : ¬ c3 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))) := by
                    intro h
                    obtain ⟨p3216, p3217, p3218, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn492 : ¬ c4 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))) := by
                    intro h
                    obtain ⟨p3219, p3220, p3221, p3222, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn489 hn490 hn491 hn492]
                  show v0 = (op (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (op v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))))
                  have hn493 : ¬ c1 v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) := by
                    intro h
                    obtain ⟨p3223, p3224, p3225, p3226, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn494 : ¬ c2 v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) := by
                    intro h
                    obtain ⟨p3227, p3228, p3229, p3230, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn495 : ¬ c3 v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) := by
                    intro h
                    obtain ⟨p3231, p3232, p3233, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn496 : ¬ c4 v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) := by
                    intro h
                    obtain ⟨p3234, p3235, p3236, p3237, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn493 hn494 hn495 hn496]
                  show v0 = (op (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (node v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))))
                  have hn497 : ¬ c1 (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (node v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))) := by
                    intro h
                    obtain ⟨p3238, p3239, p3240, p3241, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn498 : ¬ c2 (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (node v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))) := by
                    intro h
                    obtain ⟨p3242, p3243, p3244, p3245, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn499 : ¬ c3 (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (node v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))) := by
                    intro h
                    obtain ⟨p3246, p3247, p3248, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy500 : c4 (node (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node v2 (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))))) p3147) (node v0 (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145)))))) (node p3147 (node (node p3144 (node p3145 (node p3145 p3145))) (node (node p3144 (node p3145 (node p3145 p3145))) (node p3144 (node p3145 (node p3145 p3145))))))))) := c4_intro p3147 (node p3144 (node p3145 (node p3145 p3145))) v2 v0
                  rw [op_c4 hn497 hn498 hn499 hy500]
                  show v0 = v0
                  rfl
                · rw [op_free hm417 hm438 hm459 hm480]
                  show v0 = (op (op (node v1 (node v2 v1)) (node v3 v1)) (op v0 (op v1 (op v1 v1))))
                  have hn501 : ¬ c1 (node v1 (node v2 v1)) (node v3 v1) := by
                    intro h
                    obtain ⟨p3253, p3254, p3255, p3256, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn502 : ¬ c2 (node v1 (node v2 v1)) (node v3 v1) := by
                    intro h
                    obtain ⟨p3257, p3258, p3259, p3260, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn503 : ¬ c3 (node v1 (node v2 v1)) (node v3 v1) := by
                    intro h
                    obtain ⟨p3261, p3262, p3263, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn504 : ¬ c4 (node v1 (node v2 v1)) (node v3 v1) := by
                    intro h
                    obtain ⟨p3264, p3265, p3266, p3267, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn501 hn502 hn503 hn504]
                  show v0 = (op (node (node v1 (node v2 v1)) (node v3 v1)) (op v0 (op v1 (op v1 v1))))
                  have hn505 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p3268, p3269, p3270, p3271, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn506 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p3272, p3273, p3274, p3275, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn507 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p3276, p3277, p3278, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn508 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p3279, p3280, p3281, p3282, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn505 hn506 hn507 hn508]
                  show v0 = (op (node (node v1 (node v2 v1)) (node v3 v1)) (op v0 (op v1 (node v1 v1))))
                  have hn509 : ¬ c1 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p3283, p3284, p3285, p3286, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn510 : ¬ c2 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p3287, p3288, p3289, p3290, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn511 : ¬ c3 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p3291, p3292, p3293, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn512 : ¬ c4 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p3294, p3295, p3296, p3297, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn509 hn510 hn511 hn512]
                  show v0 = (op (node (node v1 (node v2 v1)) (node v3 v1)) (op v0 (node v1 (node v1 v1))))
                  have hn513 : ¬ c1 v0 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p3298, p3299, p3300, p3301, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn514 : ¬ c2 v0 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p3302, p3303, p3304, p3305, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn515 : ¬ c3 v0 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p3306, p3307, p3308, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn516 : ¬ c4 v0 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p3309, p3310, p3311, p3312, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn513 hn514 hn515 hn516]
                  show v0 = (op (node (node v1 (node v2 v1)) (node v3 v1)) (node v0 (node v1 (node v1 v1))))
                  have hy517 : c1 (node (node v1 (node v2 v1)) (node v3 v1)) (node v0 (node v1 (node v1 v1))) := c1_intro v1 v2 v3 v0
                  rw [op_c1 hy517]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Aabb4b50e70

#print axioms MDLab.TermModel.Aabb4b50e70.law
