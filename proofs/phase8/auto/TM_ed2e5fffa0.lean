/-!
# A term model for  x = ((y*z)*w)*(x*(w*(w*(w*w))))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Aed2e5fffa0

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

/-- rule 1:  (node (node X0 X1) X2) * (node X3 (node X2 (node X2 (node X2 X2))))  ->  X3 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (r (l a))) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (node (r a) (r a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 X1) X2) ∧ b = (node X3 (node X2 (node X2 (node X2 X2)))) :=
  ⟨(l (l a)), (r (l a)), (r a), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node X0 X1) X2) (node X3 (node X2 (node X2 (node X2 X2)))) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 X1) * (node X2 (node X1 (node X1 (node X1 X1))))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (node (r a) (r a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node X2 (node X1 (node X1 (node X1 X1)))) :=
  ⟨(l a), (r a), (l b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node X0 X1) (node X2 (node X1 (node X1 (node X1 X1)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2))))))))  ->  X1 -/
def c3 (a b : Tr) : Prop := b = (node (l b) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) :=
  ⟨a, (l b), (l (r (l (r b)))), rfl, h⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 X0 (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) := by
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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 v2) v3) (op v0 (op v3 (op v3 (op v3 v3))))) := by
  by_cases hm1 : c1 v1 v2
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node p1000 p1001) p1002) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1003 (node p1002 (node p1002 (node p1002 p1002)))) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op p1003 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
    by_cases hm2 : c1 p1003 v3
    · obtain ⟨p1008, p1009, p1010, p1011, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) = v3 := by grind
      subst e2_0
      have e2_1 : (node (node p1008 p1009) p1010) = p1003 := by grind
      subst e2_1
      rw [op_c1 hm2]
      show v0 = (op p1011 (op v0 (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))))
      have hn3 : ¬ c1 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) := by
        intro h
        obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn4 : ¬ c2 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) := by
        intro h
        obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn5 : ¬ c3 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) := by
        intro h
        obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn3 hn4 hn5]
      show v0 = (op p1011 (op v0 (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))))
      have hn6 : ¬ c1 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))) := by
        intro h
        obtain ⟨p1026, p1027, p1028, p1029, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn7 : ¬ c2 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))) := by
        intro h
        obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn8 : ¬ c3 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))) := by
        intro h
        obtain ⟨p1033, p1034, p1035, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn6 hn7 hn8]
      show v0 = (op p1011 (op v0 (op (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))))
      have hn9 : ¬ c1 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))) := by
        intro h
        obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn10 : ¬ c2 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))) := by
        intro h
        obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn11 : ¬ c3 (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))) := by
        intro h
        obtain ⟨p1043, p1044, p1045, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn9 hn10 hn11]
      show v0 = (op p1011 (op v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))))
      have hn12 : ¬ c1 v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))))) := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn13 : ¬ c2 v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))))) := by
        intro h
        obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c3 v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010))))))) := by
        intro h
        obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn12 hn13 hn14]
      show v0 = (op p1011 (node v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))))
      have hn15 : ¬ c1 p1011 (node v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))) := by
        intro h
        obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 p1011 (node v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))) := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy17 : c3 p1011 (node v0 (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node (node p1011 (node p1010 (node p1010 (node p1010 p1010)))) (node p1011 (node p1010 (node p1010 (node p1010 p1010)))))))) := c3_intro p1011 v0 p1010
      rw [op_c3 hn15 hn16 hy17]
      show v0 = v0
      rfl
    · by_cases hm18 : c2 p1003 v3
      · obtain ⟨p1066, p1067, p1068, ea18, eb18⟩ := c2_elim hm18
        have e18_0 : (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) = v3 := by grind
        subst e18_0
        have e18_1 : (node p1066 p1067) = p1003 := by grind
        subst e18_1
        rw [op_c2 hm2 hm18]
        show v0 = (op p1068 (op v0 (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))))
        have hn19 : ¬ c1 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) := by
          intro h
          obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn20 : ¬ c2 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) := by
          intro h
          obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn21 : ¬ c3 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) := by
          intro h
          obtain ⟨p1083, p1084, p1085, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn19 hn20 hn21]
        show v0 = (op p1068 (op v0 (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))))
        have hn22 : ¬ c1 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))) := by
          intro h
          obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn23 : ¬ c2 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))) := by
          intro h
          obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn24 : ¬ c3 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))) := by
          intro h
          obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn22 hn23 hn24]
        show v0 = (op p1068 (op v0 (op (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))))
        have hn25 : ¬ c1 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))) := by
          intro h
          obtain ⟨p1096, p1097, p1098, p1099, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn26 : ¬ c2 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))) := by
          intro h
          obtain ⟨p1100, p1101, p1102, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn27 : ¬ c3 (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))) := by
          intro h
          obtain ⟨p1103, p1104, p1105, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn25 hn26 hn27]
        show v0 = (op p1068 (op v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))))
        have hn28 : ¬ c1 v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))))) := by
          intro h
          obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn29 : ¬ c2 v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))))) := by
          intro h
          obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn30 : ¬ c3 v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067))))))) := by
          intro h
          obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn28 hn29 hn30]
        show v0 = (op p1068 (node v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))))
        have hn31 : ¬ c1 p1068 (node v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))) := by
          intro h
          obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c2 p1068 (node v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))) := by
          intro h
          obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy33 : c3 p1068 (node v0 (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node (node p1068 (node p1067 (node p1067 (node p1067 p1067)))) (node p1068 (node p1067 (node p1067 (node p1067 p1067)))))))) := c3_intro p1068 v0 p1067
        rw [op_c3 hn31 hn32 hy33]
        show v0 = v0
        rfl
      · by_cases hm34 : c3 p1003 v3
        · obtain ⟨p1126, p1127, p1128, ea34, eb34⟩ := c3_elim hm34
          have e34_0 : (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) = v3 := by grind
          subst e34_0
          have e34_1 : p1003 = p1126 := by grind
          subst e34_1
          rw [op_c3 hm2 hm18 hm34]
          show v0 = (op p1127 (op v0 (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))))
          have hn35 : ¬ c1 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) := by
            intro h
            obtain ⟨p1139, p1140, p1141, p1142, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn36 : ¬ c2 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) := by
            intro h
            obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn37 : ¬ c3 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) := by
            intro h
            obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn35 hn36 hn37]
          show v0 = (op p1127 (op v0 (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))))
          have hn38 : ¬ c1 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))) := by
            intro h
            obtain ⟨p1149, p1150, p1151, p1152, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn39 : ¬ c2 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))) := by
            intro h
            obtain ⟨p1153, p1154, p1155, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn40 : ¬ c3 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))) := by
            intro h
            obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn38 hn39 hn40]
          show v0 = (op p1127 (op v0 (op (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))))
          have hn41 : ¬ c1 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))) := by
            intro h
            obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn42 : ¬ c2 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))) := by
            intro h
            obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn43 : ¬ c3 (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))) := by
            intro h
            obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn41 hn42 hn43]
          show v0 = (op p1127 (op v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))))
          have hn44 : ¬ c1 v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))))) := by
            intro h
            obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn45 : ¬ c2 v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))))) := by
            intro h
            obtain ⟨p1173, p1174, p1175, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn46 : ¬ c3 v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128))))))))))) := by
            intro h
            obtain ⟨p1176, p1177, p1178, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn44 hn45 hn46]
          show v0 = (op p1127 (node v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))))
          have hn47 : ¬ c1 p1127 (node v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))) := by
            intro h
            obtain ⟨p1179, p1180, p1181, p1182, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn48 : ¬ c2 p1127 (node v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))) := by
            intro h
            obtain ⟨p1183, p1184, p1185, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy49 : c3 p1127 (node v0 (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))) (node p1127 (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node (node p1003 (node p1128 (node p1128 (node p1128 p1128)))) (node p1003 (node p1128 (node p1128 (node p1128 p1128)))))))))))) := c3_intro p1127 v0 (node p1003 (node p1128 (node p1128 (node p1128 p1128))))
          rw [op_c3 hn47 hn48 hy49]
          show v0 = v0
          rfl
        · rw [op_free hm2 hm18 hm34]
          show v0 = (op (node p1003 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
          have hn50 : ¬ c1 v3 v3 := by
            intro h
            obtain ⟨p1189, p1190, p1191, p1192, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn51 : ¬ c2 v3 v3 := by
            intro h
            obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn52 : ¬ c3 v3 v3 := by
            intro h
            obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn50 hn51 hn52]
          show v0 = (op (node p1003 v3) (op v0 (op v3 (op v3 (node v3 v3)))))
          have hn53 : ¬ c1 v3 (node v3 v3) := by
            intro h
            obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn54 : ¬ c2 v3 (node v3 v3) := by
            intro h
            obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn55 : ¬ c3 v3 (node v3 v3) := by
            intro h
            obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn53 hn54 hn55]
          show v0 = (op (node p1003 v3) (op v0 (op v3 (node v3 (node v3 v3)))))
          have hn56 : ¬ c1 v3 (node v3 (node v3 v3)) := by
            intro h
            obtain ⟨p1209, p1210, p1211, p1212, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn57 : ¬ c2 v3 (node v3 (node v3 v3)) := by
            intro h
            obtain ⟨p1213, p1214, p1215, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn58 : ¬ c3 v3 (node v3 (node v3 v3)) := by
            intro h
            obtain ⟨p1216, p1217, p1218, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn56 hn57 hn58]
          show v0 = (op (node p1003 v3) (op v0 (node v3 (node v3 (node v3 v3)))))
          have hn59 : ¬ c1 v0 (node v3 (node v3 (node v3 v3))) := by
            intro h
            obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn60 : ¬ c2 v0 (node v3 (node v3 (node v3 v3))) := by
            intro h
            obtain ⟨p1223, p1224, p1225, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn61 : ¬ c3 v0 (node v3 (node v3 (node v3 v3))) := by
            intro h
            obtain ⟨p1226, p1227, p1228, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn59 hn60 hn61]
          show v0 = (op (node p1003 v3) (node v0 (node v3 (node v3 (node v3 v3)))))
          by_cases hm62 : c1 (node p1003 v3) (node v0 (node v3 (node v3 (node v3 v3))))
          · obtain ⟨p1229, p1230, p1231, p1232, ea62, eb62⟩ := c1_elim hm62
            have e62_0 : (node p1229 p1230) = p1003 := by grind
            subst e62_0
            have e62_1 : v3 = p1231 := by grind
            subst e62_1
            have e62_2 : v0 = p1232 := by grind
            subst e62_2
            rw [op_c1 hm62]
            show v0 = v0
            rfl
          · have hy63 : c2 (node p1003 v3) (node v0 (node v3 (node v3 (node v3 v3)))) := c2_intro p1003 v3 v0
            rw [op_c2 hm62 hy63]
            show v0 = v0
            rfl
  · by_cases hm64 : c2 v1 v2
    · obtain ⟨p1250, p1251, p1252, ea64, eb64⟩ := c2_elim hm64
      have e64_0 : (node p1250 p1251) = v1 := by grind
      subst e64_0
      have e64_1 : (node p1252 (node p1251 (node p1251 (node p1251 p1251)))) = v2 := by grind
      subst e64_1
      rw [op_c2 hm1 hm64]
      show v0 = (op (op p1252 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
      by_cases hm65 : c1 p1252 v3
      · obtain ⟨p1260, p1261, p1262, p1263, ea65, eb65⟩ := c1_elim hm65
        have e65_0 : (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) = v3 := by grind
        subst e65_0
        have e65_1 : (node (node p1260 p1261) p1262) = p1252 := by grind
        subst e65_1
        rw [op_c1 hm65]
        show v0 = (op p1263 (op v0 (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))))
        have hn66 : ¬ c1 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) := by
          intro h
          obtain ⟨p1272, p1273, p1274, p1275, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn67 : ¬ c2 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) := by
          intro h
          obtain ⟨p1276, p1277, p1278, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn68 : ¬ c3 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) := by
          intro h
          obtain ⟨p1279, p1280, p1281, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn66 hn67 hn68]
        show v0 = (op p1263 (op v0 (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))))
        have hn69 : ¬ c1 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))) := by
          intro h
          obtain ⟨p1282, p1283, p1284, p1285, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn70 : ¬ c2 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))) := by
          intro h
          obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn71 : ¬ c3 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))) := by
          intro h
          obtain ⟨p1289, p1290, p1291, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn69 hn70 hn71]
        show v0 = (op p1263 (op v0 (op (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))))
        have hn72 : ¬ c1 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))) := by
          intro h
          obtain ⟨p1292, p1293, p1294, p1295, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn73 : ¬ c2 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))) := by
          intro h
          obtain ⟨p1296, p1297, p1298, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn74 : ¬ c3 (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))) := by
          intro h
          obtain ⟨p1299, p1300, p1301, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn72 hn73 hn74]
        show v0 = (op p1263 (op v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))))
        have hn75 : ¬ c1 v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))))) := by
          intro h
          obtain ⟨p1302, p1303, p1304, p1305, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn76 : ¬ c2 v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))))) := by
          intro h
          obtain ⟨p1306, p1307, p1308, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn77 : ¬ c3 v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262))))))) := by
          intro h
          obtain ⟨p1309, p1310, p1311, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn75 hn76 hn77]
        show v0 = (op p1263 (node v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))))
        have hn78 : ¬ c1 p1263 (node v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))) := by
          intro h
          obtain ⟨p1312, p1313, p1314, p1315, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn79 : ¬ c2 p1263 (node v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))) := by
          intro h
          obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy80 : c3 p1263 (node v0 (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node (node p1263 (node p1262 (node p1262 (node p1262 p1262)))) (node p1263 (node p1262 (node p1262 (node p1262 p1262)))))))) := c3_intro p1263 v0 p1262
        rw [op_c3 hn78 hn79 hy80]
        show v0 = v0
        rfl
      · by_cases hm81 : c2 p1252 v3
        · obtain ⟨p1322, p1323, p1324, ea81, eb81⟩ := c2_elim hm81
          have e81_0 : (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) = v3 := by grind
          subst e81_0
          have e81_1 : (node p1322 p1323) = p1252 := by grind
          subst e81_1
          rw [op_c2 hm65 hm81]
          show v0 = (op p1324 (op v0 (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))))
          have hn82 : ¬ c1 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) := by
            intro h
            obtain ⟨p1336, p1337, p1338, p1339, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn83 : ¬ c2 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) := by
            intro h
            obtain ⟨p1340, p1341, p1342, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn84 : ¬ c3 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) := by
            intro h
            obtain ⟨p1343, p1344, p1345, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn82 hn83 hn84]
          show v0 = (op p1324 (op v0 (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))))
          have hn85 : ¬ c1 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))) := by
            intro h
            obtain ⟨p1346, p1347, p1348, p1349, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn86 : ¬ c2 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))) := by
            intro h
            obtain ⟨p1350, p1351, p1352, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn87 : ¬ c3 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))) := by
            intro h
            obtain ⟨p1353, p1354, p1355, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn85 hn86 hn87]
          show v0 = (op p1324 (op v0 (op (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))))
          have hn88 : ¬ c1 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))) := by
            intro h
            obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn89 : ¬ c2 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))) := by
            intro h
            obtain ⟨p1360, p1361, p1362, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn90 : ¬ c3 (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))) := by
            intro h
            obtain ⟨p1363, p1364, p1365, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn88 hn89 hn90]
          show v0 = (op p1324 (op v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))))
          have hn91 : ¬ c1 v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))))) := by
            intro h
            obtain ⟨p1366, p1367, p1368, p1369, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn92 : ¬ c2 v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))))) := by
            intro h
            obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn93 : ¬ c3 v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323))))))) := by
            intro h
            obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn91 hn92 hn93]
          show v0 = (op p1324 (node v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))))
          have hn94 : ¬ c1 p1324 (node v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))) := by
            intro h
            obtain ⟨p1376, p1377, p1378, p1379, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn95 : ¬ c2 p1324 (node v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))) := by
            intro h
            obtain ⟨p1380, p1381, p1382, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy96 : c3 p1324 (node v0 (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node (node p1324 (node p1323 (node p1323 (node p1323 p1323)))) (node p1324 (node p1323 (node p1323 (node p1323 p1323)))))))) := c3_intro p1324 v0 p1323
          rw [op_c3 hn94 hn95 hy96]
          show v0 = v0
          rfl
        · by_cases hm97 : c3 p1252 v3
          · obtain ⟨p1386, p1387, p1388, ea97, eb97⟩ := c3_elim hm97
            have e97_0 : (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) = v3 := by grind
            subst e97_0
            have e97_1 : p1252 = p1386 := by grind
            subst e97_1
            rw [op_c3 hm65 hm81 hm97]
            show v0 = (op p1387 (op v0 (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))))
            have hn98 : ¬ c1 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) := by
              intro h
              obtain ⟨p1403, p1404, p1405, p1406, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn99 : ¬ c2 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) := by
              intro h
              obtain ⟨p1407, p1408, p1409, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn100 : ¬ c3 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) := by
              intro h
              obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn98 hn99 hn100]
            show v0 = (op p1387 (op v0 (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))))
            have hn101 : ¬ c1 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))) := by
              intro h
              obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn102 : ¬ c2 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))) := by
              intro h
              obtain ⟨p1417, p1418, p1419, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn103 : ¬ c3 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))) := by
              intro h
              obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn101 hn102 hn103]
            show v0 = (op p1387 (op v0 (op (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))))
            have hn104 : ¬ c1 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))) := by
              intro h
              obtain ⟨p1423, p1424, p1425, p1426, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn105 : ¬ c2 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))) := by
              intro h
              obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn106 : ¬ c3 (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))) := by
              intro h
              obtain ⟨p1430, p1431, p1432, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn104 hn105 hn106]
            show v0 = (op p1387 (op v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))))
            have hn107 : ¬ c1 v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))))) := by
              intro h
              obtain ⟨p1433, p1434, p1435, p1436, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn108 : ¬ c2 v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))))) := by
              intro h
              obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn109 : ¬ c3 v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388))))))))))) := by
              intro h
              obtain ⟨p1440, p1441, p1442, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn107 hn108 hn109]
            show v0 = (op p1387 (node v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))))
            have hn110 : ¬ c1 p1387 (node v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))) := by
              intro h
              obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn111 : ¬ c2 p1387 (node v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy112 : c3 p1387 (node v0 (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))) (node p1387 (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node (node p1252 (node p1388 (node p1388 (node p1388 p1388)))) (node p1252 (node p1388 (node p1388 (node p1388 p1388)))))))))))) := c3_intro p1387 v0 (node p1252 (node p1388 (node p1388 (node p1388 p1388))))
            rw [op_c3 hn110 hn111 hy112]
            show v0 = v0
            rfl
          · rw [op_free hm65 hm81 hm97]
            show v0 = (op (node p1252 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
            have hn113 : ¬ c1 v3 v3 := by
              intro h
              obtain ⟨p1453, p1454, p1455, p1456, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn114 : ¬ c2 v3 v3 := by
              intro h
              obtain ⟨p1457, p1458, p1459, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn115 : ¬ c3 v3 v3 := by
              intro h
              obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn113 hn114 hn115]
            show v0 = (op (node p1252 v3) (op v0 (op v3 (op v3 (node v3 v3)))))
            have hn116 : ¬ c1 v3 (node v3 v3) := by
              intro h
              obtain ⟨p1463, p1464, p1465, p1466, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn117 : ¬ c2 v3 (node v3 v3) := by
              intro h
              obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn118 : ¬ c3 v3 (node v3 v3) := by
              intro h
              obtain ⟨p1470, p1471, p1472, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn116 hn117 hn118]
            show v0 = (op (node p1252 v3) (op v0 (op v3 (node v3 (node v3 v3)))))
            have hn119 : ¬ c1 v3 (node v3 (node v3 v3)) := by
              intro h
              obtain ⟨p1473, p1474, p1475, p1476, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn120 : ¬ c2 v3 (node v3 (node v3 v3)) := by
              intro h
              obtain ⟨p1477, p1478, p1479, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn121 : ¬ c3 v3 (node v3 (node v3 v3)) := by
              intro h
              obtain ⟨p1480, p1481, p1482, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn119 hn120 hn121]
            show v0 = (op (node p1252 v3) (op v0 (node v3 (node v3 (node v3 v3)))))
            have hn122 : ¬ c1 v0 (node v3 (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn123 : ¬ c2 v0 (node v3 (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn124 : ¬ c3 v0 (node v3 (node v3 (node v3 v3))) := by
              intro h
              obtain ⟨p1490, p1491, p1492, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn122 hn123 hn124]
            show v0 = (op (node p1252 v3) (node v0 (node v3 (node v3 (node v3 v3)))))
            by_cases hm125 : c1 (node p1252 v3) (node v0 (node v3 (node v3 (node v3 v3))))
            · obtain ⟨p1493, p1494, p1495, p1496, ea125, eb125⟩ := c1_elim hm125
              have e125_0 : (node p1493 p1494) = p1252 := by grind
              subst e125_0
              have e125_1 : v3 = p1495 := by grind
              subst e125_1
              have e125_2 : v0 = p1496 := by grind
              subst e125_2
              rw [op_c1 hm125]
              show v0 = v0
              rfl
            · have hy126 : c2 (node p1252 v3) (node v0 (node v3 (node v3 (node v3 v3)))) := c2_intro p1252 v3 v0
              rw [op_c2 hm125 hy126]
              show v0 = v0
              rfl
    · by_cases hm127 : c3 v1 v2
      · obtain ⟨p1518, p1519, p1520, ea127, eb127⟩ := c3_elim hm127
        have e127_0 : (node p1519 (node (node v1 (node p1520 (node p1520 (node p1520 p1520)))) (node (node v1 (node p1520 (node p1520 (node p1520 p1520)))) (node (node v1 (node p1520 (node p1520 (node p1520 p1520)))) (node v1 (node p1520 (node p1520 (node p1520 p1520)))))))) = v2 := by grind
        subst e127_0
        have e127_1 : v1 = p1518 := by grind
        subst e127_1
        rw [op_c3 hm1 hm64 hm127]
        show v0 = (op (op p1519 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
        by_cases hm128 : c1 p1519 v3
        · obtain ⟨p1531, p1532, p1533, p1534, ea128, eb128⟩ := c1_elim hm128
          have e128_0 : (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) = v3 := by grind
          subst e128_0
          have e128_1 : (node (node p1531 p1532) p1533) = p1519 := by grind
          subst e128_1
          rw [op_c1 hm128]
          show v0 = (op p1534 (op v0 (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))))
          have hn129 : ¬ c1 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) := by
            intro h
            obtain ⟨p1546, p1547, p1548, p1549, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn130 : ¬ c2 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) := by
            intro h
            obtain ⟨p1550, p1551, p1552, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn131 : ¬ c3 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) := by
            intro h
            obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn129 hn130 hn131]
          show v0 = (op p1534 (op v0 (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))))
          have hn132 : ¬ c1 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))) := by
            intro h
            obtain ⟨p1556, p1557, p1558, p1559, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn133 : ¬ c2 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))) := by
            intro h
            obtain ⟨p1560, p1561, p1562, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn134 : ¬ c3 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))) := by
            intro h
            obtain ⟨p1563, p1564, p1565, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn132 hn133 hn134]
          show v0 = (op p1534 (op v0 (op (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))))
          have hn135 : ¬ c1 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))) := by
            intro h
            obtain ⟨p1566, p1567, p1568, p1569, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn136 : ¬ c2 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))) := by
            intro h
            obtain ⟨p1570, p1571, p1572, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn137 : ¬ c3 (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))) := by
            intro h
            obtain ⟨p1573, p1574, p1575, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn135 hn136 hn137]
          show v0 = (op p1534 (op v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))))
          have hn138 : ¬ c1 v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))))) := by
            intro h
            obtain ⟨p1576, p1577, p1578, p1579, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn139 : ¬ c2 v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))))) := by
            intro h
            obtain ⟨p1580, p1581, p1582, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn140 : ¬ c3 v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533))))))) := by
            intro h
            obtain ⟨p1583, p1584, p1585, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn138 hn139 hn140]
          show v0 = (op p1534 (node v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))))
          have hn141 : ¬ c1 p1534 (node v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))) := by
            intro h
            obtain ⟨p1586, p1587, p1588, p1589, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn142 : ¬ c2 p1534 (node v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))) := by
            intro h
            obtain ⟨p1590, p1591, p1592, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy143 : c3 p1534 (node v0 (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node (node p1534 (node p1533 (node p1533 (node p1533 p1533)))) (node p1534 (node p1533 (node p1533 (node p1533 p1533)))))))) := c3_intro p1534 v0 p1533
          rw [op_c3 hn141 hn142 hy143]
          show v0 = v0
          rfl
        · by_cases hm144 : c2 p1519 v3
          · obtain ⟨p1596, p1597, p1598, ea144, eb144⟩ := c2_elim hm144
            have e144_0 : (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) = v3 := by grind
            subst e144_0
            have e144_1 : (node p1596 p1597) = p1519 := by grind
            subst e144_1
            rw [op_c2 hm128 hm144]
            show v0 = (op p1598 (op v0 (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))))
            have hn145 : ¬ c1 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) := by
              intro h
              obtain ⟨p1613, p1614, p1615, p1616, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn146 : ¬ c2 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) := by
              intro h
              obtain ⟨p1617, p1618, p1619, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn147 : ¬ c3 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) := by
              intro h
              obtain ⟨p1620, p1621, p1622, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn145 hn146 hn147]
            show v0 = (op p1598 (op v0 (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))))
            have hn148 : ¬ c1 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))) := by
              intro h
              obtain ⟨p1623, p1624, p1625, p1626, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn149 : ¬ c2 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))) := by
              intro h
              obtain ⟨p1627, p1628, p1629, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn150 : ¬ c3 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))) := by
              intro h
              obtain ⟨p1630, p1631, p1632, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn148 hn149 hn150]
            show v0 = (op p1598 (op v0 (op (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))))
            have hn151 : ¬ c1 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))) := by
              intro h
              obtain ⟨p1633, p1634, p1635, p1636, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn152 : ¬ c2 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))) := by
              intro h
              obtain ⟨p1637, p1638, p1639, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn153 : ¬ c3 (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))) := by
              intro h
              obtain ⟨p1640, p1641, p1642, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn151 hn152 hn153]
            show v0 = (op p1598 (op v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))))
            have hn154 : ¬ c1 v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))))) := by
              intro h
              obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn155 : ¬ c2 v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))))) := by
              intro h
              obtain ⟨p1647, p1648, p1649, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn156 : ¬ c3 v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597))))))) := by
              intro h
              obtain ⟨p1650, p1651, p1652, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn154 hn155 hn156]
            show v0 = (op p1598 (node v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))))
            have hn157 : ¬ c1 p1598 (node v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))) := by
              intro h
              obtain ⟨p1653, p1654, p1655, p1656, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn158 : ¬ c2 p1598 (node v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))) := by
              intro h
              obtain ⟨p1657, p1658, p1659, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy159 : c3 p1598 (node v0 (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node (node p1598 (node p1597 (node p1597 (node p1597 p1597)))) (node p1598 (node p1597 (node p1597 (node p1597 p1597)))))))) := c3_intro p1598 v0 p1597
            rw [op_c3 hn157 hn158 hy159]
            show v0 = v0
            rfl
          · by_cases hm160 : c3 p1519 v3
            · obtain ⟨p1663, p1664, p1665, ea160, eb160⟩ := c3_elim hm160
              have e160_0 : (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) = v3 := by grind
              subst e160_0
              have e160_1 : p1519 = p1663 := by grind
              subst e160_1
              rw [op_c3 hm128 hm144 hm160]
              show v0 = (op p1664 (op v0 (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))))
              have hn161 : ¬ c1 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) := by
                intro h
                obtain ⟨p1683, p1684, p1685, p1686, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn162 : ¬ c2 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) := by
                intro h
                obtain ⟨p1687, p1688, p1689, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn163 : ¬ c3 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) := by
                intro h
                obtain ⟨p1690, p1691, p1692, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn161 hn162 hn163]
              show v0 = (op p1664 (op v0 (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))))
              have hn164 : ¬ c1 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))) := by
                intro h
                obtain ⟨p1693, p1694, p1695, p1696, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn165 : ¬ c2 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))) := by
                intro h
                obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn166 : ¬ c3 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))) := by
                intro h
                obtain ⟨p1700, p1701, p1702, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn164 hn165 hn166]
              show v0 = (op p1664 (op v0 (op (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))))
              have hn167 : ¬ c1 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))) := by
                intro h
                obtain ⟨p1703, p1704, p1705, p1706, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn168 : ¬ c2 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))) := by
                intro h
                obtain ⟨p1707, p1708, p1709, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn169 : ¬ c3 (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))) := by
                intro h
                obtain ⟨p1710, p1711, p1712, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn167 hn168 hn169]
              show v0 = (op p1664 (op v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))))
              have hn170 : ¬ c1 v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))))) := by
                intro h
                obtain ⟨p1713, p1714, p1715, p1716, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn171 : ¬ c2 v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))))) := by
                intro h
                obtain ⟨p1717, p1718, p1719, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn172 : ¬ c3 v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665))))))))))) := by
                intro h
                obtain ⟨p1720, p1721, p1722, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn170 hn171 hn172]
              show v0 = (op p1664 (node v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))))
              have hn173 : ¬ c1 p1664 (node v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))) := by
                intro h
                obtain ⟨p1723, p1724, p1725, p1726, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn174 : ¬ c2 p1664 (node v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))) := by
                intro h
                obtain ⟨p1727, p1728, p1729, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy175 : c3 p1664 (node v0 (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))) (node p1664 (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node (node p1519 (node p1665 (node p1665 (node p1665 p1665)))) (node p1519 (node p1665 (node p1665 (node p1665 p1665)))))))))))) := c3_intro p1664 v0 (node p1519 (node p1665 (node p1665 (node p1665 p1665))))
              rw [op_c3 hn173 hn174 hy175]
              show v0 = v0
              rfl
            · rw [op_free hm128 hm144 hm160]
              show v0 = (op (node p1519 v3) (op v0 (op v3 (op v3 (op v3 v3)))))
              have hn176 : ¬ c1 v3 v3 := by
                intro h
                obtain ⟨p1733, p1734, p1735, p1736, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn177 : ¬ c2 v3 v3 := by
                intro h
                obtain ⟨p1737, p1738, p1739, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn178 : ¬ c3 v3 v3 := by
                intro h
                obtain ⟨p1740, p1741, p1742, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn176 hn177 hn178]
              show v0 = (op (node p1519 v3) (op v0 (op v3 (op v3 (node v3 v3)))))
              have hn179 : ¬ c1 v3 (node v3 v3) := by
                intro h
                obtain ⟨p1743, p1744, p1745, p1746, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn180 : ¬ c2 v3 (node v3 v3) := by
                intro h
                obtain ⟨p1747, p1748, p1749, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn181 : ¬ c3 v3 (node v3 v3) := by
                intro h
                obtain ⟨p1750, p1751, p1752, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn179 hn180 hn181]
              show v0 = (op (node p1519 v3) (op v0 (op v3 (node v3 (node v3 v3)))))
              have hn182 : ¬ c1 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p1753, p1754, p1755, p1756, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn183 : ¬ c2 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p1757, p1758, p1759, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn184 : ¬ c3 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn182 hn183 hn184]
              show v0 = (op (node p1519 v3) (op v0 (node v3 (node v3 (node v3 v3)))))
              have hn185 : ¬ c1 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn186 : ¬ c2 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1767, p1768, p1769, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn187 : ¬ c3 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p1770, p1771, p1772, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn185 hn186 hn187]
              show v0 = (op (node p1519 v3) (node v0 (node v3 (node v3 (node v3 v3)))))
              by_cases hm188 : c1 (node p1519 v3) (node v0 (node v3 (node v3 (node v3 v3))))
              · obtain ⟨p1773, p1774, p1775, p1776, ea188, eb188⟩ := c1_elim hm188
                have e188_0 : (node p1773 p1774) = p1519 := by grind
                subst e188_0
                have e188_1 : v3 = p1775 := by grind
                subst e188_1
                have e188_2 : v0 = p1776 := by grind
                subst e188_2
                rw [op_c1 hm188]
                show v0 = v0
                rfl
              · have hy189 : c2 (node p1519 v3) (node v0 (node v3 (node v3 (node v3 v3)))) := c2_intro p1519 v3 v0
                rw [op_c2 hm188 hy189]
                show v0 = v0
                rfl
      · rw [op_free hm1 hm64 hm127]
        show v0 = (op (op (node v1 v2) v3) (op v0 (op v3 (op v3 (op v3 v3)))))
        by_cases hm190 : c1 (node v1 v2) v3
        · obtain ⟨p1801, p1802, p1803, p1804, ea190, eb190⟩ := c1_elim hm190
          have e190_0 : (node p1801 p1802) = v1 := by grind
          subst e190_0
          have e190_1 : (node p1804 (node v2 (node v2 (node v2 v2)))) = v3 := by grind
          subst e190_1
          have e190_2 : v2 = p1803 := by grind
          subst e190_2
          rw [op_c1 hm190]
          show v0 = (op p1804 (op v0 (op (node p1804 (node v2 (node v2 (node v2 v2)))) (op (node p1804 (node v2 (node v2 (node v2 v2)))) (op (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))))
          have hn191 : ¬ c1 (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))) := by
            intro h
            obtain ⟨p1819, p1820, p1821, p1822, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn192 : ¬ c2 (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))) := by
            intro h
            obtain ⟨p1823, p1824, p1825, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn193 : ¬ c3 (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))) := by
            intro h
            obtain ⟨p1826, p1827, p1828, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn191 hn192 hn193]
          show v0 = (op p1804 (op v0 (op (node p1804 (node v2 (node v2 (node v2 v2)))) (op (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))))
          have hn194 : ¬ c1 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))) := by
            intro h
            obtain ⟨p1829, p1830, p1831, p1832, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn195 : ¬ c2 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))) := by
            intro h
            obtain ⟨p1833, p1834, p1835, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn196 : ¬ c3 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))) := by
            intro h
            obtain ⟨p1836, p1837, p1838, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn194 hn195 hn196]
          show v0 = (op p1804 (op v0 (op (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))))
          have hn197 : ¬ c1 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))) := by
            intro h
            obtain ⟨p1839, p1840, p1841, p1842, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn198 : ¬ c2 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))) := by
            intro h
            obtain ⟨p1843, p1844, p1845, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn199 : ¬ c3 (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))) := by
            intro h
            obtain ⟨p1846, p1847, p1848, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn197 hn198 hn199]
          show v0 = (op p1804 (op v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))))
          have hn200 : ¬ c1 v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))))) := by
            intro h
            obtain ⟨p1849, p1850, p1851, p1852, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn201 : ¬ c2 v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))))) := by
            intro h
            obtain ⟨p1853, p1854, p1855, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn202 : ¬ c3 v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2))))))) := by
            intro h
            obtain ⟨p1856, p1857, p1858, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn200 hn201 hn202]
          show v0 = (op p1804 (node v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))))
          have hn203 : ¬ c1 p1804 (node v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))) := by
            intro h
            obtain ⟨p1859, p1860, p1861, p1862, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn204 : ¬ c2 p1804 (node v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))) := by
            intro h
            obtain ⟨p1863, p1864, p1865, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy205 : c3 p1804 (node v0 (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node (node p1804 (node v2 (node v2 (node v2 v2)))) (node p1804 (node v2 (node v2 (node v2 v2)))))))) := c3_intro p1804 v0 v2
          rw [op_c3 hn203 hn204 hy205]
          show v0 = v0
          rfl
        · by_cases hm206 : c2 (node v1 v2) v3
          · obtain ⟨p1869, p1870, p1871, ea206, eb206⟩ := c2_elim hm206
            have e206_0 : (node p1871 (node v2 (node v2 (node v2 v2)))) = v3 := by grind
            subst e206_0
            have e206_1 : v1 = p1869 := by grind
            subst e206_1
            have e206_2 : v2 = p1870 := by grind
            subst e206_2
            rw [op_c2 hm190 hm206]
            show v0 = (op p1871 (op v0 (op (node p1871 (node v2 (node v2 (node v2 v2)))) (op (node p1871 (node v2 (node v2 (node v2 v2)))) (op (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))))
            have hn207 : ¬ c1 (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))) := by
              intro h
              obtain ⟨p1889, p1890, p1891, p1892, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn208 : ¬ c2 (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))) := by
              intro h
              obtain ⟨p1893, p1894, p1895, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn209 : ¬ c3 (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))) := by
              intro h
              obtain ⟨p1896, p1897, p1898, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn207 hn208 hn209]
            show v0 = (op p1871 (op v0 (op (node p1871 (node v2 (node v2 (node v2 v2)))) (op (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))))
            have hn210 : ¬ c1 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))) := by
              intro h
              obtain ⟨p1899, p1900, p1901, p1902, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn211 : ¬ c2 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))) := by
              intro h
              obtain ⟨p1903, p1904, p1905, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn212 : ¬ c3 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))) := by
              intro h
              obtain ⟨p1906, p1907, p1908, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn210 hn211 hn212]
            show v0 = (op p1871 (op v0 (op (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))))
            have hn213 : ¬ c1 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))) := by
              intro h
              obtain ⟨p1909, p1910, p1911, p1912, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn214 : ¬ c2 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))) := by
              intro h
              obtain ⟨p1913, p1914, p1915, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn215 : ¬ c3 (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))) := by
              intro h
              obtain ⟨p1916, p1917, p1918, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn213 hn214 hn215]
            show v0 = (op p1871 (op v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))))
            have hn216 : ¬ c1 v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))))) := by
              intro h
              obtain ⟨p1919, p1920, p1921, p1922, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn217 : ¬ c2 v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))))) := by
              intro h
              obtain ⟨p1923, p1924, p1925, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn218 : ¬ c3 v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2))))))) := by
              intro h
              obtain ⟨p1926, p1927, p1928, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn216 hn217 hn218]
            show v0 = (op p1871 (node v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))))
            have hn219 : ¬ c1 p1871 (node v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))) := by
              intro h
              obtain ⟨p1929, p1930, p1931, p1932, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn220 : ¬ c2 p1871 (node v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))) := by
              intro h
              obtain ⟨p1933, p1934, p1935, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy221 : c3 p1871 (node v0 (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node (node p1871 (node v2 (node v2 (node v2 v2)))) (node p1871 (node v2 (node v2 (node v2 v2)))))))) := c3_intro p1871 v0 v2
            rw [op_c3 hn219 hn220 hy221]
            show v0 = v0
            rfl
          · by_cases hm222 : c3 (node v1 v2) v3
            · obtain ⟨p1939, p1940, p1941, ea222, eb222⟩ := c3_elim hm222
              have e222_0 : (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) = v3 := by grind
              subst e222_0
              have e222_1 : (node v1 v2) = p1939 := by grind
              subst e222_1
              rw [op_c3 hm190 hm206 hm222]
              show v0 = (op p1940 (op v0 (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))))
              have hn223 : ¬ c1 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) := by
                intro h
                obtain ⟨p1962, p1963, p1964, p1965, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn224 : ¬ c2 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) := by
                intro h
                obtain ⟨p1966, p1967, p1968, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn225 : ¬ c3 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) := by
                intro h
                obtain ⟨p1969, p1970, p1971, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn223 hn224 hn225]
              show v0 = (op p1940 (op v0 (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))))
              have hn226 : ¬ c1 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))) := by
                intro h
                obtain ⟨p1972, p1973, p1974, p1975, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn227 : ¬ c2 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))) := by
                intro h
                obtain ⟨p1976, p1977, p1978, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn228 : ¬ c3 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))) := by
                intro h
                obtain ⟨p1979, p1980, p1981, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn226 hn227 hn228]
              show v0 = (op p1940 (op v0 (op (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))))
              have hn229 : ¬ c1 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))) := by
                intro h
                obtain ⟨p1982, p1983, p1984, p1985, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn230 : ¬ c2 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))) := by
                intro h
                obtain ⟨p1986, p1987, p1988, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn231 : ¬ c3 (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))) := by
                intro h
                obtain ⟨p1989, p1990, p1991, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn229 hn230 hn231]
              show v0 = (op p1940 (op v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))))
              have hn232 : ¬ c1 v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))))) := by
                intro h
                obtain ⟨p1992, p1993, p1994, p1995, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn233 : ¬ c2 v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))))) := by
                intro h
                obtain ⟨p1996, p1997, p1998, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn234 : ¬ c3 v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))))))))) := by
                intro h
                obtain ⟨p1999, p2000, p2001, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn232 hn233 hn234]
              show v0 = (op p1940 (node v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))))
              have hn235 : ¬ c1 p1940 (node v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))) := by
                intro h
                obtain ⟨p2002, p2003, p2004, p2005, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn236 : ¬ c2 p1940 (node v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))) := by
                intro h
                obtain ⟨p2006, p2007, p2008, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy237 : c3 p1940 (node v0 (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))) (node p1940 (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))) (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941)))))))))))) := c3_intro p1940 v0 (node (node v1 v2) (node p1941 (node p1941 (node p1941 p1941))))
              rw [op_c3 hn235 hn236 hy237]
              show v0 = v0
              rfl
            · rw [op_free hm190 hm206 hm222]
              show v0 = (op (node (node v1 v2) v3) (op v0 (op v3 (op v3 (op v3 v3)))))
              have hn238 : ¬ c1 v3 v3 := by
                intro h
                obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn239 : ¬ c2 v3 v3 := by
                intro h
                obtain ⟨p2016, p2017, p2018, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn240 : ¬ c3 v3 v3 := by
                intro h
                obtain ⟨p2019, p2020, p2021, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn238 hn239 hn240]
              show v0 = (op (node (node v1 v2) v3) (op v0 (op v3 (op v3 (node v3 v3)))))
              have hn241 : ¬ c1 v3 (node v3 v3) := by
                intro h
                obtain ⟨p2022, p2023, p2024, p2025, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn242 : ¬ c2 v3 (node v3 v3) := by
                intro h
                obtain ⟨p2026, p2027, p2028, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn243 : ¬ c3 v3 (node v3 v3) := by
                intro h
                obtain ⟨p2029, p2030, p2031, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn241 hn242 hn243]
              show v0 = (op (node (node v1 v2) v3) (op v0 (op v3 (node v3 (node v3 v3)))))
              have hn244 : ¬ c1 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p2032, p2033, p2034, p2035, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn245 : ¬ c2 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p2036, p2037, p2038, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn246 : ¬ c3 v3 (node v3 (node v3 v3)) := by
                intro h
                obtain ⟨p2039, p2040, p2041, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn244 hn245 hn246]
              show v0 = (op (node (node v1 v2) v3) (op v0 (node v3 (node v3 (node v3 v3)))))
              have hn247 : ¬ c1 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p2042, p2043, p2044, p2045, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn248 : ¬ c2 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p2046, p2047, p2048, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn249 : ¬ c3 v0 (node v3 (node v3 (node v3 v3))) := by
                intro h
                obtain ⟨p2049, p2050, p2051, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn247 hn248 hn249]
              show v0 = (op (node (node v1 v2) v3) (node v0 (node v3 (node v3 (node v3 v3)))))
              have hy250 : c1 (node (node v1 v2) v3) (node v0 (node v3 (node v3 (node v3 v3)))) := c1_intro v1 v2 v3 v0
              rw [op_c1 hy250]
              show v0 = v0
              rfl

end MDLab.TermModel.Aed2e5fffa0

#print axioms MDLab.TermModel.Aed2e5fffa0.law
