/-!
# A term model for  x = ((((y*y)*y)*y)*x)*(y*(z*y))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A9dd8c07410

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

/-- rule 1:  (node (node (node (node X0 X0) X0) X0) X1) * (node X0 (node X2 X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (l (l (l (l a))))) (l (l (l (l a))))) (r a)) ∧ b = (node (l (l (l (l a)))) (node (l (r b)) (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X0) X0) X1) ∧ b = (node X0 (node X2 X0)) :=
  ⟨(l (l (l (l a)))), (r a), (l (r b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node X0 X0) X0) X0) X1) (node X0 (node X2 X0)) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 (node X1 X0)) (node X0 (node X1 X0))) (node X0 (node X1 X0))) (node X0 (node X1 X0))) X2) * (node (node X0 (node X1 X0)) X3)  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (node (l (r (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (r (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (node (l (l (l (l (l a))))) (node (l (r (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (node (l (l (l (l (l a))))) (node (l (r (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (r a)) ∧ b = (node (node (l (l (l (l (l a))))) (node (l (r (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r b))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 (node X1 X0)) (node X0 (node X1 X0))) (node X0 (node X1 X0))) (node X0 (node X1 X0))) X2) ∧ b = (node (node X0 (node X1 X0)) X3) :=
  ⟨(l (l (l (l (l a))))), (l (r (l (l (l (l a)))))), (r a), (r b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node X0 (node X1 X0)) (node X0 (node X1 X0))) (node X0 (node X1 X0))) (node X0 (node X1 X0))) X2) (node (node X0 (node X1 X0)) X3) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node (node (node X0 X0) X0) X0) X0) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) X1) * X0  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a)))))))))) (r a))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1, a = (node (node (node (node (node (node (node (node X0 X0) X0) X0) X0) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) X1) ∧ b = X0 :=
  ⟨(l (l (l (l (l (l (l (l a)))))))), (r a), h, rfl⟩

theorem c3_intro (X0 X1 : Tr) : c3 (node (node (node (node (node (node (node (node X0 X0) X0) X0) X0) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) (node (node (node (node X0 X0) X0) X0) X0)) X1) X0 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node X0 X0) X0) X0) X1) * (node X0 X2)  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (l (l (l (l a))))) (l (l (l (l a))))) (r a)) ∧ b = (node (l (l (l (l a)))) (r b))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X0) X0) X1) ∧ b = (node X0 X2) :=
  ⟨(l (l (l (l a)))), (r a), (r b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node X0 X0) X0) X0) X1) (node X0 X2) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) * X1  ->  X2 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (r a))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) ∧ b = X1 :=
  ⟨(l (l (l (l (l (l (l (l a)))))))), (r (l (l (l (l a))))), (r a), h, rfl⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) X1 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else if c3 a b then (r a) else if c4 a b then (r a) else if c5 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v1) v1) v0) (op v1 (op v2 v1))) := by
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
    obtain ⟨p1007, p1008, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5]
  show v0 = (op (op (op (op (node v1 v1) v1) v1) v0) (op v1 (op v2 v1)))
  have hn6 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn7 : ¬ c2 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1018, p1019, p1020, p1021, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c3 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1022, p1023, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn9 : ¬ c4 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn10 : ¬ c5 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn6 hn7 hn8 hn9 hn10]
  show v0 = (op (op (op (node (node v1 v1) v1) v1) v0) (op v1 (op v2 v1)))
  have hn11 : ¬ c1 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn12 : ¬ c2 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1033, p1034, p1035, p1036, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn13 : ¬ c3 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1037, p1038, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn14 : ¬ c4 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn15 : ¬ c5 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn11 hn12 hn13 hn14 hn15]
  show v0 = (op (op (node (node (node v1 v1) v1) v1) v0) (op v1 (op v2 v1)))
  have hn16 : ¬ c1 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn17 : ¬ c2 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1048, p1049, p1050, p1051, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn18 : ¬ c3 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1052, p1053, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn19 : ¬ c4 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn20 : ¬ c5 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn16 hn17 hn18 hn19 hn20]
  show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (op v1 (op v2 v1)))
  by_cases hm21 : c1 v2 v1
  · obtain ⟨p1060, p1061, p1062, ea21, eb21⟩ := c1_elim hm21
    have e21_0 : (node p1060 (node p1062 p1060)) = v1 := by grind
    subst e21_0
    have e21_1 : (node (node (node (node p1060 p1060) p1060) p1060) p1061) = v2 := by grind
    subst e21_1
    rw [op_c1 hm21]
    show v0 = (op (node (node (node (node (node p1060 (node p1062 p1060)) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) v0) (op (node p1060 (node p1062 p1060)) p1061))
    by_cases hm22 : c1 (node p1060 (node p1062 p1060)) p1061
    · obtain ⟨p1066, p1067, p1068, ea22, eb22⟩ := c1_elim hm22
      have e22_0 : (node (node (node p1066 p1066) p1066) p1066) = p1060 := by grind
      subst e22_0
      have e22_1 : (node p1066 (node p1068 p1066)) = p1061 := by grind
      subst e22_1
      have e22_2 : (node p1062 (node (node (node p1066 p1066) p1066) p1066)) = p1067 := by grind
      subst e22_2
      rw [op_c1 hm22]
      show v0 = (op (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))
      have hn23 : ¬ c1 (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)) := by
        intro h
        obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn24 : ¬ c2 (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)) := by
        intro h
        obtain ⟨p1075, p1076, p1077, p1078, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn25 : ¬ c3 (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)) := by
        intro h
        obtain ⟨p1079, p1080, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn26 : ¬ c4 (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)) := by
        intro h
        obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy27 : c5 (node (node (node (node (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) (node (node (node (node p1066 p1066) p1066) p1066) (node p1062 (node (node (node p1066 p1066) p1066) p1066)))) v0) (node p1062 (node (node (node p1066 p1066) p1066) p1066)) := c5_intro p1066 (node p1062 (node (node (node p1066 p1066) p1066) p1066)) v0
      rw [op_c5 hn23 hn24 hn25 hn26 hy27]
      show v0 = v0
      rfl
    · by_cases hm28 : c2 (node p1060 (node p1062 p1060)) p1061
      · obtain ⟨p1087, p1088, p1089, p1090, ea28, eb28⟩ := c2_elim hm28
        have e28_0 : (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) = p1060 := by grind
        subst e28_0
        have e28_1 : (node (node p1087 (node p1088 p1087)) p1090) = p1061 := by grind
        subst e28_1
        have e28_2 : (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) = p1089 := by grind
        subst e28_2
        rw [op_c2 hm22 hm28]
        show v0 = (op (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))
        have hn29 : ¬ c1 (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) := by
          intro h
          obtain ⟨p1098, p1099, p1100, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn30 : ¬ c2 (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn31 : ¬ c3 (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) := by
          intro h
          obtain ⟨p1105, p1106, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c4 (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) := by
          intro h
          obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy33 : c5 (node (node (node (node (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) (node (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))))) v0) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) := c5_intro (node p1087 (node p1088 p1087)) (node p1062 (node (node (node (node p1087 (node p1088 p1087)) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087))) (node p1087 (node p1088 p1087)))) v0
        rw [op_c5 hn29 hn30 hn31 hn32 hy33]
        show v0 = v0
        rfl
      · by_cases hm34 : c3 (node p1060 (node p1062 p1060)) p1061
        · obtain ⟨p1113, p1114, ea34, eb34⟩ := c3_elim hm34
          have e34_0 : (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) = p1060 := by grind
          subst e34_0
          have e34_1 : p1061 = p1113 := by grind
          subst e34_1
          have e34_2 : (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) = p1114 := by grind
          subst e34_2
          rw [op_c3 hm22 hm28 hm34]
          show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))
          have hn35 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) := by
            intro h
            obtain ⟨p1124, p1125, p1126, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn36 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) := by
            intro h
            obtain ⟨p1127, p1128, p1129, p1130, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn37 : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) := by
            intro h
            obtain ⟨p1131, p1132, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn38 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) := by
            intro h
            obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy39 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) (node (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) := c5_intro (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node p1062 (node (node (node (node (node (node (node p1061 p1061) p1061) p1061) p1061) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061)) (node (node (node (node p1061 p1061) p1061) p1061) p1061))) v0
          rw [op_c5 hn35 hn36 hn37 hn38 hy39]
          show v0 = v0
          rfl
        · by_cases hm40 : c4 (node p1060 (node p1062 p1060)) p1061
          · obtain ⟨p1139, p1140, p1141, ea40, eb40⟩ := c4_elim hm40
            have e40_0 : (node (node (node p1139 p1139) p1139) p1139) = p1060 := by grind
            subst e40_0
            have e40_1 : (node p1139 p1141) = p1061 := by grind
            subst e40_1
            have e40_2 : (node p1062 (node (node (node p1139 p1139) p1139) p1139)) = p1140 := by grind
            subst e40_2
            rw [op_c4 hm22 hm28 hm34 hm40]
            show v0 = (op (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))
            have hn41 : ¬ c1 (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)) := by
              intro h
              obtain ⟨p1154, p1155, p1156, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn42 : ¬ c2 (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)) := by
              intro h
              obtain ⟨p1157, p1158, p1159, p1160, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn43 : ¬ c3 (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)) := by
              intro h
              obtain ⟨p1161, p1162, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn44 : ¬ c4 (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)) := by
              intro h
              obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy45 : c5 (node (node (node (node (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) (node (node (node (node p1139 p1139) p1139) p1139) (node p1062 (node (node (node p1139 p1139) p1139) p1139)))) v0) (node p1062 (node (node (node p1139 p1139) p1139) p1139)) := c5_intro p1139 (node p1062 (node (node (node p1139 p1139) p1139) p1139)) v0
            rw [op_c5 hn41 hn42 hn43 hn44 hy45]
            show v0 = v0
            rfl
          · by_cases hm46 : c5 (node p1060 (node p1062 p1060)) p1061
            · obtain ⟨p1169, p1170, p1171, ea46, eb46⟩ := c5_elim hm46
              have e46_0 : (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) = p1060 := by grind
              subst e46_0
              have e46_1 : p1061 = p1170 := by grind
              subst e46_1
              have e46_2 : (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) = p1171 := by grind
              subst e46_2
              rw [op_c5 hm22 hm28 hm34 hm40 hm46]
              show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))
              have hn47 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) := by
                intro h
                obtain ⟨p1187, p1188, p1189, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn48 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) := by
                intro h
                obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn49 : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) := by
                intro h
                obtain ⟨p1194, p1195, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn50 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) := by
                intro h
                obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy51 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) (node (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))))) v0) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) := c5_intro (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node p1062 (node (node (node (node (node (node (node p1169 p1169) p1169) p1169) p1061) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061)) (node (node (node (node p1169 p1169) p1169) p1169) p1061))) v0
              rw [op_c5 hn47 hn48 hn49 hn50 hy51]
              show v0 = v0
              rfl
            · rw [op_free hm22 hm28 hm34 hm40 hm46]
              show v0 = (op (node (node (node (node (node p1060 (node p1062 p1060)) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) v0) (node (node p1060 (node p1062 p1060)) p1061))
              by_cases hm52 : c1 (node (node (node (node (node p1060 (node p1062 p1060)) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) v0) (node (node p1060 (node p1062 p1060)) p1061)
              · obtain ⟨p1202, p1203, p1204, ea52, eb52⟩ := c1_elim hm52
                have e52_0 : (node p1204 (node p1060 (node p1062 p1060))) = p1061 := by grind
                subst e52_0
                have e52_1 : (node p1060 (node p1062 p1060)) = p1202 := by grind
                subst e52_1
                have e52_2 : v0 = p1203 := by grind
                subst e52_2
                rw [op_c1 hm52]
                show v0 = v0
                rfl
              · have hy53 : c2 (node (node (node (node (node p1060 (node p1062 p1060)) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) (node p1060 (node p1062 p1060))) v0) (node (node p1060 (node p1062 p1060)) p1061) := c2_intro p1060 p1062 v0 p1061
                rw [op_c2 hm52 hy53]
                show v0 = v0
                rfl
  · by_cases hm54 : c2 v2 v1
    · obtain ⟨p1227, p1228, p1229, p1230, ea54, eb54⟩ := c2_elim hm54
      have e54_0 : (node (node p1227 (node p1228 p1227)) p1230) = v1 := by grind
      subst e54_0
      have e54_1 : (node (node (node (node (node p1227 (node p1228 p1227)) (node p1227 (node p1228 p1227))) (node p1227 (node p1228 p1227))) (node p1227 (node p1228 p1227))) p1229) = v2 := by grind
      subst e54_1
      rw [op_c2 hm21 hm54]
      show v0 = (op (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (op (node (node p1227 (node p1228 p1227)) p1230) p1229))
      have hn55 : ¬ c1 (node (node p1227 (node p1228 p1227)) p1230) p1229 := by
        intro h
        obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn56 : ¬ c2 (node (node p1227 (node p1228 p1227)) p1230) p1229 := by
        intro h
        obtain ⟨p1241, p1242, p1243, p1244, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn57 : ¬ c3 (node (node p1227 (node p1228 p1227)) p1230) p1229 := by
        intro h
        obtain ⟨p1245, p1246, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn58 : ¬ c4 (node (node p1227 (node p1228 p1227)) p1230) p1229 := by
        intro h
        obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn59 : ¬ c5 (node (node p1227 (node p1228 p1227)) p1230) p1229 := by
        intro h
        obtain ⟨p1250, p1251, p1252, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn55 hn56 hn57 hn58 hn59]
      show v0 = (op (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (node (node (node p1227 (node p1228 p1227)) p1230) p1229))
      by_cases hm60 : c1 (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (node (node (node p1227 (node p1228 p1227)) p1230) p1229)
      · obtain ⟨p1253, p1254, p1255, ea60, eb60⟩ := c1_elim hm60
        have e60_0 : (node p1255 (node (node p1227 (node p1228 p1227)) p1230)) = p1229 := by grind
        subst e60_0
        have e60_1 : (node (node p1227 (node p1228 p1227)) p1230) = p1253 := by grind
        subst e60_1
        have e60_2 : v0 = p1254 := by grind
        subst e60_2
        rw [op_c1 hm60]
        show v0 = v0
        rfl
      · have hn61 : ¬ c2 (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (node (node (node p1227 (node p1228 p1227)) p1230) p1229) := by
          intro h
          obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node p1227 (node p1228 p1227)) p1229 p1263
          grind [sz]
        have hn62 : ¬ c3 (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (node (node (node p1227 (node p1228 p1227)) p1230) p1229) := by
          intro h
          obtain ⟨p1269, p1270, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy63 : c4 (node (node (node (node (node (node p1227 (node p1228 p1227)) p1230) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) (node (node p1227 (node p1228 p1227)) p1230)) v0) (node (node (node p1227 (node p1228 p1227)) p1230) p1229) := c4_intro (node (node p1227 (node p1228 p1227)) p1230) v0 p1229
        rw [op_c4 hm60 hn61 hn62 hy63]
        show v0 = v0
        rfl
    · by_cases hm64 : c3 v2 v1
      · obtain ⟨p1274, p1275, ea64, eb64⟩ := c3_elim hm64
        have e64_0 : (node (node (node (node (node (node (node (node v1 v1) v1) v1) v1) (node (node (node (node v1 v1) v1) v1) v1)) (node (node (node (node v1 v1) v1) v1) v1)) (node (node (node (node v1 v1) v1) v1) v1)) p1275) = v2 := by grind
        subst e64_0
        have e64_1 : v1 = p1274 := by grind
        subst e64_1
        rw [op_c3 hm21 hm54 hm64]
        show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (op v1 p1275))
        by_cases hm65 : c1 v1 p1275
        · obtain ⟨p1285, p1286, p1287, ea65, eb65⟩ := c1_elim hm65
          have e65_0 : (node (node (node (node p1285 p1285) p1285) p1285) p1286) = v1 := by grind
          subst e65_0
          have e65_1 : (node p1285 (node p1287 p1285)) = p1275 := by grind
          subst e65_1
          rw [op_c1 hm65]
          show v0 = (op (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286)
          have hn66 : ¬ c1 (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286 := by
            intro h
            obtain ⟨p1298, p1299, p1300, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn67 : ¬ c2 (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286 := by
            intro h
            obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          by_cases hm68 : c3 (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286
          · obtain ⟨p1305, p1306, ea68, eb68⟩ := c3_elim hm68
            have e68_0 : p1285 = p1286 := by grind
            subst e68_0
            have e68_1 : p1285 = p1305 := by grind
            subst e68_1
            have e68_2 : v0 = p1306 := by grind
            subst e68_2
            rw [op_c3 hn66 hn67 hm68]
            show v0 = v0
            rfl
          · have hn69 : ¬ c4 (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286 := by
              intro h
              obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy70 : c5 (node (node (node (node (node (node (node (node p1285 p1285) p1285) p1285) p1286) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) (node (node (node (node p1285 p1285) p1285) p1285) p1286)) v0) p1286 := c5_intro p1285 p1286 v0
            rw [op_c5 hn66 hn67 hm68 hn69 hy70]
            show v0 = v0
            rfl
        · by_cases hm71 : c2 v1 p1275
          · obtain ⟨p1322, p1323, p1324, p1325, ea71, eb71⟩ := c2_elim hm71
            have e71_0 : (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) = v1 := by grind
            subst e71_0
            have e71_1 : (node (node p1322 (node p1323 p1322)) p1325) = p1275 := by grind
            subst e71_1
            rw [op_c2 hm65 hm71]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324)
            have hn72 : ¬ c1 (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324 := by
              intro h
              obtain ⟨p1340, p1341, p1342, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn73 : ¬ c2 (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324 := by
              intro h
              obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm74 : c3 (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324
            · obtain ⟨p1347, p1348, ea74, eb74⟩ := c3_elim hm74
              have e74_0 : (node p1322 (node p1323 p1322)) = p1324 := by grind
              subst e74_0
              have e74_1 : (node p1322 (node p1323 p1322)) = p1347 := by grind
              subst e74_1
              have e74_2 : v0 = p1348 := by grind
              subst e74_2
              rw [op_c3 hn72 hn73 hm74]
              show v0 = v0
              rfl
            · have hn75 : ¬ c4 (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324 := by
                intro h
                obtain ⟨p1361, p1362, p1363, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy76 : c5 (node (node (node (node (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) (node (node (node (node (node p1322 (node p1323 p1322)) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) (node p1322 (node p1323 p1322))) p1324)) v0) p1324 := c5_intro (node p1322 (node p1323 p1322)) p1324 v0
              rw [op_c5 hn72 hn73 hm74 hn75 hy76]
              show v0 = v0
              rfl
          · by_cases hm77 : c3 v1 p1275
            · obtain ⟨p1367, p1368, ea77, eb77⟩ := c3_elim hm77
              have e77_0 : (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) = v1 := by grind
              subst e77_0
              have e77_1 : p1275 = p1367 := by grind
              subst e77_1
              rw [op_c3 hm65 hm71 hm77]
              show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368)
              have hn78 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368 := by
                intro h
                obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn79 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368 := by
                intro h
                obtain ⟨p1388, p1389, p1390, p1391, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm80 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368
              · obtain ⟨p1392, p1393, ea80, eb80⟩ := c3_elim hm80
                have e80_0 : (node (node (node (node p1275 p1275) p1275) p1275) p1275) = p1368 := by grind
                subst e80_0
                have e80_1 : (node (node (node (node p1275 p1275) p1275) p1275) p1275) = p1392 := by grind
                subst e80_1
                have e80_2 : v0 = p1393 := by grind
                subst e80_2
                rw [op_c3 hn78 hn79 hm80]
                show v0 = v0
                rfl
              · have hn81 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368 := by
                  intro h
                  obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy82 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) (node (node (node (node (node (node (node (node p1275 p1275) p1275) p1275) p1275) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) (node (node (node (node p1275 p1275) p1275) p1275) p1275)) p1368)) v0) p1368 := c5_intro (node (node (node (node p1275 p1275) p1275) p1275) p1275) p1368 v0
                rw [op_c5 hn78 hn79 hm80 hn81 hy82]
                show v0 = v0
                rfl
            · by_cases hm83 : c4 v1 p1275
              · obtain ⟨p1416, p1417, p1418, ea83, eb83⟩ := c4_elim hm83
                have e83_0 : (node (node (node (node p1416 p1416) p1416) p1416) p1417) = v1 := by grind
                subst e83_0
                have e83_1 : (node p1416 p1418) = p1275 := by grind
                subst e83_1
                rw [op_c4 hm65 hm71 hm77 hm83]
                show v0 = (op (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417)
                have hn84 : ¬ c1 (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417 := by
                  intro h
                  obtain ⟨p1438, p1439, p1440, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn85 : ¬ c2 (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417 := by
                  intro h
                  obtain ⟨p1441, p1442, p1443, p1444, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm86 : c3 (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417
                · obtain ⟨p1445, p1446, ea86, eb86⟩ := c3_elim hm86
                  have e86_0 : p1416 = p1417 := by grind
                  subst e86_0
                  have e86_1 : p1416 = p1445 := by grind
                  subst e86_1
                  have e86_2 : v0 = p1446 := by grind
                  subst e86_2
                  rw [op_c3 hn84 hn85 hm86]
                  show v0 = v0
                  rfl
                · have hn87 : ¬ c4 (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417 := by
                    intro h
                    obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy88 : c5 (node (node (node (node (node (node (node (node p1416 p1416) p1416) p1416) p1417) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) (node (node (node (node p1416 p1416) p1416) p1416) p1417)) v0) p1417 := c5_intro p1416 p1417 v0
                  rw [op_c5 hn84 hn85 hm86 hn87 hy88]
                  show v0 = v0
                  rfl
              · by_cases hm89 : c5 v1 p1275
                · obtain ⟨p1471, p1472, p1473, ea89, eb89⟩ := c5_elim hm89
                  have e89_0 : (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) = v1 := by grind
                  subst e89_0
                  have e89_1 : p1275 = p1472 := by grind
                  subst e89_1
                  rw [op_c5 hm65 hm71 hm77 hm83 hm89]
                  show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473)
                  have hn90 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473 := by
                    intro h
                    obtain ⟨p1496, p1497, p1498, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn91 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473 := by
                    intro h
                    obtain ⟨p1499, p1500, p1501, p1502, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm92 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473
                  · obtain ⟨p1503, p1504, ea92, eb92⟩ := c3_elim hm92
                    have e92_0 : (node (node (node (node p1471 p1471) p1471) p1471) p1275) = p1473 := by grind
                    subst e92_0
                    have e92_1 : (node (node (node (node p1471 p1471) p1471) p1471) p1275) = p1503 := by grind
                    subst e92_1
                    have e92_2 : v0 = p1504 := by grind
                    subst e92_2
                    rw [op_c3 hn90 hn91 hm92]
                    show v0 = v0
                    rfl
                  · have hn93 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473 := by
                      intro h
                      obtain ⟨p1526, p1527, p1528, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy94 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) (node (node (node (node (node (node (node (node p1471 p1471) p1471) p1471) p1275) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) (node (node (node (node p1471 p1471) p1471) p1471) p1275)) p1473)) v0) p1473 := c5_intro (node (node (node (node p1471 p1471) p1471) p1471) p1275) p1473 v0
                    rw [op_c5 hn90 hn91 hm92 hn93 hy94]
                    show v0 = v0
                    rfl
                · rw [op_free hm65 hm71 hm77 hm83 hm89]
                  show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1275))
                  by_cases hm95 : c1 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1275)
                  · obtain ⟨p1532, p1533, p1534, ea95, eb95⟩ := c1_elim hm95
                    have e95_0 : (node p1534 v1) = p1275 := by grind
                    subst e95_0
                    have e95_1 : v1 = p1532 := by grind
                    subst e95_1
                    have e95_2 : v0 = p1533 := by grind
                    subst e95_2
                    rw [op_c1 hm95]
                    show v0 = v0
                    rfl
                  · by_cases hm96 : c2 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1275)
                    · obtain ⟨p1560, p1561, p1562, p1563, ea96, eb96⟩ := c2_elim hm96
                      have e96_0 : (node p1560 (node p1561 p1560)) = v1 := by grind
                      subst e96_0
                      have e96_1 : v0 = p1562 := by grind
                      subst e96_1
                      have e96_2 : p1275 = p1563 := by grind
                      subst e96_2
                      rw [op_c2 hm95 hm96]
                      show v0 = v0
                      rfl
                    · have hn97 : ¬ c3 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1275) := by
                        intro h
                        obtain ⟨p1593, p1594, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy98 : c4 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1275) := c4_intro v1 v0 p1275
                      rw [op_c4 hm95 hm96 hn97 hy98]
                      show v0 = v0
                      rfl
      · by_cases hm99 : c4 v2 v1
        · obtain ⟨p1598, p1599, p1600, ea99, eb99⟩ := c4_elim hm99
          have e99_0 : (node p1598 p1600) = v1 := by grind
          subst e99_0
          have e99_1 : (node (node (node (node p1598 p1598) p1598) p1598) p1599) = v2 := by grind
          subst e99_1
          rw [op_c4 hm21 hm54 hm64 hm99]
          show v0 = (op (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (op (node p1598 p1600) p1599))
          by_cases hm100 : c1 (node p1598 p1600) p1599
          · obtain ⟨p1613, p1614, p1615, ea100, eb100⟩ := c1_elim hm100
            have e100_0 : (node (node (node p1613 p1613) p1613) p1613) = p1598 := by grind
            subst e100_0
            have e100_1 : (node p1613 (node p1615 p1613)) = p1599 := by grind
            subst e100_1
            have e100_2 : p1600 = p1614 := by grind
            subst e100_2
            rw [op_c1 hm100]
            show v0 = (op (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600)
            have hn101 : ¬ c1 (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600 := by
              intro h
              obtain ⟨p1628, p1629, p1630, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn102 : ¬ c2 (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600 := by
              intro h
              obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm103 : c3 (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600
            · obtain ⟨p1635, p1636, ea103, eb103⟩ := c3_elim hm103
              have e103_0 : p1613 = p1600 := by grind
              subst e103_0
              have e103_1 : p1613 = p1635 := by grind
              subst e103_1
              have e103_2 : v0 = p1636 := by grind
              subst e103_2
              rw [op_c3 hn101 hn102 hm103]
              show v0 = v0
              rfl
            · have hn104 : ¬ c4 (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600 := by
                intro h
                obtain ⟨p1648, p1649, p1650, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy105 : c5 (node (node (node (node (node (node (node (node p1613 p1613) p1613) p1613) p1600) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) (node (node (node (node p1613 p1613) p1613) p1613) p1600)) v0) p1600 := c5_intro p1613 p1600 v0
              rw [op_c5 hn101 hn102 hm103 hn104 hy105]
              show v0 = v0
              rfl
          · by_cases hm106 : c2 (node p1598 p1600) p1599
            · obtain ⟨p1654, p1655, p1656, p1657, ea106, eb106⟩ := c2_elim hm106
              have e106_0 : (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) = p1598 := by grind
              subst e106_0
              have e106_1 : (node (node p1654 (node p1655 p1654)) p1657) = p1599 := by grind
              subst e106_1
              have e106_2 : p1600 = p1656 := by grind
              subst e106_2
              rw [op_c2 hm100 hm106]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600)
              have hn107 : ¬ c1 (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600 := by
                intro h
                obtain ⟨p1674, p1675, p1676, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn108 : ¬ c2 (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600 := by
                intro h
                obtain ⟨p1677, p1678, p1679, p1680, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm109 : c3 (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600
              · obtain ⟨p1681, p1682, ea109, eb109⟩ := c3_elim hm109
                have e109_0 : (node p1654 (node p1655 p1654)) = p1600 := by grind
                subst e109_0
                have e109_1 : (node p1654 (node p1655 p1654)) = p1681 := by grind
                subst e109_1
                have e109_2 : v0 = p1682 := by grind
                subst e109_2
                rw [op_c3 hn107 hn108 hm109]
                show v0 = v0
                rfl
              · have hn110 : ¬ c4 (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600 := by
                  intro h
                  obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy111 : c5 (node (node (node (node (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) (node (node (node (node (node p1654 (node p1655 p1654)) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) (node p1654 (node p1655 p1654))) p1600)) v0) p1600 := c5_intro (node p1654 (node p1655 p1654)) p1600 v0
                rw [op_c5 hn107 hn108 hm109 hn110 hy111]
                show v0 = v0
                rfl
            · by_cases hm112 : c3 (node p1598 p1600) p1599
              · obtain ⟨p1703, p1704, ea112, eb112⟩ := c3_elim hm112
                have e112_0 : (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) = p1598 := by grind
                subst e112_0
                have e112_1 : p1599 = p1703 := by grind
                subst e112_1
                have e112_2 : p1600 = p1704 := by grind
                subst e112_2
                rw [op_c3 hm100 hm106 hm112]
                show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600)
                have hn113 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600 := by
                  intro h
                  obtain ⟨p1723, p1724, p1725, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn114 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600 := by
                  intro h
                  obtain ⟨p1726, p1727, p1728, p1729, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm115 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600
                · obtain ⟨p1730, p1731, ea115, eb115⟩ := c3_elim hm115
                  have e115_0 : (node (node (node (node p1599 p1599) p1599) p1599) p1599) = p1600 := by grind
                  subst e115_0
                  have e115_1 : (node (node (node (node p1599 p1599) p1599) p1599) p1599) = p1730 := by grind
                  subst e115_1
                  have e115_2 : v0 = p1731 := by grind
                  subst e115_2
                  rw [op_c3 hn113 hn114 hm115]
                  show v0 = v0
                  rfl
                · have hn116 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600 := by
                    intro h
                    obtain ⟨p1750, p1751, p1752, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy117 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) (node (node (node (node (node (node (node (node p1599 p1599) p1599) p1599) p1599) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) (node (node (node (node p1599 p1599) p1599) p1599) p1599)) p1600)) v0) p1600 := c5_intro (node (node (node (node p1599 p1599) p1599) p1599) p1599) p1600 v0
                  rw [op_c5 hn113 hn114 hm115 hn116 hy117]
                  show v0 = v0
                  rfl
              · by_cases hm118 : c4 (node p1598 p1600) p1599
                · obtain ⟨p1756, p1757, p1758, ea118, eb118⟩ := c4_elim hm118
                  have e118_0 : (node (node (node p1756 p1756) p1756) p1756) = p1598 := by grind
                  subst e118_0
                  have e118_1 : (node p1756 p1758) = p1599 := by grind
                  subst e118_1
                  have e118_2 : p1600 = p1757 := by grind
                  subst e118_2
                  rw [op_c4 hm100 hm106 hm112 hm118]
                  show v0 = (op (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600)
                  have hn119 : ¬ c1 (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600 := by
                    intro h
                    obtain ⟨p1780, p1781, p1782, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn120 : ¬ c2 (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600 := by
                    intro h
                    obtain ⟨p1783, p1784, p1785, p1786, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm121 : c3 (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600
                  · obtain ⟨p1787, p1788, ea121, eb121⟩ := c3_elim hm121
                    have e121_0 : p1756 = p1600 := by grind
                    subst e121_0
                    have e121_1 : p1756 = p1787 := by grind
                    subst e121_1
                    have e121_2 : v0 = p1788 := by grind
                    subst e121_2
                    rw [op_c3 hn119 hn120 hm121]
                    show v0 = v0
                    rfl
                  · have hn122 : ¬ c4 (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600 := by
                      intro h
                      obtain ⟨p1809, p1810, p1811, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy123 : c5 (node (node (node (node (node (node (node (node p1756 p1756) p1756) p1756) p1600) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) (node (node (node (node p1756 p1756) p1756) p1756) p1600)) v0) p1600 := c5_intro p1756 p1600 v0
                    rw [op_c5 hn119 hn120 hm121 hn122 hy123]
                    show v0 = v0
                    rfl
                · by_cases hm124 : c5 (node p1598 p1600) p1599
                  · obtain ⟨p1815, p1816, p1817, ea124, eb124⟩ := c5_elim hm124
                    have e124_0 : (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) = p1598 := by grind
                    subst e124_0
                    have e124_1 : p1599 = p1816 := by grind
                    subst e124_1
                    have e124_2 : p1600 = p1817 := by grind
                    subst e124_2
                    rw [op_c5 hm100 hm106 hm112 hm118 hm124]
                    show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600)
                    have hn125 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600 := by
                      intro h
                      obtain ⟨p1842, p1843, p1844, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn126 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600 := by
                      intro h
                      obtain ⟨p1845, p1846, p1847, p1848, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    by_cases hm127 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600
                    · obtain ⟨p1849, p1850, ea127, eb127⟩ := c3_elim hm127
                      have e127_0 : (node (node (node (node p1815 p1815) p1815) p1815) p1599) = p1600 := by grind
                      subst e127_0
                      have e127_1 : (node (node (node (node p1815 p1815) p1815) p1815) p1599) = p1849 := by grind
                      subst e127_1
                      have e127_2 : v0 = p1850 := by grind
                      subst e127_2
                      rw [op_c3 hn125 hn126 hm127]
                      show v0 = v0
                      rfl
                    · have hn128 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600 := by
                        intro h
                        obtain ⟨p1874, p1875, p1876, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy129 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) (node (node (node (node (node (node (node (node p1815 p1815) p1815) p1815) p1599) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) (node (node (node (node p1815 p1815) p1815) p1815) p1599)) p1600)) v0) p1600 := c5_intro (node (node (node (node p1815 p1815) p1815) p1815) p1599) p1600 v0
                      rw [op_c5 hn125 hn126 hm127 hn128 hy129]
                      show v0 = v0
                      rfl
                  · rw [op_free hm100 hm106 hm112 hm118 hm124]
                    show v0 = (op (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (node (node p1598 p1600) p1599))
                    by_cases hm130 : c1 (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (node (node p1598 p1600) p1599)
                    · obtain ⟨p1880, p1881, p1882, ea130, eb130⟩ := c1_elim hm130
                      have e130_0 : (node p1882 (node p1598 p1600)) = p1599 := by grind
                      subst e130_0
                      have e130_1 : (node p1598 p1600) = p1880 := by grind
                      subst e130_1
                      have e130_2 : v0 = p1881 := by grind
                      subst e130_2
                      rw [op_c1 hm130]
                      show v0 = v0
                      rfl
                    · have hn131 : ¬ c2 (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (node (node p1598 p1600) p1599) := by
                        intro h
                        obtain ⟨p1910, p1911, p1912, p1913, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        have w := c1_intro p1598 p1599 p1911
                        grind [sz]
                      have hn132 : ¬ c3 (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (node (node p1598 p1600) p1599) := by
                        intro h
                        obtain ⟨p1917, p1918, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy133 : c4 (node (node (node (node (node p1598 p1600) (node p1598 p1600)) (node p1598 p1600)) (node p1598 p1600)) v0) (node (node p1598 p1600) p1599) := c4_intro (node p1598 p1600) v0 p1599
                      rw [op_c4 hm130 hn131 hn132 hy133]
                      show v0 = v0
                      rfl
        · by_cases hm134 : c5 v2 v1
          · obtain ⟨p1922, p1923, p1924, ea134, eb134⟩ := c5_elim hm134
            have e134_0 : (node (node (node (node (node (node (node (node p1922 p1922) p1922) p1922) v1) (node (node (node (node p1922 p1922) p1922) p1922) v1)) (node (node (node (node p1922 p1922) p1922) p1922) v1)) (node (node (node (node p1922 p1922) p1922) p1922) v1)) p1924) = v2 := by grind
            subst e134_0
            have e134_1 : v1 = p1923 := by grind
            subst e134_1
            rw [op_c5 hm21 hm54 hm64 hm99 hm134]
            show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (op v1 p1924))
            by_cases hm135 : c1 v1 p1924
            · obtain ⟨p1940, p1941, p1942, ea135, eb135⟩ := c1_elim hm135
              have e135_0 : (node (node (node (node p1940 p1940) p1940) p1940) p1941) = v1 := by grind
              subst e135_0
              have e135_1 : (node p1940 (node p1942 p1940)) = p1924 := by grind
              subst e135_1
              rw [op_c1 hm135]
              show v0 = (op (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941)
              have hn136 : ¬ c1 (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941 := by
                intro h
                obtain ⟨p1958, p1959, p1960, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn137 : ¬ c2 (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941 := by
                intro h
                obtain ⟨p1961, p1962, p1963, p1964, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm138 : c3 (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941
              · obtain ⟨p1965, p1966, ea138, eb138⟩ := c3_elim hm138
                have e138_0 : p1940 = p1941 := by grind
                subst e138_0
                have e138_1 : p1940 = p1965 := by grind
                subst e138_1
                have e138_2 : v0 = p1966 := by grind
                subst e138_2
                rw [op_c3 hn136 hn137 hm138]
                show v0 = v0
                rfl
              · have hn139 : ¬ c4 (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941 := by
                  intro h
                  obtain ⟨p1981, p1982, p1983, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy140 : c5 (node (node (node (node (node (node (node (node p1940 p1940) p1940) p1940) p1941) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) (node (node (node (node p1940 p1940) p1940) p1940) p1941)) v0) p1941 := c5_intro p1940 p1941 v0
                rw [op_c5 hn136 hn137 hm138 hn139 hy140]
                show v0 = v0
                rfl
            · by_cases hm141 : c2 v1 p1924
              · obtain ⟨p1987, p1988, p1989, p1990, ea141, eb141⟩ := c2_elim hm141
                have e141_0 : (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) = v1 := by grind
                subst e141_0
                have e141_1 : (node (node p1987 (node p1988 p1987)) p1990) = p1924 := by grind
                subst e141_1
                rw [op_c2 hm135 hm141]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989)
                have hn142 : ¬ c1 (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989 := by
                  intro h
                  obtain ⟨p2010, p2011, p2012, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn143 : ¬ c2 (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989 := by
                  intro h
                  obtain ⟨p2013, p2014, p2015, p2016, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm144 : c3 (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989
                · obtain ⟨p2017, p2018, ea144, eb144⟩ := c3_elim hm144
                  have e144_0 : (node p1987 (node p1988 p1987)) = p1989 := by grind
                  subst e144_0
                  have e144_1 : (node p1987 (node p1988 p1987)) = p2017 := by grind
                  subst e144_1
                  have e144_2 : v0 = p2018 := by grind
                  subst e144_2
                  rw [op_c3 hn142 hn143 hm144]
                  show v0 = v0
                  rfl
                · have hn145 : ¬ c4 (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989 := by
                    intro h
                    obtain ⟨p2036, p2037, p2038, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy146 : c5 (node (node (node (node (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) (node (node (node (node (node p1987 (node p1988 p1987)) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) (node p1987 (node p1988 p1987))) p1989)) v0) p1989 := c5_intro (node p1987 (node p1988 p1987)) p1989 v0
                  rw [op_c5 hn142 hn143 hm144 hn145 hy146]
                  show v0 = v0
                  rfl
              · by_cases hm147 : c3 v1 p1924
                · obtain ⟨p2042, p2043, ea147, eb147⟩ := c3_elim hm147
                  have e147_0 : (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) = v1 := by grind
                  subst e147_0
                  have e147_1 : p1924 = p2042 := by grind
                  subst e147_1
                  rw [op_c3 hm135 hm141 hm147]
                  show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043)
                  have hn148 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043 := by
                    intro h
                    obtain ⟨p2065, p2066, p2067, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn149 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043 := by
                    intro h
                    obtain ⟨p2068, p2069, p2070, p2071, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm150 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043
                  · obtain ⟨p2072, p2073, ea150, eb150⟩ := c3_elim hm150
                    have e150_0 : (node (node (node (node p1924 p1924) p1924) p1924) p1924) = p2043 := by grind
                    subst e150_0
                    have e150_1 : (node (node (node (node p1924 p1924) p1924) p1924) p1924) = p2072 := by grind
                    subst e150_1
                    have e150_2 : v0 = p2073 := by grind
                    subst e150_2
                    rw [op_c3 hn148 hn149 hm150]
                    show v0 = v0
                    rfl
                  · have hn151 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043 := by
                      intro h
                      obtain ⟨p2095, p2096, p2097, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy152 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) (node (node (node (node (node (node (node (node p1924 p1924) p1924) p1924) p1924) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) (node (node (node (node p1924 p1924) p1924) p1924) p1924)) p2043)) v0) p2043 := c5_intro (node (node (node (node p1924 p1924) p1924) p1924) p1924) p2043 v0
                    rw [op_c5 hn148 hn149 hm150 hn151 hy152]
                    show v0 = v0
                    rfl
                · by_cases hm153 : c4 v1 p1924
                  · obtain ⟨p2101, p2102, p2103, ea153, eb153⟩ := c4_elim hm153
                    have e153_0 : (node (node (node (node p2101 p2101) p2101) p2101) p2102) = v1 := by grind
                    subst e153_0
                    have e153_1 : (node p2101 p2103) = p1924 := by grind
                    subst e153_1
                    rw [op_c4 hm135 hm141 hm147 hm153]
                    show v0 = (op (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102)
                    have hn154 : ¬ c1 (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102 := by
                      intro h
                      obtain ⟨p2128, p2129, p2130, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn155 : ¬ c2 (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102 := by
                      intro h
                      obtain ⟨p2131, p2132, p2133, p2134, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    by_cases hm156 : c3 (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102
                    · obtain ⟨p2135, p2136, ea156, eb156⟩ := c3_elim hm156
                      have e156_0 : p2101 = p2102 := by grind
                      subst e156_0
                      have e156_1 : p2101 = p2135 := by grind
                      subst e156_1
                      have e156_2 : v0 = p2136 := by grind
                      subst e156_2
                      rw [op_c3 hn154 hn155 hm156]
                      show v0 = v0
                      rfl
                    · have hn157 : ¬ c4 (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102 := by
                        intro h
                        obtain ⟨p2160, p2161, p2162, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy158 : c5 (node (node (node (node (node (node (node (node p2101 p2101) p2101) p2101) p2102) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) (node (node (node (node p2101 p2101) p2101) p2101) p2102)) v0) p2102 := c5_intro p2101 p2102 v0
                      rw [op_c5 hn154 hn155 hm156 hn157 hy158]
                      show v0 = v0
                      rfl
                  · by_cases hm159 : c5 v1 p1924
                    · obtain ⟨p2166, p2167, p2168, ea159, eb159⟩ := c5_elim hm159
                      have e159_0 : (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) = v1 := by grind
                      subst e159_0
                      have e159_1 : p1924 = p2167 := by grind
                      subst e159_1
                      rw [op_c5 hm135 hm141 hm147 hm153 hm159]
                      show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168)
                      have hn160 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168 := by
                        intro h
                        obtain ⟨p2196, p2197, p2198, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn161 : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168 := by
                        intro h
                        obtain ⟨p2199, p2200, p2201, p2202, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      by_cases hm162 : c3 (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168
                      · obtain ⟨p2203, p2204, ea162, eb162⟩ := c3_elim hm162
                        have e162_0 : (node (node (node (node p2166 p2166) p2166) p2166) p1924) = p2168 := by grind
                        subst e162_0
                        have e162_1 : (node (node (node (node p2166 p2166) p2166) p2166) p1924) = p2203 := by grind
                        subst e162_1
                        have e162_2 : v0 = p2204 := by grind
                        subst e162_2
                        rw [op_c3 hn160 hn161 hm162]
                        show v0 = v0
                        rfl
                      · have hn163 : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168 := by
                          intro h
                          obtain ⟨p2231, p2232, p2233, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          grind [sz]
                        have hy164 : c5 (node (node (node (node (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) (node (node (node (node (node (node (node (node p2166 p2166) p2166) p2166) p1924) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) (node (node (node (node p2166 p2166) p2166) p2166) p1924)) p2168)) v0) p2168 := c5_intro (node (node (node (node p2166 p2166) p2166) p2166) p1924) p2168 v0
                        rw [op_c5 hn160 hn161 hm162 hn163 hy164]
                        show v0 = v0
                        rfl
                    · rw [op_free hm135 hm141 hm147 hm153 hm159]
                      show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1924))
                      by_cases hm165 : c1 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1924)
                      · obtain ⟨p2237, p2238, p2239, ea165, eb165⟩ := c1_elim hm165
                        have e165_0 : (node p2239 v1) = p1924 := by grind
                        subst e165_0
                        have e165_1 : v1 = p2237 := by grind
                        subst e165_1
                        have e165_2 : v0 = p2238 := by grind
                        subst e165_2
                        rw [op_c1 hm165]
                        show v0 = v0
                        rfl
                      · by_cases hm166 : c2 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1924)
                        · obtain ⟨p2270, p2271, p2272, p2273, ea166, eb166⟩ := c2_elim hm166
                          have e166_0 : (node p2270 (node p2271 p2270)) = v1 := by grind
                          subst e166_0
                          have e166_1 : v0 = p2272 := by grind
                          subst e166_1
                          have e166_2 : p1924 = p2273 := by grind
                          subst e166_2
                          rw [op_c2 hm165 hm166]
                          show v0 = v0
                          rfl
                        · have hn167 : ¬ c3 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1924) := by
                            intro h
                            obtain ⟨p2308, p2309, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            grind [sz]
                          have hy168 : c4 (node (node (node (node v1 v1) v1) v1) v0) (node v1 p1924) := c4_intro v1 v0 p1924
                          rw [op_c4 hm165 hm166 hn167 hy168]
                          show v0 = v0
                          rfl
          · rw [op_free hm21 hm54 hm64 hm99 hm134]
            show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (op v1 (node v2 v1)))
            by_cases hm169 : c1 v1 (node v2 v1)
            · obtain ⟨p2313, p2314, p2315, ea169, eb169⟩ := c1_elim hm169
              have e169_0 : (node (node (node (node v2 v2) v2) v2) v2) = v1 := by grind
              subst e169_0
              have e169_1 : v2 = p2313 := by grind
              subst e169_1
              have e169_2 : v2 = p2314 := by grind
              subst e169_2
              have e169_3 : (node (node (node v2 v2) v2) v2) = p2315 := by grind
              subst e169_3
              rw [op_c1 hm169]
              show v0 = (op (node (node (node (node (node (node (node (node v2 v2) v2) v2) v2) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) v0) v2)
              have hn170 : ¬ c1 (node (node (node (node (node (node (node (node v2 v2) v2) v2) v2) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) v0) v2 := by
                intro h
                obtain ⟨p2334, p2335, p2336, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn171 : ¬ c2 (node (node (node (node (node (node (node (node v2 v2) v2) v2) v2) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) v0) v2 := by
                intro h
                obtain ⟨p2337, p2338, p2339, p2340, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy172 : c3 (node (node (node (node (node (node (node (node v2 v2) v2) v2) v2) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) (node (node (node (node v2 v2) v2) v2) v2)) v0) v2 := c3_intro v2 v0
              rw [op_c3 hn170 hn171 hy172]
              show v0 = v0
              rfl
            · by_cases hm173 : c2 v1 (node v2 v1)
              · obtain ⟨p2343, p2344, p2345, p2346, ea173, eb173⟩ := c2_elim hm173
                have e173_0 : (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) = v1 := by grind
                subst e173_0
                have e173_1 : (node p2343 (node p2344 p2343)) = v2 := by grind
                subst e173_1
                have e173_2 : (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) = p2346 := by grind
                subst e173_2
                rw [op_c2 hm169 hm173]
                show v0 = (op (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345)
                have hn174 : ¬ c1 (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345 := by
                  intro h
                  obtain ⟨p2369, p2370, p2371, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn175 : ¬ c2 (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345 := by
                  intro h
                  obtain ⟨p2372, p2373, p2374, p2375, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn176 : ¬ c3 (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345 := by
                  intro h
                  obtain ⟨p2376, p2377, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343)) (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343)))
                  grind [sz]
                have hn177 : ¬ c4 (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345 := by
                  intro h
                  obtain ⟨p2396, p2397, p2398, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy178 : c5 (node (node (node (node (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) (node (node (node (node (node p2343 (node p2344 p2343)) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) (node p2343 (node p2344 p2343))) p2345)) v0) p2345 := c5_intro (node p2343 (node p2344 p2343)) p2345 v0
                rw [op_c5 hn174 hn175 hn176 hn177 hy178]
                show v0 = v0
                rfl
              · have hn179 : ¬ c3 v1 (node v2 v1) := by
                  intro h
                  obtain ⟨p2402, p2403, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm180 : c4 v1 (node v2 v1)
                · obtain ⟨p2404, p2405, p2406, ea180, eb180⟩ := c4_elim hm180
                  have e180_0 : (node (node (node (node v2 v2) v2) v2) p2405) = v1 := by grind
                  subst e180_0
                  have e180_1 : v2 = p2404 := by grind
                  subst e180_1
                  have e180_2 : (node (node (node (node v2 v2) v2) v2) p2405) = p2406 := by grind
                  subst e180_2
                  rw [op_c4 hm169 hm173 hn179 hm180]
                  show v0 = (op (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405)
                  have hn181 : ¬ c1 (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405 := by
                    intro h
                    obtain ⟨p2432, p2433, p2434, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn182 : ¬ c2 (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405 := by
                    intro h
                    obtain ⟨p2435, p2436, p2437, p2438, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn183 : ¬ c3 (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405 := by
                    intro h
                    obtain ⟨p2439, p2440, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c1_intro v2 v2 (node (node (node v2 v2) v2) v2)
                    grind [sz]
                  have hn184 : ¬ c4 (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405 := by
                    intro h
                    obtain ⟨p2459, p2460, p2461, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy185 : c5 (node (node (node (node (node (node (node (node v2 v2) v2) v2) p2405) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) (node (node (node (node v2 v2) v2) v2) p2405)) v0) p2405 := c5_intro v2 p2405 v0
                  rw [op_c5 hn181 hn182 hn183 hn184 hy185]
                  show v0 = v0
                  rfl
                · have hn186 : ¬ c5 v1 (node v2 v1) := by
                    intro h
                    obtain ⟨p2465, p2466, p2467, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hm169 hm173 hn179 hm180 hn186]
                  show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (node v1 (node v2 v1)))
                  have hy187 : c1 (node (node (node (node v1 v1) v1) v1) v0) (node v1 (node v2 v1)) := c1_intro v1 v0 v2
                  rw [op_c1 hy187]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A9dd8c07410

#print axioms MDLab.TermModel.A9dd8c07410.law
